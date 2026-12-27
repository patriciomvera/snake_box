import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2754677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (lf 483373) (lf 12027736546106405347334) (lf 57731273498665)) (node (node (lf 113809185431687) (lf 3277149) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 14966972615) (lf 16040927441)) (node (node (lf 10404369013426501148690) (lf 3211649) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094124083) (lf 9076798002144061571270) (lf 8389615675)) (node (node (lf 106113677910173) (lf 116560447045686) (lf 106113677910173) (lf 106113677910173)) (lf 96114251527134608856891422) (lf 140202833862863) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (lf 7315234829) (lf 12101532526851584983048) (lf 136904835915945)) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 15101206735) (lf 2023669)) (node (node (lf 33537050976269) (lf 1835104) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026805) (lf 1008925627905638600) (lf 68727732019261)) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 123710025179297) (lf 3277079))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 181425459019852) (lf 1639378441399271468)) (node (node (lf 10182981046450943836164) (lf 3211631) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9002857884217955877012) (lf 14430150867) (lf 16980582645)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 1126021967331868826) (lf 8523735103)) (node (node (lf 56628003282983) (lf 136353804124246) (lf 56628003282983) (lf 56628003282983)) (lf 106115557105825) (lf 59930162274341) (lf 3227941))) (node (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (lf 16040452239) (lf 15906480325) (lf 1648386740300070990)) (node (node (lf 47832447049751) (lf 3539321) (lf 47832447049751) (lf 47832447049751)) (lf 12282405033) (lf 1098997070630109332) (lf 17114783959)) (node (node (lf 8191075032088930599054) (lf 125355600674856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1564735) (lf 53332690001999) (lf 8523817025)) (node (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (lf 125907571875973) (lf 13208364209916567371846) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 127008023060679) (lf 66527500738633)) (node (node (lf 26940249612297) (lf 3277151) (lf 26940249612297) (lf 26940249612297)) (lf 11879653521) (lf 16040714383) (lf 130857723298000)) (node (node (lf 120409073885339) (lf 109960827043856) (lf 120409073885339) (lf 120409073885339)) (lf 3959840795) (lf 9076798002144061472918) (lf 13946306041455445753914)) (node (node (lf 123708011454623) (lf 126456051843126) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 140202699612319) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 119311039013063) (lf 15638241449)) (node (node (lf 14161191059) (lf 3539301) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 15101206733) (lf 2007219)) (node (node (lf 85837127663781805736280084) (lf 2064508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860061) (lf 1794139) (lf 8389369917)) (node (node (lf 125905692598437) (lf 136352864600136) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751483038) (lf 123709957996704) (lf 3326235))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 14631420108) (lf 16980484301)) (node (node (lf 117110136348821) (lf 3342703) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 14430134419) (lf 16980549861)) (node (node (lf 34636696870935) (lf 116558836432926) (lf 34636696870935) (lf 34636696870935)) (lf 139100906021021) (lf 68725718605853) (lf 14093884496544365527102)) (node (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 46734412161093) (lf 13134568226422339960868) (lf 3211559))) (node (node (node (lf 24740957921293) (lf 3490133) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 1695823) (lf 16040911055)) (node (node (lf 118209782145171) (lf 3309947) (lf 118209782145171) (lf 118209782145171)) (lf 16711606441) (lf 1761367) (lf 16577650871)) (node (node (lf 18144022470673) (lf 139649252048936) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211743) (lf 69825364451415) (lf 8389402689)) (node (lf 10920940892388331929636) (lf 1026937276964864197) (lf 131407277777095) (lf 3457325)))) (node (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 963883583378350214) (lf 15638257893)) (node (node (lf 82209907429036952849072140) (lf 3490145) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691421747) (lf 53331750395977) (lf 129757943038128)) (node (node (lf 981886983952621714) (lf 1294366) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107379) (lf 136903762043093) (lf 17114816731)) (node (node (lf 123708011454609) (lf 109964048269376) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 7969930299079227113608) (lf 16712016041)) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 15101206673) (lf 2023603)) (node (node (lf 103914654638229) (lf 109961632350236) (lf 103914654638229) (lf 103914654638229)) (lf 35738221912093) (lf 6376087635) (lf 139105000128748)) (node (node (lf 125905692565637) (lf 123159530176596) (lf 125905692565637) (lf 125905692565637)) (lf 4362575905) (lf 6913040483) (lf 3490079))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 7315529805) (lf 139104127590573)) (node (node (lf 954862087049461892) (lf 3506547) (lf 954862087049461892) (lf 954862087049461892)) (lf 1396149973036613654) (lf 51132995510293) (lf 16443547829)) (node (node (lf 86440483642843358226989070) (lf 126454441230366) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557073053) (lf 68725987057693) (lf 1148555360443547838)) (node (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 8707908163813707907236) (lf 3375401))) (node (node (node (lf 918828891648401540) (lf 3424599) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215908654132681342992) (lf 6375989319) (lf 16040714415)) (node (node (lf 118209782145159) (lf 3441021) (lf 118209782145159) (lf 118209782145159)) (lf 16711688361) (lf 1540278906820018198) (lf 16712130777)) (node (node (lf 53328528793617) (lf 123157382692916) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956063) (lf 69825364418591) (lf 3187075)) (node (lf 97318121824421) (lf 1630279) (lf 9076870068535266394278) (lf 3522863)))) (node (node (node (node (lf 4630683653) (lf 3326269) (lf 4630683653) (lf 4630683653)) (lf 3020201997) (lf 1646665) (lf 16712016103)) (node (node (lf 1543675923) (lf 3195235) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 51131384569883) (lf 1572928) (lf 51131384569883) (lf 51131384569883)) (lf 12550824091) (lf 123709622493385) (lf 8389615725)) (node (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 6510338141) (lf 3490067))) (node (node (node (lf 4764917767) (lf 3211591) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 46731190509573) (lf 3244397) (lf 46731190509573) (lf 46731190509573)) (lf 1387141674136010772) (lf 6107603027) (lf 1859795)) (node (node (lf 846764701413228692) (lf 126454307012636) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570745373) (lf 16846151899) (lf 139104597409980)) (node (node (lf 1026915284316102788) (lf 138552693194836) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12953575601) (lf 1876069) (lf 3244321))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 7315628109) (lf 1957999)) (node (node (lf 47830836371475) (lf 3408249) (lf 47830836371475) (lf 47830836371475)) (lf 12282290327) (lf 12544200348022960848916) (lf 16712130791)) (node (node (lf 88521357615255) (lf 98967321215016) (lf 88521357615255) (lf 88521357615255)) (lf 139100905971869) (lf 105181121531399715726917660) (lf 8523849849)) (node (node (lf 819750800968704134) (lf 138553901154406) (lf 819750800968704134) (lf 819750800968704134)) (lf 117111747322053) (lf 1892455) (lf 3522857))) (node (node (node (lf 25840603750407) (lf 3359067) (lf 25840603750407) (lf 25840603750407)) (lf 12953460911) (lf 6375989263) (lf 1144045712428351662)) (node (node (lf 50029859676187) (lf 3441023) (lf 50029859676187) (lf 50029859676187)) (lf 136352328237224) (lf 119311441649815) (lf 1121531563521933528)) (node (node (lf 10625612834976808796176) (lf 138550545711156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 69823216672815) (lf 123710025195679) (lf 3260675)) (node (lf 15637749925) (lf 47833655336967) (lf 9076870067985174806694) (lf 3309875))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (lf 483375) (lf 118211393167559) (lf 66527500755017)) (node (node (lf 96217938927759) (lf 3293533) (lf 96217938927759) (lf 96217938927759)) (lf 12953460909) (lf 16040714439) (lf 15906709713)) (node (node (lf 102815008792731) (lf 3342721) (lf 102815008792731) (lf 102815008792731)) (lf 8254890043) (lf 8191327264458147414166) (lf 8523833435)) (node (node (lf 123705863954589) (lf 117659958689846) (lf 123705863954589) (lf 123705863954589)) (lf 96114251527134608856825886) (lf 123710025097375) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307602444) (lf 12101532530700077023240) (lf 128108608430249)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 123709085573265) (lf 2056437)) (node (node (lf 51129237020685) (lf 1867876) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026781) (lf 1117015867454570708) (lf 68727731888189)) (node (node (lf 55528894275589) (lf 123158724870216) (lf 55528894275589) (lf 55528894275589)) (lf 140200551833759) (lf 123709958062288) (lf 3162395))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 1695949) (lf 16980484325)) (node (node (lf 117108525670547) (lf 3244399) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 14698586323) (lf 16712114405)) (node (node (lf 34636831121431) (lf 100066161770526) (lf 34636831121431) (lf 34636831121431)) (lf 106115557187741) (lf 53332555817045) (lf 8523604031)) (node (node (lf 30239321546759) (lf 139652339056726) (lf 30239321546759) (lf 30239321546759)) (lf 12953460897) (lf 13134568226422340206660) (lf 3309861))) (node (node (node (lf 110512261177481) (lf 3391829) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 13758931085) (lf 1648378493358686254)) (node (node (lf 47832446984199) (lf 3187075) (lf 47832446984199) (lf 47832446984199)) (lf 16711606453) (lf 9002984002601856041108) (lf 17114783927)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 69825498701911) (lf 8523620417)) (node (lf 22542605918217) (lf 125908377247941) (lf 13208364209916567371814) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 118210990497927) (lf 66527500738601)) (node (node (lf 44533509398537) (lf 3318163) (lf 44533509398537) (lf 44533509398537)) (lf 12953460881) (lf 8781650092566125265038) (lf 130857723297968)) (node (node (lf 120409073901723) (lf 125353990062096) (lf 120409073901723) (lf 120409073901723)) (lf 8254873627) (lf 9076798001593970114710) (lf 17114833147)) (node (node (lf 106113677893777) (lf 136351656640566) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117051) (lf 140202699579599) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 119311039013061) (lf 136904835899593)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 123709085556881) (lf 2056439)) (node (node (lf 85837127663781805736280076) (lf 2080894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221977645) (lf 6376104027) (lf 68726792364093)) (node (node (lf 125906229469349) (lf 138551887888456) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 1013431976446263456) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 1679437) (lf 16980484269)) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036711974) (lf 14698569875) (lf 16980549845)) (node (node (lf 34636696838159) (lf 117658348077086) (lf 34636696838159) (lf 34636696838159)) (lf 106115557138605) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 56628540137479) (lf 138553498501216) (lf 56628540137479) (lf 56628540137479)) (lf 55531042054213) (lf 130307497435301) (lf 3227943))) (node (node (node (lf 9887797121270329483268) (lf 3539285) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 5436465223) (lf 16040911023)) (node (node (lf 100615985488007) (lf 3342715) (lf 100615985488007) (lf 100615985488007)) (lf 12953493673) (lf 52232641372183) (lf 9372063017957162926262)) (node (node (lf 35736342749213) (lf 100067638165556) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956087) (lf 52232909938719) (lf 8120967233)) (node (lf 10920940888539839889416) (lf 954875284611965060) (lf 128108608413863) (lf 3522861)))) (node (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 1035941177416278150) (lf 136904835916005)) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 44535388905489) (lf 1007715)) (node (node (lf 1286173) (lf 1376296) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 123709622509769) (lf 17114816699)) (node (node (lf 864779649745649808) (lf 116561118134336) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691307167) (lf 9371954918371161129118) (lf 3211535))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 46731190509587) (lf 3506535) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136125460) (lf 8265082710607389065360) (lf 2056419)) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (lf 33538661785629) (lf 8255168603) (lf 1139548161054703804)) (node (node (lf 125906229436549) (lf 125358553464916) (lf 125906229436549) (lf 125906229436549)) (lf 4362477601) (lf 194620404039779) (lf 3522847))) (node (node (node (lf 40134925950983) (lf 3293515) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 6241755205) (lf 130307497500845)) (node (node (lf 954862087519248516) (lf 3539315) (lf 954862087519248516) (lf 954862087519248516)) (lf 11437260579116744491030) (lf 1531274456545771588) (lf 16443416757)) (node (node (lf 86441664369572614550798358) (lf 136350046027806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472877) (lf 68725718556749) (lf 1148555359906676926)) (node (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 55531042021381) (lf 9003056068993060733092) (lf 3408169))) (node (node (node (lf 918828892453732493) (lf 3473751) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783081) (lf 7449731143) (lf 140203773452495)) (node (node (lf 819742003734659206) (lf 3539325) (lf 819742003734659206) (lf 819742003734659206)) (lf 105565331554472) (lf 1540282755446259734) (lf 16712114409)) (node (node (lf 35736342732817) (lf 125356405981236) (lf 35736342732817) (lf 35736342732817)) (lf 34638576148511) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 11879653543) (lf 47834058006599) (lf 8781695141208057757862) (lf 3178801)))) (node (node (node (node (lf 4630814725) (lf 3244351) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 44535120453701) (lf 15638257865)) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (lf 11289668611578937106450) (lf 12396644407632502292496) (lf 811059)) (node (node (lf 33537319477269) (lf 1638472) (lf 33537319477269) (lf 33537319477269)) (lf 16845856923) (lf 136904298930389) (lf 8389615709)) (node (node (lf 29139809902597) (lf 126456722931776) (lf 29139809902597) (lf 29139809902597)) (lf 140200551866551) (lf 6510321697) (lf 3178773))) (node (node (node (lf 4765048839) (lf 3227975) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 647245) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (lf 12148170901) (lf 5704933395) (lf 1859763)) (node (node (lf 846764701413228684) (lf 138548935098396) (lf 846764701413228684) (lf 846764701413228684)) (lf 95509714830349899919687708) (lf 14967070875) (lf 2089087)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 12953575585) (lf 59930162520133) (lf 3326241))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 6241755149) (lf 69826438291535)) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (lf 16577388711) (lf 1531274456545656852) (lf 16712130775)) (node (node (lf 88521357615247) (lf 105564391079976) (lf 88521357615247) (lf 88521357615247)) (lf 139100905906333) (lf 1826911) (lf 8523849825)) (node (node (lf 1035923583082487942) (lf 139653412798566) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125907840344261) (lf 57731273252903) (lf 3162411))) (node (node (node (lf 43433863667727) (lf 3391835) (lf 43433863667727) (lf 43433863667727)) (lf 11879702673) (lf 14027448519) (lf 16040960233)) (node (node (lf 10404368998033204142098) (lf 3506559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136352328220840) (lf 122609976631495) (lf 2056315)) (node (node (lf 10625756967207516225564) (lf 139650057355316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 69823216672799) (lf 123710025162959) (lf 3293443)) (node (lf 11879653513) (lf 56629748359175) (lf 1908841) (lf 3375413))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (lf 163831125229612) (lf 127007486189767) (lf 66527500754985)) (node (node (lf 927837190414786694) (lf 3342685) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686289) (lf 16040845519) (lf 15906709681)) (node (node (lf 120407194837147) (lf 1179664) (lf 120407194837147) (lf 120407194837147)) (lf 4228341787) (lf 9076798002144061571222) (lf 8523833403)) (node (node (lf 106113677910161) (lf 123157516910646) (lf 106113677910161) (lf 106113677910161)) (lf 96114251527134608588390430) (lf 140202833862815) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 12101532530700077006856) (lf 16712016101)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 123709085556937) (lf 2007267)) (node (node (lf 51131384569877) (lf 1884262) (lf 51131384569877) (lf 51131384569877)) (lf 33539064504349) (lf 1117012018962530504) (lf 8389501021)) (node (node (lf 10773348923201055662084) (lf 125357748158536) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200551768223) (lf 1013431976446263456) (lf 3244315))) (node (node (node (lf 10134610055) (lf 3408201) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 1794253) (lf 15906676941)) (node (node (lf 117110136283283) (lf 3260783) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680279) (lf 14295916691) (lf 16712114389)) (node (node (lf 52229017165847) (lf 105563719991326) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472891) (lf 68725718605909) (lf 69827243532351)) (node (node (lf 56628540153895) (lf 125359358771296) (lf 56628540153895) (lf 56628540153895)) (lf 869299194305052832) (lf 13134568226422340206628) (lf 3326245))) (node (node (node (lf 900812294115631238) (lf 3424597) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 15906480269) (lf 1648386740299874350)) (node (node (lf 10256632915856606773254) (lf 3219847) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12953510057) (lf 1098995421161226388) (lf 16577781975)) (node (node (lf 8191210140627843072142) (lf 136350717116456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356244511) (lf 53332690001951) (lf 8389599329)) (node (lf 26940786663433) (lf 125907840311429) (lf 13208337187768711561254) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (lf 12483674284) (lf 127007083520135) (lf 57731139051561)) (node (node (lf 82209907356971112272592904) (lf 3342687) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7084346957107568115856) (lf 1712209) (lf 130857723101360)) (node (node (lf 120409073868947) (lf 126453501706256) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 123709622509781) (lf 16980599003)) (node (node (lf 123705863938193) (lf 138550679928886) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372719) (lf 140202699579551) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 12013756563) (lf 3408231) (lf 12013756563) (lf 12013756563)) (lf 29140480991253) (lf 15101206729) (lf 2023651)) (node (node (lf 85837127663781805736230924) (lf 100066027552796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 8255152219) (lf 14020088513050138345532)) (node (node (lf 125905424130181) (lf 139651399532616) (lf 125905424130181) (lf 125905424130181)) (lf 4362592305) (lf 123709555343520) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (lf 7449468943) (lf 5436448837) (lf 15906480301)) (node (node (lf 810733704834072708) (lf 3359091) (lf 810733704834072708) (lf 810733704834072708)) (lf 1396149973036711958) (lf 981902380739747986) (lf 16980549813)) (node (node (lf 52231030431767) (lf 123155906297886) (lf 52231030431767) (lf 52231030431767)) (lf 106115557138589) (lf 68725987057749) (lf 1148555360443678942)) (node (node (lf 10847144907794660253702) (lf 139653010145376) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 46734143692805) (lf 9003074085041039229124) (lf 3309863))) (node (node (node (lf 9887797121271134789636) (lf 3359063) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941055115281) (lf 6376005711) (lf 17114718415)) (node (node (lf 118208171532423) (lf 3391869) (lf 118208171532423) (lf 118208171532423)) (lf 16711688373) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 53328528793629) (lf 105565196386356) (lf 53328528793629) (lf 53328528793629)) (lf 35738356146207) (lf 69825364418639) (lf 1729451534465105984)) (node (lf 10920940892388331929608) (lf 1026932878649892996) (lf 131407143297191) (lf 3440943)))) (node (node (node (node (lf 4630585349) (lf 3244349) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 1035945575462789254) (lf 128108608659657)) (node (node (lf 7674638247921714299016) (lf 3539297) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 53331750363153) (lf 1007699)) (node (node (lf 33537051025429) (lf 1474612) (lf 33537051025429) (lf 33537051025429)) (lf 12819325107) (lf 136904298930391) (lf 1144052860663316666)) (node (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 9371950412022486253726) (lf 3244303))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 1728595) (lf 2056403)) (node (node (lf 6936696433977169445004) (lf 123155772080156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810925) (lf 8255135771) (lf 139105000128700)) (node (node (lf 810742502202318980) (lf 126458065109076) (lf 810742502202318980) (lf 810742502202318980)) (lf 11806208975238779502624) (lf 15504023779) (lf 3178785))) (node (node (node (lf 22541129293829) (lf 3342667) (lf 22541129293829) (lf 22541129293829)) (lf 16040468655) (lf 7315497029) (lf 139104127393965)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 12819292327) (lf 1531274456545771540) (lf 9298276040562678857908)) (node (node (lf 86441664369572614550798350) (lf 138549069316126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472861) (lf 51132995575837) (lf 1148553160883421374)) (node (node (lf 100617059360903) (lf 139653278580836) (lf 100617059360903) (lf 100617059360903)) (lf 11953868503918762827780) (lf 9003074083391570215076) (lf 3424553))) (node (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702697) (lf 5302181903) (lf 140203773452463)) (node (node (lf 17044376608787) (lf 3359103) (lf 17044376608787) (lf 17044376608787)) (lf 1116998272919437480) (lf 12617996332616565440534) (lf 16712114393)) (node (node (lf 53328528777233) (lf 126455917625396) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705591) (lf 123710025195735) (lf 3227907)) (node (lf 11879653541) (lf 56630151028807) (lf 9076843046387410583718) (lf 3211569)))) (node (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (lf 4094009357) (lf 40136939708425) (lf 15638257833)) (node (node (lf 1812127763) (lf 3309923) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 123709085573321) (lf 679987)) (node (node (lf 51129505521685) (lf 1736788) (lf 51129505521685) (lf 51129505521685)) (lf 9224227824150620029082) (lf 136903762026697) (lf 8389615677)) (node (node (lf 55528894308389) (lf 136352327729216) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 12986944728738600452128) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3260743) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 745549) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 3342701) (lf 46732801122309) (lf 46732801122309)) (lf 12685058213) (lf 6107619411) (lf 1728691)) (node (node (lf 846763051944411276) (lf 139648446742556) (lf 846763051944411276) (lf 846763051944411276)) (lf 95509714830349899919622172) (lf 14698569883) (lf 8523833439)) (node (node (lf 30239724216359) (lf 125358687682646) (lf 30239724216359) (lf 30239724216359)) (lf 12953559217) (lf 55531981545509) (lf 3178789))) (node (node (node (lf 9740205138888510980100) (lf 3293521) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226767) (lf 14027432133) (lf 69826438291503)) (node (node (lf 30238650327047) (lf 3473785) (lf 30238650327047) (lf 30238650327047)) (lf 9076653868811560468630) (lf 1098997070630109380) (lf 16712130743)) (node (node (lf 105014166282395) (lf 109962437656616) (lf 105014166282395) (lf 105014166282395)) (lf 7084401006900703232156) (lf 53332690034775) (lf 8523849793)) (node (node (lf 1035927981531652230) (lf 138555109113976) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 125908377215173) (lf 61029808365607) (lf 3195179))) (node (node (node (lf 9961593105863934074886) (lf 3178845) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766697) (lf 14966989007) (lf 16040960209)) (node (node (lf 10404369013426501156891) (lf 3539327) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 122609976533143) (lf 8523849851)) (node (node (lf 10625756967207516225552) (lf 105565330604086) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 69823216607263) (lf 140202833862871) (lf 3326211)) (node (lf 8560081976655523119240) (lf 56630687948871) (lf 66527500755045) (lf 3391797))))) (node (node (node (node (node (lf 141838207991812) (lf 3359031) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 113812943986823) (lf 57731273269289)) (node (node (lf 927837191354310790) (lf 3211615) (lf 927837191354310790) (lf 927837191354310790)) (lf 12953460905) (lf 14966972559) (lf 15906513073)) (node (node (lf 120407060603027) (lf 105562780467216) (lf 120407060603027) (lf 120407060603027)) (lf 8254906427) (lf 9076770979996205891734) (lf 8255135803)) (node (node (lf 123705863954577) (lf 125356540198966) (lf 123705863954577) (lf 123705863954577)) (lf 106115691405495) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 128106595147973) (lf 15638241481)) (node (node (lf 12013707411) (lf 3506533) (lf 12013707411) (lf 12013707411)) (lf 837769598330101906) (lf 14027432137) (lf 2007251)) (node (node (lf 51131384569869) (lf 2031736) (lf 51131384569869) (lf 51131384569869)) (lf 68723570860085) (lf 1117015867454570696) (lf 8389500989)) (node (node (lf 10773348927599370608644) (lf 126457259802696) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 7084410014100092207262) (lf 123709958062240) (lf 3277083))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 1794255) (lf 15906676909)) (node (node (lf 117108525670533) (lf 3285391) (lf 117108525670533) (lf 117108525670533)) (lf 30239992635415) (lf 14698602707) (lf 16712114357)) (node (node (lf 52231030448159) (lf 109961766567966) (lf 52231030448159) (lf 52231030448159)) (lf 139100906021045) (lf 51133398294557) (lf 69826438225983)) (node (node (lf 56627600613383) (lf 126458870415456) (lf 56627600613383) (lf 56627600613383)) (lf 1613893) (lf 13134550210374361710628) (lf 3162407))) (node (node (node (lf 900812294115631236) (lf 3473749) (lf 900812294115631236) (lf 900812294115631236)) (lf 35737416622121) (lf 1062963875027648652) (lf 17114718439)) (node (node (lf 10256777031044682629126) (lf 3277179) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688375) (lf 1098997070629994644) (lf 16577781943)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 69825498701855) (lf 8389599297)) (node (lf 26940786647049) (lf 125908377182341) (lf 13208364209916567142438) (lf 3391789)))) (node (node (node (node (lf 9798992004) (lf 3522871) (lf 9798992004) (lf 9798992004)) (lf 1417261) (lf 127008023109831) (lf 66527500509225)) (node (node (lf 82209907429028706310520840) (lf 3408225) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1466419) (lf 53331750412361) (lf 130857454665904)) (node (node (lf 837756402579759250) (lf 1277980) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341499) (lf 119311441764553) (lf 16980598971)) (node (node (lf 123708011454621) (lf 139650191573046) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 140202699514015) (lf 3178765))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 8560262142083443769540) (lf 16712016073)) (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 123709085524113) (lf 2023635)) (node (node (lf 103914654638235) (lf 105563585773596) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311925) (lf 6241869851) (lf 139105067180221)) (node (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (lf 4362575921) (lf 1859683) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (lf 91277957943850287122137102) (lf 6241787981) (lf 139104127590605)) (node (node (lf 954862087519248530) (lf 3391859) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146124410372118) (lf 1744981) (lf 16443547861)) (node (node (lf 52231030431759) (lf 125354929586206) (lf 52231030431759) (lf 52231030431759)) (lf 139101174472885) (lf 53332555767837) (lf 1148555360443678910)) (node (node (lf 10847144912193109417990) (lf 126459138850916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 55530236715013) (lf 9003074085041039229092) (lf 3326247))) (node (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 7449747535) (lf 17114718383)) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (lf 16711590057) (lf 1540282755446358038) (lf 25233924200)) (node (node (lf 35736342749201) (lf 109963242962996) (lf 35736342749201) (lf 35736342749201)) (lf 69823350956079) (lf 52232641437727) (lf 3162371)) (node (lf 10920940892388331913224) (lf 1026937276964839556) (lf 9076870068535266394310) (lf 3457327)))) (node (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (lf 4094009381) (lf 1035945575865442438) (lf 128108608659625)) (node (node (lf 7674638256168252850312) (lf 3162467) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 12396644407632502292552) (lf 1007667)) (node (node (lf 51129237069845) (lf 1490998) (lf 51129237069845) (lf 51129237069845)) (lf 12819325083) (lf 136903762043081) (lf 2072701)) (node (node (lf 29140078370853) (lf 123158187999296) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 1843297) (lf 3522833))) (node (node (node (lf 2617434119) (lf 3162439) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 8560262142083443769480) (lf 9150634525732254580904)) (node (node (lf 29139004465157) (lf 3178861) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 5839167571) (lf 2056371)) (node (node (lf 720662262378037388) (lf 125354795368476) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810909) (lf 104576584825608357357961242) (lf 139105000063164)) (node (node (lf 1026919682631073957) (lf 136353669906516) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 12953575613) (lf 15436906723) (lf 3211553))) (node (node (node (lf 40134925950981) (lf 3178833) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 5167947789) (lf 1135037413527748780)) (node (node (lf 30238650327059) (lf 3375481) (lf 30238650327059) (lf 30238650327059)) (lf 12819292311) (lf 1531270608053633044) (lf 17114800375)) (node (node (lf 86441664369572614550765582) (lf 139648580960286) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971885) (lf 68725718556701) (lf 9408965512754617893054)) (node (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (lf 11953940561512800755716) (lf 9003074085041038983332) (lf 3457321))) (node (node (node (lf 25840603766799) (lf 3539287) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783057) (lf 7449862223) (lf 131407143362735)) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (lf 136351657132200) (lf 122610110881991) (lf 16712016089)) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (lf 34638307647519) (lf 140202833862875) (lf 3252619)) (node (lf 11342749833) (lf 56630687899719) (lf 9076870068535266164902) (lf 3244337)))) (node (node (node (node (lf 13221568645) (lf 3326271) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 12101532530700077023300) (lf 136904835915977)) (node (node (lf 3422740499) (lf 3342691) (lf 3422740499) (lf 3422740499)) (lf 12550840499) (lf 14027448521) (lf 1666398938913718322)) (node (node (lf 51131384602653) (lf 1753174) (lf 51131384602653) (lf 51131384602653)) (lf 1548349) (lf 136904298930377) (lf 68727732019293)) (node (node (lf 55528088969221) (lf 138551351017536) (lf 55528088969221) (lf 55528088969221)) (lf 105015642808479) (lf 123710025179345) (lf 3211543))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (lf 3288719375) (lf 745551) (lf 1639370194458083372)) (node (node (lf 10182836931262867980292) (lf 3162479) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12685058197) (lf 6107586579) (lf 9224480056518695862450)) (node (node (lf 846764701413179532) (lf 92369580261406) (lf 846764701413179532) (lf 846764701413179532)) (lf 95509714830349899516968988) (lf 16846119067) (lf 8523833407)) (node (node (lf 25841275035655) (lf 126458199326806) (lf 25841275035655) (lf 25841275035655)) (lf 12953559201) (lf 57731139018789) (lf 3195173))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16040583343) (lf 15906513101) (lf 61029808201775)) (node (node (lf 47830836371463) (lf 3506553) (lf 47830836371463) (lf 47830836371463)) (lf 12953510069) (lf 972894631594852500) (lf 17114783975)) (node (node (lf 122606352326811) (lf 123156577386536) (lf 122606352326811) (lf 122606352326811)) (lf 9298010295745849426076) (lf 53332690034719) (lf 8523817057)) (node (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (lf 117111478853765) (lf 56631493189671) (lf 3244331))) (node (node (node (lf 9961593105864873598982) (lf 3244381) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686313) (lf 16040730831) (lf 16040960177)) (node (node (lf 10404369013426366930962) (lf 3178881) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358203) (lf 135804653068439) (lf 8389615707)) (node (node (lf 10625756967207516209168) (lf 109963377180726) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 96114251527134608856891438) (lf 123710025162911) (lf 3350935)) (node (lf 385069) (lf 56630687883271) (lf 57731273498697) (lf 3424565))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b24f1c3f709d9 0x13ba4f2c3fd0ac2 0x8b409a49e7896e 0xe5410649e98456) (w 0x23bc451438b8716 0x1ce4351873693d7 0x1ce647b886c8e6f 0x1a6c16749ed9086)) (q (w 0x22c440689ef8bca 0x21cc43a87830f0a 0xfdc30381c509e6 0x27c647b88068f07) (w 0xb72476c8ef11d9 0x8341d0874f04b6 0x27ce39b834906b6 0x17462e886a50bad))) (q (q (w 0x8141bc81bd0595 0x1ddc3de87df034a 0x1c3b787750ee2 0x27d613080848baf) (w 0x27de35886bb0be1 0x112403a80810129 0x1abc35a874c8103 0x190c01483ec93f3)) (q (w 0x1c3439884dd09c2 0x13ba4fdc4c30d96 0x1a9c26f49fd8d3a 0x1ad427044df89ce) (w 0xb32273c6cb0e62 0x280607089ff8522 0x1b2c501c70b0e61 0x281e25b84d4940b)))) (q (q (q (w 0x23d2504c6e10a09 0x7dc16048f591ee 0x12dc07084f09417 0x140c3578508941b) (w 0x14262bd84030a07 0x283e06583df09c5 0x284612b82d503b9 0x25ec501c6c11405)) (q (w 0x25ca4bbc97712f2 0x26ca509c9790c86 0x1cc24d9c9b90c86 0xe4c1064a158d56) (w 0x16c42f043898712 0x246c28e891c942f 0x147c4904a19924e 0x1cd250dc9271236))) (q (q (w 0x23dc4304a1d8e16 0x12b42d14a1f90da 0x288e3668a1c9443 0x233434f4a25869e) (w 0x1b0437c48cd8f12 0x28a636286f8944f 0x28ae38583570e69 0x1ffa516c3a50419)) (q (w 0x232c43947ff91b6 0x27c43fd4a2f9162 0x28ce34c85c69463 0x249a51ac8ef10c5) (w 0x28de48d89230c56 0x244c51cc2e51231 0x224c4484a3b922e 0x14d418581009123))))) (q (q (q (q (w 0x28f610181008a6b 0x249a51fc4090a0d 0x2906489891905e2 0x2462432c8db10c9) (w 0x1372521c91305d6 0x1c2c3994a4587b2 0x15f42058502948f 0x1e7e3cf80e49493)) (q (w 0x281213ec27d0419 0x9141654a4b8c92 0xf6426f4a4d8492 0x294640382ca949f) (w 0xad2529c4ad0b59 0x190c39b4a558522 0x1eae3c287aa94af 0x296636086cb136d))) (q (q (w 0x11043f1888b10a5 0x19bc1064a5b840a 0x1cd252ec34506a6 0x1cd252fc6cd069e) (w 0x1dfc3f24a61863e 0x1a9c28347e5840a 0x299634d85c694c7 0x299e1ac86cd0e69)) (q (w 0x1382534c70f0419 0x117421b4a6b8d96 0x23bc3fe4a6d886a 0x29be32487368ffb) (w 0x29c643488931005 0x29d626b8a73856a 0x232c4334a778522 0x171c26b8a79914a)))) (q (q (q (w 0x29f63858a6694f7 0x289a53fc39b0419 0x1da449589290dae 0x2a064938a410ec6) (w 0xade15b869d09b1 0x24a2434c89310d1 0x18e439b4a838a9a 0x2a1e51a88d8950b)) (q (w 0x2284544c8f71155 0x1502546c5e51517 0x1a7426b4a8f8e1a 0x1f8e3f182049523) (w 0x1cc2549c6cb1439 0x27ce4f98a958d52 0x41e26581070a81 0x132e325827f0d21))) (q (q (w 0x23c2096c5510259 0xb8c48b45518ffe 0xb2a54bc9150fff 0x236c4134a9986d6) (w 0xf742e947d58faa 0x2a6e34e82b2904f 0x1b6454ec51d0df1 0x1be254fc6c50bd6)) (q (w 0x1b142f58aa18db2 0x2a96385874c9547 0x1d8c3b4892b1252 0x9443474aa78db2) (w 0x24640ef82e703b2 0x2a9e3768aa71482 0x1dd2554c0591209 0x1c3ef8aab91aa)))))) (q (q (q (q (q (w 0xd1c1ab820c955b 0x1c555884e955f 0x6c0f54aab8882 0x2ace14882b09563) (w 0x2a9a55ac8d5109d 0x1444208847b0902 0x17ac0278a9f1546 0x158c2764a9f8bda)) (q (w 0x218c47788449547 0x2ade0828540954f 0x83255cc2910595 0x171a55dc34906b6) (w 0x1dfc3be4abd833a 0x1dfe34c85c28efb 0x1e0443188a309a6 0x228e15186be8f03))) (q (q (w 0x203455fc89310e9 0x2b0e0ce81e89583 0x1afa562c36b1571 0x2ec26a4ac78e1a) (w 0x19541064ac98a9e 0x1cd4386870f0892 0x2442565cabb0e6e 0xb2c1e2837b0302)) (q (w 0x245c179829106aa 0x95c12881d103ae 0x2b2e15481bb1596 0x2b2c566c75b1251) (w 0x1b6437c8521080a 0x203427485eb0b2e 0x2b2448788750f0a 0x13b4436878910c2)))) (q (q (q (w 0x247425b83f10ac6 0x1b045664acb953e 0x2462565cacb159f 0x2b4e1768ad18ec6) (w 0x2b2e5658ad5922a 0x12ca56bcacd1255 0x614347868b08be 0x172256cc59702ca)) (q (w 0x248c1e5819d0c1a 0x228434586390c86 0xdec16588070f12 0x94456b8ad91222) (w 0xbc40ec825904ae 0xa443b189191482 0x13c0dd86ed0586 0x102448d840f0bda))) (q (q (w 0x247c37c84f709f2 0x2b542f586d91596 0x13e654f891d1256 0x13e448b82e715a1) (w 0x18342e344f99256 0x2b3c27c4807833a 0x10a434744f99256 0x13dc56ac4111597)) (q (w 0x95c12887550902 0x10a42084ad983b2 0xb9c56c4adb89ee 0x1be43b4891905e2) (w 0x17b42f5804f0db2 0x2b6c5404ad989f2 0x76414181df0d1e 0x1da448c83910716))))) (q (q (q (q (w 0x2a0612b8481009e 0x21d43c2880d1571 0x1d3a3c2c36109da 0x2b64351874d1502) (w 0x17b42f586d90dda 0xbbc48a4a8189f2 0x76425b878515b3 0x156c12b891f122e)) (q (w 0x1d343a784f705aa 0xfc4360870b0df2 0x24a23c2c04f0376 0x247427c87851502) (w 0x17b42f586d9153e 0x26641e5899089f3 0x2a0632285cc8f0b 0x112254fc4b709d9))) (q (q (w 0x1a3c345847b0c9a 0x1a3c114868895b7 0x2b7e35186f895bb 0x2b863aa874f09ee) (w 0x2b8e36285110df1 0x195a572cac109e5 0x762573c68915ba 0x2b72574c25103e6)) (q (w 0x1c4c1064aeb8852 0x2bbe56082ce95db 0x134a424c8931091 0x21944784af18796) (w 0x1ddc3ba800690cb 0x1dde3c48a508eeb 0xf123c4c6c30b99 0x1a22478c25704a2)))) (q (q (q (w 0x117c32b4a51891a 0x58a579c68b0d1e 0xf2c4b94af58206 0xf2c4bf4af792de) (w 0x1e1c3ec4af9930e 0x203e3c3880e8fb3 0x201257dc1d10419 0x2ab410247878f0e)) (q (w 0x1f7e3ef8204900b 0x1102556c69b0595 0xd04106484f909e 0x1c442c48ab68683) (w 0x2bfe32185ce95fb 0x1f4a580c9eb1089 0x232c4234b0393d6 0x2c1605682a6908f))) (q (q (w 0x173a553caa709ad 0xf1c26b4b078ca2 0x1dc43b780069613 0x1dc6173899e8edf) (w 0x1f5a585c7390ff5 0x2bbc27847d79196 0x2c3e1c8874e961b 0xb42588c0d509e5)) (q (w 0x1c2c3a74b1386d2 0x2c5e28e8410962b 0x138258cc291059d 0xf9c2e94b1b8162) (w 0x2c7e34e84f0963b 0x2c860ce860d03d5 0x137a3d1c8e30f45 0x2c42724b2387ce))))))) (q (q (q (q (q (q (w 0x131415286be964b 0x2ca61ce8756964f 0x1b1437c8ae3162d 0x2cae47b87d0962f) (w 0x1afa596c1050271 0x2ca218dc31b0632 0x9640424b298e26 0x2cc619b892e965f)) (q (w 0x2cce1698ac109e1 0x1be21a0c34b0681 0x1d54351848115aa 0x76412b8ae10e9e) (w 0x2bb21a5c04f15d2 0xaca56ac71115b6 0x8245794a319462 0x1be41d386c10d86))) (q (q (w 0x10443a7851f0b0a 0xbc456a874d0902 0x17ac574834b03a2 0x248402785ed0db2) (w 0x2b7c3a6434b89f2 0xd2c490857d0a2a 0x13e42f685eb0db2 0x1be457584108697)) (q (w 0x1d543518aed0902 0x75c16a8ae10e9e 0x17ac02786d90696 0x137a1a5c92b0bda) (w 0x1f640f445eb878e 0x2b7e47b88a095ab 0xad4570c69b0b89 0x1a3c22f868a95d3)))) (q (q (q (w 0x103c202852095d7 0x17843498748966b 0x13c434c85e0966f 0x2cee2ab8a069673) (w 0x135204bc083012d 0x3e452d4b3d8aae 0x236c47c4b3f81ee 0x184c2da85f491f3)) (q (w 0x15ec2804b418db2 0x131c2ba85009687 0x3a42648506968b 0x15f43a84b478dd2) (w 0x141a5a4c6e90722 0x13525a5c50b0b42 0x8325a6c9e7143e 0x1d421a1c34306a2))) (q (q (w 0x23bc4564b4f8b0a 0x196c32e8a5a96a3 0x2d5634c85e496a7 0x13d25abc9ed0841) (w 0x202c43982d30d3a 0x224c45985e485a7 0xada43ac8750d36 0xade05d83370aae)) (q (w 0x21d627888751665 0xdec070857105a5 0x2cce25285ac85a7 0x170a432c8650e59) (w 0x23e44574a7994f2 0x22c646588b091f3 0x135a431cb5110c5 0x2d4620c84b715ee))))) (q (q (q (q (w 0x16aa5acc4a10b55 0x16b25adc4a10af6 0x15d42d34b5d8952 0x22ae59588aa96bf) (w 0xada595c3f10bf1 0x229215bc8671002 0xfc42fa48a59196 0x2d542784b618376)) (q (w 0xc76081831c96c7 0x2d963078605134d 0x21b25b3c6430e65 0xf2c27885c715be) (w 0x17d256fc5b107ee 0x1acc3a74b698086 0x16d433385f896d7 0x199c3a64b6d8dbe))) (q (q (w 0x1df63be800696df 0x10925b8c5750a05 0x1a845874b7380b2 0xfdc43a4b0f8d46) (w 0x2dde1fb85e696eb 0x54a53fc3a114fd 0x1ebc26b84d3022e 0x21c447b88db10c2)) (q (w 0x12dc1e584ef10da 0x21b62d885e28f5f 0x1082438c57d1411 0x20ac4144a09954e) (w 0x2a9e2d885e49053 0x5ac3d74b7987ee 0x2dee11787368f5f 0x248a5becaed0e9d)))) (q (q (q (w 0x22ba5bfc90f0f5e 0xd1410648af91b6 0x2ec59e48db86a6 0x2e0e2da85ee9703) (w 0x1eca5a6c4b71699 0x19bc57647b39056 0x1d425c2c7550ea2 0x1a5c37d82cd06c2)) (q (w 0x110455a882e970f 0x28b45c24ab587ae 0x28b636f86671652 0x2ca64aa80e11319) (w 0x1cc45c4c6b30ba9 0x8341ce87509717 0x1aac3aa4b8d95da 0x3844c447538ea6))) (q (q (w 0xf2c4e9475592a2 0x8b40dc49519356 0x12244fa4b8f8046 0x27d60238b2e8913) (w 0x2b8a284c5130a11 0xc645824ae38db6 0x28ae3668a2a960b 0x209a524c5131491)) (q (w 0x1b2458348278d9e 0x2c763678b1c960f 0x2c4a597c5ff16f1 0x1b245c54b1381c2) (w 0x27ce38589f296f3 0x1a3bdc77b000d 0x1de400347738ee6 0x2863cc80a0800f)))))) (q (q (q (q (q (w 0x8123bcc7db0409 0x1f8410247998fba 0x1f6e3f38222840b 0x88a3eec7e90445) (w 0x1fbc12742238fd6 0x1f9e3f6824e8fc3 0xa6a127c7f1049d 0x2044186429b8ff2)) (q (w 0x1fa64258440861b 0x11023f5c84d0881 0x214c22047ed90a2 0x110642a84408fdf) (w 0x14da3f8c8790a6d 0x226c2d9453790f6 0x204644f85b28ff3 0x16ca425c8990b65))) (q (q (w 0x225c2d9484d913a 0x2146467869e8b67 0x1a7a429c8d30d3d 0x239c384469f91a2) (w 0x21e6475870890ab 0xc32384c8e90e11 0x23dc3f8430d91ee 0x1f6e47787da8fe3)) (q (w 0x214229bc8ef0a6d 0x232c3ee485191de 0x1f8646587e08fbb 0x2823d8c8930f61) (w 0x20ac3d640a19126 0x1e5e41587968f5b 0x93a111c82b0445 0x238c3e3424f9056)))) (q (q (q (w 0x20ae47188368f8f 0x1de241bc8e3117d 0x238c3f4477991c6 0x16ce47185b28fd3) (w 0x1dca3dfc8e50f7d 0x23943cc477391ca 0x1fae47287ea8f33 0x1e72425c8e51095)) (q (w 0x23543e0479d91aa 0x1f2e46a87ca8f83 0x20ea417c8d5105d 0x23543fc483b91aa) (w 0x21ee46388c48ff3 0x20f2418c8c71061 0x231c003483d918e 0x8164638204800f))) (q (q (w 0x20ca3f6c8c70fd9 0x222c41f48339116 0x2176445885c907f 0x1dea441c88b1105) (w 0x222c3f7477b9116 0x207e410881e8fdf 0x1ea23e2c8210f89 0x20843e747a99042)) (q (w 0x206641088188f9f 0x27ea3ddc8210f75 0x1b8c4f94821888a 0x20600480809117) (w 0x2ba2449c5ff15bd 0x19b42244897833a 0x6742e4489993f2 0x67453282b09137))))) (q (q (q (q (w 0x227e2c08448913b 0x139c26186491132 0x3a44cc6cb09c2 0x138426f84c507be) (w 0xcbc49d48bf8d96 0x182c4d248c5865a 0xa4c40248c78c1e 0xacc0cd88cb852a)) (q (w 0x27ac44e48cf8572 0x27ac2e2489d8ffa 0xda407082cc91a3 0x235640782cc91a7) (w 0x1a44387827f06b9 0x1b2432187370e62 0x12a434448e38c52 0x15dc44f48e58c8a))) (q (q (w 0x23a6119873491cf 0x138a475c37b1401 0x18cc21b48ef878e 0x115452d48f7895a) (w 0x27ce2e285c7042a 0x27ee4b783f712e9 0x299630e86670d15 0x2a943a8825f074d)) (q (w 0x15ac3f74adf8e16 0xf2c4d64ae98ade 0x12842d14b8b93aa 0x26aa5c9c5811723) (w 0x28025cac9d30c12 0x28c61b482911462 0x2aaa5cbc82d07a9 0xaca5ccc4bb0972)))) (q (q (q (w 0x2e6e3fe8a351522 0x1cdc39a822914d1 0x7040e388048453 0x2e76385875094d3) (w 0x9de14082770419 0x141a04ec09d01f5 0x71443642818d6a 0x2e862a18440973f)) (q (w 0x2e8e4a781851215 0x2e725d2c2990599 0x80c1c24ba78dc2 0xe5c4a143818702) (w 0xe444ab4385931e 0x11221c2c385071e 0x16ec4664ba98b0e 0x2eb638787349757))) (q (q (w 0x17925d7c46300e9 0x70c1674bb1838a 0x2ed61cb83c49767 0x2072592c3c71649) (w 0x207617f8383040a 0xbe2507c6d3141d 0xe2a5dbc2c1053a 0x6045da4bb98c96)) (q (w 0x1fa445b86409777 0x2efe10a8451177b 0x2f0632583890789 0x2f0e13887790fe5) (w 0xb2a5e2c0190b91 0x8543204bc786ea 0x2f1e14b8bc69793 0x17925e5c3a31739)))))))) (q (q (q (q (q (q (q (w 0x8ec1684bcd8d36 0x8f41654bcf847a 0x18ec1e8878097a3 0x6160c28bb48c77) (w 0x21b25e9c0390bc9 0xb025eac2410476 0x229446e4bd7869e 0x2f662d886ef0b8a)) (q (w 0x135426d83d11731 0xd3c1a6893a97b7 0x2f4e01b8bd2869b 0xb2a5eec8d90ddd) (w 0xc1c1c14bdf86c2 0x2f8e333868e97c3 0x2f125f2c5b10b85 0x2abc1604bc5833e))) (q (q (w 0x11642e44be78d9a 0x2f0439b4be988a6 0x2fae35b87349783 0x1b341a78bed8582) (w 0x2fc63f288bc97df 0x11642e14bf39792 0x2fb63668bec97eb 0x17ba5fbc6670ea5)) (q (w 0x2fe6333861b0812 0x1cc25fdc5af0b89 0x75c16e4bfd8c72 0x300600b81ea97ff) (w 0x2682601c6670ead 0x9e41064c058ebe 0x251c1458bc0980f 0x142a484c9ab1212)))) (q (q (q (w 0x4aa5e0c2dd009e 0x6542e44c0980d6 0x1dac3b2899e9817 0x1d5e37d8756981b) (w 0x2372607c66d1549 0xb72608c6ef1162 0xa0c1e24c138376 0xe5c0c08b85182b)) (q (w 0x99c13587e2982f 0x19ac0eb85f09833 0x21e04380949837 0x1ba420580f10a0d) (w 0x28ac53f8750983b 0x4543f84c1f8e16 0x308e25c84d29843 0x7b2612c38b1709))) (q (q (w 0x1a4c3964c279156 0x85410882130b8a 0x2df2614c8ed13d6 0x2df614182790716) (w 0x7142e38b0303d5 0x1c3439a4b038b62 0x30b632587369857 0x18045cf84730bc9)) (q (w 0x2baa617c1c50b62 0x199c5be861b0cce 0x17bc12d820c9863 0x192c359870f0bea) (w 0x1672619c7370e6a 0x102421b4c35891a 0x3142704c378c36 0x30ee38787329873))))) (q (q (q (q (w 0x2e9c552825f1719 0x19ac2fb4c3d9456 0x2abc3258732987f 0x1acc2f84c41841a) (w 0x310e30c86670e9a 0x13e43a686b30bdd 0x310e30c8c430cce 0x2e12622c80f1169)) (q (w 0x1ddc3e84c47874a 0x1f563ea83b48eef 0x3126260851109b9 0x312e260851109c1) (w 0x1792626c35914dd 0x18042d881c5184e 0x301e1418c06984f 0x170a4dcc75b1371))) (q (q (w 0x100c2244c4f93d6 0x29b41f7843498a3 0x17bc12d81d894db 0x7c2174c538bea) (w 0x3142714c55886e 0x316606a82d098af 0x2bb4106839d0e9d 0x2b9a62dc28504f6)) (q (w 0xe943a74ae78cda 0x316c3474c5d8cde 0x317e36b86f898b7 0x318639a82bf09c1) (w 0x1782631c46107d9 0x21a42694c658cca 0x7740fe4c67914e 0xd9c0e482ca98d3)))) (q (q (q (w 0x31b60e582ce98d7 0x31be237846b0bc1 0x1402638c8c10cc9 0x1b845fc4c738b0e) (w 0xd2e1a585f097f3 0x31d636b873b0bde 0x17a463bc4830825 0x120427e84108bd3)) (q (w 0x2ac0884c79809a 0x31f624e85aa98f7 0x58c0b0825d0109 0x2c52042c4470af2) (w 0x8bc5234c7f8dc6 0x320e32187309903 0x321e3868c858d92 0x1362644c6950e59))) (q (q (w 0x199c5be44d990d2 0x1045b44c8b8dbe 0x3236322869096d3 0x13c12d85ed03b5) (w 0x141424084128bdb 0x324607089e6991f 0x324e4ae860312c5 0x32563b7882d07ad)) (q (w 0x173a5aacb5513c5 0x2d3264bc647035e 0x13e42f84c9981c2 0x16d42e744f98bde) (w 0x184c2da87889937 0x327e2608506993b 0x13e2650c3551439 0x328e36c86130b6a)))))) (q (q (q (q (q (w 0x1372652ca2f0bc9 0x1b5c5ce4ca78982 0x32ae1e58a7a9953 0x32b628c83dd09b9) (w 0x2ce639c8a891671 0x108a657c25103b5 0x12b43484cb19086 0x32d653c84d69967)) (q (w 0x168a65bc55b13cd 0x16aa65cc57b093a 0x32f62898cbb895a 0x14c6295853109a9) (w 0x138265fc2910565 0x1b14660c4dd0052 0x331653882b29987 0x1d4a663c0bb1592))) (q (q (w 0x9840b24cc98cde 0x235c3774ccb8ea6 0x168a667c739199b 0x137a668c4ad0a26) (w 0x16a2669c0c707be 0x1b7c6014cd58962 0x19cc20285ee9807 0x1b7c5b744058dbe)) (q (w 0x335e2c0875296df 0x1b245b34cd98cda 0x336e05d82b296cf 0x1cda66ec22f0369) (w 0x1a8439a4cdf86aa 0x28fe3728a3e99c3 0x1392671c3550e69 0xf7427145cb8b96)))) (q (q (q (w 0x33962c2875289c7 0x339e336858f0ea5 0x29aa46ac8d510ed 0x19243984ce98a1a) (w 0x33b63858c5c99d7 0x1b5c38583a5169d 0x33c625185aa99df 0x141a679c7871151)) (q (w 0x141267ac5050902 0x1cd267bc6db0a22 0x18bc62f4cf98d82 0x23343fd82b299f7) (w 0x1b0428d84e099fb 0x34062c58cf699ff 0x832681c66d0ea5 0xa444284d0598ba))) (q (q (w 0x342630c86f89a0f 0x184c5504d0b8db2 0x343e0c785a89a1b 0x1be2625c6c51895) (w 0x1342824d118c4a 0x13042888d138a02 0x1ec44064d158db6 0x1b0436d86f89a2f)) (q (w 0x346e53783ea9a33 0x347636d85150df1 0x310a68fc1830b4d 0x2da45364c438db2) (w 0x1be435286c50d86 0x1b64004861f081a 0x29b63338c74881b 0x1ccc5b4c2bd0b9d))))) (q (q (q (q (w 0x1be435586ad1a43 0x156c2d14d238c86 0x190c32483ec9a4b 0x138e36784e29a4f) (w 0x143c694c6cb1489 0xcdc1594d2b8982 0x34be24f84389a5b 0x1d4c523867f0789)) (q (w 0x34ce30786ee9a63 0x344a61ec6e11879 0xb3269ac6ab0d6a 0x34b20a9c1531a2e) (w 0x15f465e4d178522 0x34b62c285a8997b 0x320a69bc34f14ad 0x15f42d14c838e16))) (q (q (w 0x34ee30586ee9a73 0x30ea69ec4c509c1 0x15d45474c3b8c86 0x2a1e54386ee951f) (w 0x150269fccc509ad 0xaca6a0c5770e22 0x344c0074b0b9616 0x137435a87309a87)) (q (w 0x1b2c22e845f1a8b 0x35261b582cc9a8f 0x2d9a6a5c4c71a25 0xd6452b4d4d8e16) (w 0x354624f868e9a9f 0x11fe348847f0d15 0x18da6a9c6710d15 0x104c2804d5583be)))) (q (q (q (w 0x329e1ee8ca69aaf 0x17326acc4c70a09 0x1a9c35c85d319ba 0x357632385d09ab7) (w 0x320a6afc6e905b9 0x2ff42e14c838d92 0x3586156885097fb 0x164a6b1c6cb09b9)) (q (w 0x1b8c5e54d65888a 0x359e2b884ec9797 0x6d2607c581181d 0xe8c16e4d69845a) (w 0x11841f74d6b8dc6 0x2b9a6b6c42f18aa 0xb3a573c4430942 0x2644024d6f93fa))) (q (q (w 0xb2c63582cf06c6 0x9ce139827c98d7 0x2aec33582750d15 0x10c20b427d8e6e) (w 0x35c621784390906 0x10826b9c6df0bdd 0x2cbc1fb8d7583c6 0x116429584409aef)) (q (w 0x228e37388a29af3 0x35ee33386df0bed 0x6d2514c51b1451 0x1e241158d7d8056) (w 0x295c39886b30b9e 0xd644974d7f8c86 0x2ed60c48bb49b03 0x360e05a80bd0ef9))))))) (q (q (q (q (q (q (w 0x1122547c4c7151d 0x31fa6c2c49d094a 0x27f41664c7f94fe 0x8cc187820c9b0f) (w 0xa9a6c4c7350e62 0xaca15dc0a70576 0x1b3c65348cb9196 0x1b842638c72994f)) (q (w 0x1acc1aa873298e7 0x2ecc0d24d8b8d4a 0x1f7c3bd87c101c6 0xec2784d8d8fc6) (w 0x235c4078739059e 0x10026c7c0e311c2 0x2afc4f34d9188d6 0x28040708d93901a))) (q (q (w 0x365e3f787089b2b 0x13ca449c4b71125 0x36661fb8b2f145e 0x17126cdc3cb0b8d) (w 0x2a1c26a4d9d8c72 0x367e3248a46950f 0x3686370857d1739 0x13ba666c9f11999)) (q (w 0x6bc5834aef95de 0x199c36f8b149b47 0x369e30c8d1c9b4b 0x30fa6d4c46107d5) (w 0x18143774c3f83a2 0x36b624184109b57 0x12b428c818f0b59 0x35463368d509b5f)))) (q (q (q (w 0x36c6362851d18bd 0x2a126d9c51f0df1 0x2c42f54db5863e 0x36de3fe8bdc8bd7) (w 0x21426dcc47d0b59 0x14642d64dbb8e06 0x29b26dfc4ad1b7b 0x29b2379c6a50de6)) (q (w 0x2c44774a6d8c32 0x370601583ea91df 0x192c6e1c66718fd 0x192425486909b8b) (w 0x372625885aa9b8f 0x29ba674c4c119d1 0x199c2094dcb86aa 0x41438a86be9b9b))) (q (q (w 0x291a582c31b160a 0x130467b4dcf8d82 0x329e2878ca699ef 0x612553c5fd154d) (w 0x1b6427c41858516 0x34062608d0089f3 0x1d42656c6cf1959 0x1b2461d4dd18dae)) (q (w 0x30fe30e8c3e9877 0x2f6245fc519117d 0x1b4c61c4bd98bfa 0x307e3718c1e9873) (w 0x35fa618c6df1861 0x1b346204d7f8d86 0x2c0e3008b029883 0x19a13ec61d04f9))))) (q (q (q (q (w 0x34a032c0650012 0x17da033c0cf0016 0x2e7a067c5f30d5a 0x131461c40d38c02) (w 0x17de2a9863a8be7 0x287231dc6251afd 0x182c4e74b9f8d82 0x2e842694c398c0a)) (q (w 0x123c0298b991b06 0x2f420f84210922 0x150c2a584408923 0x2af62d88abc9743) (w 0x1cdc5f686b50b95 0x172e06483590e6a 0x10ac34786710891 0x6e41f681f903ea))) (q (q (w 0x1394106802b08c2 0x1c3c386822f09c2 0x299c5f687370d6a 0x32636580c906b2) (w 0x246a0facb651925 0x358426b41f99552 0x22746da889a9553 0x2e6c46c4c9393d6)) (q (w 0x2f4c4024d618dde 0xac411e82ff0132 0x2ae416781e9056a 0xa4440787d90f0e) (w 0x84c1584805838a 0x1f643c3880503d2 0x7a2402c1c50522 0x18045ea824b0eee)))) (q (q (q (w 0x1dea3bbc0d3038a 0xb3c00c8bd30132 0x27ac4f882b50b8e 0xa443e987d10ffa) (w 0x714300819d0b62 0x201400882b49aff 0x214a402c2910f0e 0x1dec1ea86ff0976)) (q (w 0x5420e84551792 0x22a42e385c513e6 0x7ac0f48033100a 0x1de441988b71afe) (w 0x18042f28c2f0fc6 0xa443bb85b1038a 0x12fc4294777833a 0x2e6442944bf8e0e))) (q (q (w 0x2ef4417870107aa 0x2e5a1eac455109e 0x12fc429876f0972 0x8543bb83d50e0e) (w 0x171c2e2841d08aa 0x7a461788051152 0x18042f281eb0066 0x23321eac5b1038a)) (q (w 0x68c15a44bf9022 0x2c0c181108eef 0x2e3c0dc813d027e 0x27ce3868a668223) (w 0x2cba5c7c42b0d11 0x35dc2e3486390c6 0x2a2442388a5172f 0x12dc578886110ce)))))) (q (q (q (q (q (w 0x118439b4d778b62 0x27c439c8d6e9aff 0x135c6c18ba09adf 0x171a6eacaf11ba7) (w 0x1492679c2b519e6 0x375e2d385a9095a 0xc0617f83010595 0x8f4556caad0bc5)) (q (w 0xfdc2f04dd98482 0x271c069895e9bb7 0x16c46ed4ddd930a 0x300e3858c029bbf) (w 0x378638586e30d7d 0xd5e32583570e6d 0x19bc1198d891709 0x19242248577154a))) (q (q (w 0x1c2c6078a1d0e62 0x12b428c85a29bc7 0x379e30589689bcb 0x1fac6f4c8870ae5) (w 0x37b61fb84f09bd7 0x37be5978c45059d 0x37c637084c70a15 0x37ce220854509a5)) (q (w 0x37d606d8299059d 0x37de3b7879b017d 0xfcc54f846d0845 0x37ee10881a69bf3) (w 0x279a6fec26d0935 0xfb42724ccf999e 0x159c2b289c29bff 0x252c2b189568acf)))) (q (q (q (w 0x36e42d345678ace 0x36c0718df69297 0x1b842be850a9387 0x380625485a89b73) (w 0x16a2701c50d1ac5 0x2d3a702c49d0b02 0x27ac44b4e07872e 0xdec07082d09c13)) (q (w 0x383642084009c17 0x383e2b4856d14b5 0x384635286b909c9 0x1a423c0c78111b1) (w 0x247a709c265091a 0x73270ac9270a22 0x5523e6c77b0f9a 0x385448e407d80fa))) (q (q (w 0x18c4824e178dda 0x386e6c184409c33 0x2af42e284550c81 0x1e2a70ec19d0b62) (w 0x1dec3e14e1f8ede 0x1b5c5524e21834a 0x2f6c2968d969c47 0x32aa5edca3510a2)) (q (w 0x1b644ed4cab8b62 0x129c3444d978dae 0xfcc20f4e258c92 0xf12247c48f1c4f) (w 0x1a6c2f14e298316 0x235c4078a89059e 0x28044884e2b91c2 0xd841c88397122e))))) (q (q (q (q (w 0x1ba407485049c5b 0x190c3484e2f8992 0x24a449084ad1c63 0x4fa719c7590ebe) (w 0xad20afc13d02be 0x245c1488e35833a 0x249c48c82e71482 0x38e652e8b149c6f)) (q (w 0x4fa54ac6b71529 0x33a71dc2350466 0x5c7104e3d95f6 0x3732710c2b10566) (w 0xfcc2764dcd88f6 0x360c4084e3f8ada 0x1e7a720c3f707f2 0x82c1ae479f8ee6))) (q (q (w 0x2646fb4e43840e 0x15842ae884e9c8b 0x336e1968cda9c8f 0x2cc724c3c91555) (w 0x12dc59d84d30172 0x10c2725c3f907e6 0x761ef84df003a 0x10421efc1bb1655)) (q (w 0x33345004b2b8086 0x393e30885f09c9b 0x3946427883b0801 0x2b5669d8ad511c1) (w 0x2ae2729c0e110e9 0x1b5c3a74e55838a 0x39660e281ec9caf 0x2a2472a874101a5)))) (q (q (q (w 0x7a472dc7d113e2 0x278a72ec1c5033a 0x1b7c3a74e5f945e 0x38363be8e0c9cc3) (w 0x17e416e83f11621 0x35f42e64b118dce 0x12c43444e638b9e 0xa4052800e9ccb)) (q (w 0x151c2aa884e814b 0x1042733c7751bee 0x380a734c5150a3e 0x13046604e038982) (w 0x13ac1684e6b8d96 0x87c2e24e6d954e 0x180472e4e6f842e 0xa4c14a8a689cbb))) (q (q (w 0x39ce6898d569ce3 0x2af21d4c3a905b9 0x66c0f74e758796 0x2d561fb8b549cef) (w 0x2d8a70fce1f00b9 0x2d3a5b1c3ff01c6 0xb2a5a7c6e30746 0x203c5448bcd979a)) (q (w 0x1ce45448b549cf3 0x39ee027841296ab 0x21b273ec6071aed 0xae273fcac31156) (w 0x2c0420f4e81832a 0x6741584b018b86 0x3a161e584d69d07 0xac2743c0270369))))))))) (q (q (q (q (q (q (q (q (w 0x14342d24e898526 0x151461145a58afe 0x1792746c3cb1d17 0x9ac0f74e8f94d2) (w 0xf4c2e34e918332 0xffc5534e93833e 0xec3be4e95838e 0x3f618280fc9d2f)) (q (w 0x178a591c0c71645 0x27f44694e998d26 0x1dd274dc56501c2 0x72c5b14e9d81c6) (w 0x7a41478c129d3f 0x304e3c387d90562 0x3a8655c81e10561 0x6742d8880503d5))) (q (q (w 0x28ce1e58a32900b 0x1f8a751c0bd0ee9 0xec0f64ea58332 0x3912753c4010066) (w 0x12dc66784ed0072 0x3aa637788d70e72 0x3aae008819f03dd 0x13c2756c5851795)) (q (w 0x32542694eaf88e2 0xf5c2958c229d63 0x76a611c8350882 0xe8c0b2804704b2) (w 0x1fc2023c1831ad6 0x2fd426942598612 0x1b8c6f1430987a2 0x27144e989d50d9a)))) (q (q (q (w 0x11cc3324bf5930e 0x2f640f0886d154e 0x2f5445e88c91792 0x20d41eb8df29ad7) (w 0x37ce33285e29bc7 0x11a759c52d1199 0x22042ac40478b0a 0x12b429147ed8fda)) (q (w 0x2a9221ac4350866 0x1562291c6670dbe 0x22147538eb5887e 0x161466a4eb79082) (w 0x3aee44485729d73 0x21042208e8d0801 0x3afe1e884d29d7b 0x3b060e28df51555))) (q (q (w 0xa6a6c0c34f1b01 0x268212cc69704b2 0x4146c2429b9446 0x6242c281630b52) (w 0x7bc11d81ce9b0b 0x38042244ec383d6 0x60c1d187530cda 0x265c49789451342)) (q (w 0x7aa497c52912fa 0x63c6eb4ec58076 0x300e1cb8c029d8f 0x2752718c6271c61) (w 0x7fc0e74d4f9a9e 0x3b0c6fd81a703da 0x3b2e04e830c9d93 0x11a766c7590ae5))))) (q (q (q (q (w 0x9941e24047853a 0xd64385893c9d9f 0x2332768ca57190a 0x154c2204ed38e12) (w 0x1f243e18ec89dab 0x7aa76bc7730ef6 0x1f0c0e28e591bf6 0x24f276cc77b1c1a)) (q (w 0x10d26a7c9e11a9e 0x37ec0f64edb8c4e 0x1b346984edd83d6 0x27544e98181072e) (w 0xd361a68937129e 0x3252698c24b0705 0x375a76fc015083a 0x190c5bc4ee18b0a))) (q (q (w 0x67419682b89dc7 0xcf410288169dcb 0x3b9e10f8640902f 0x40c6034ee98572) (w 0x3bae1aa83c50272 0x305e60b83511709 0x3bb6292849d0891 0x16a42d3864f0e1a)) (q (w 0x337c1aa86c90e6a 0x17847614eef831e 0x296c3cc84770f92 0x3bc60f581ef0476) (w 0x68619581a10571 0x144779c61b0869 0x3bde3218cde9deb 0x1aac11488f105b9)))) (q (q (q (w 0x3be63648735078a 0x24a277dc7611231 0x2454495890f14fa 0x3bf62a3854514fb) (w 0x3bfe48b8ead1221 0x2442780c0db01b2 0x31fc1d289171922 0x249436f8675162a)) (q (w 0x3c043be844107fa 0x1b345158a1d155e 0x3c0e25b84ed0072 0x245c48885d9008d) (w 0x20ec06d80d90802 0x354220884f0efa 0x29fc3a740478072 0x199c6b98add0d66))) (q (q (w 0x246c48b84ad0c36 0x236451a84d70796 0x1b7c49084b70dde 0x60c7704f05924a) (w 0xff47828c911222 0x24a459d890f008e 0x2454490892b1e06 0x333c27484cf0dda)) (q (w 0x1ce427683f108a6 0x3bf41e583d311ae 0x28d426a84d71df6 0x11e25b86ef11b2) (w 0x3b8630d84ad085d 0x1c2c39a8c5d155d 0xa5c3f14efd8d9a 0x34c46681990cba)))))) (q (q (q (q (q (w 0x3c1654485b117b2 0x11a4783c6490891 0x1dec7828e0d1e13 0xb7c31c891701b6) (w 0x24ac39b86fb0e1a 0x24a4512834f14be 0x333c782c039122a 0x1bbc46b873909da)) (q (w 0x3c2e1e583d3096e 0x324448883971b09 0x243c49582df122e 0x3c3648d89151242) (w 0x11c7858b3b0eb2 0x235c39c8ccf01aa 0x236451a84d70796 0x24a2023c4b70dde))) (q (q (w 0x3c2e49589231906 0x199c3ab4f0f8ec2 0x1b8c2c283a3119a 0x245c48885b3124a) (w 0x27c06c882d07fa 0x32541eb8ab501b6 0x36c764409f8072 0x11043e287cf0efa)) (q (w 0x27c1f9841d07ee 0x15dc224409f8072 0x381466a86450eaf 0x12bc0c686270d22) (w 0x7bc132826f120a 0xf3400a801b1236 0x2cec2a2890f013e 0x333c3b0892b1e1e)))) (q (q (q (w 0x1ce427688e10fb2 0x135426b845311ae 0x12dc37788d9146a 0x24a204fc9231242) (w 0x245469b84af8eb2 0x14942d34e059246 0xe5c0c48d851d93 0x2cec488890f0b0a)) (q (w 0x289448b89291922 0x2464702892b05be 0x1bb448a8921013e 0x333c06a84e9099e) (w 0x236451a88d70e72 0x320c4b9409f8dde 0x35ea6c2c97912f6 0x2ac464a46158c2a))) (q (q (w 0x2ac676f83f7038a 0x38161e683f31555 0x296a023c047013d 0xa6a04fc3fd0382) (w 0x233214dc99f1b02 0x1dac14d4f0f8606 0x3c463af854f0a9a 0x3c46788876b12d9)) (q (w 0x18564d5861513b1 0x24a4789ca251255 0x15343af8f15922a 0x28d426a80471e22) (w 0x11e25b86ef11b2 0x1cdc5f686391815 0x151c2aa8aaa9817 0x446004f118172))))) (q (q (q (q (w 0x4400b81ee9803 0x3c6638b8a7c9e2f 0x1d2c53f8e3b0d19 0x12c40c68cd505ba) (w 0x243c482829d0dc6 0x6ec490892b122e 0x3c5c0f5826504de 0x2c47548011002e)) (q (w 0x23843ec8ccf01aa 0x24402e4f1b8dde 0xd940e78c1903da 0xfcc1fe815506da) (w 0x1f24788846b08ea 0x1e7c3b9877b0f1a 0x2e408e8123022e 0x1ecc3ec80991e36))) (q (q (w 0x13b401c88e10f2e 0x12dc37788d70e72 0x63475c4123999e 0x24ac48789051222) (w 0x186c6bd478d9242 0x1e3278ec9a31e37 0x3aa478b8f1f84de 0x48c64888e10fb2)) (q (w 0x48e37788d70e72 0x32464908f031255 0x1f7c0cc83fd1021 0x1c240f488cd1e22) (w 0xd8c1b382c50592 0x49408e84b7076a 0x1dd43be85570a8e 0xe404c80b90ef6)))) (q (q (q (w 0x15542a38c90823b 0x1bbc46b87390172 0x48c2ab8929199e 0x48e0238efb1232) (w 0xd3c69b8c0b1245 0x11c26880b1095e 0x23644f582a90246 0x198c3a441258dde)) (q (w 0x1102384c43f0e06 0xb7c48b4c918792 0x248c5788f049e43 0x1ce42768ccf1a6e) (w 0x28d4269801911ae 0x12dc09286ef11b2 0x1c5c77d82a9008e 0x34de13487de824b))) (q (q (w 0xae2092c125095d 0x248a782c1970656 0x3c9618f8f2394ae 0x3c9e0cb82130571) (w 0x1c22794c21503dd 0x175c702820306ea 0x65c4648c951562 0x36c52a877d033a)) (q (w 0x1e1c3ec880f0522 0x13b401c88f511c2 0x114c66788d70e72 0x28d425b84d509ae) (w 0x2332384c6ef11b2 0xf247028e410e06 0x3cae05a84b70796 0x3b5e00c83cb1dad))))))) (q (q (q (q (q (q (w 0x225a796c1251229 0x243a774c19d1dd2 0x295c70283550a8e 0x22f4774892307ae) (w 0x23843c3877d106a 0x1ce4276803913d6 0x114c38b8ccf11ae 0x28d425b84d509ae)) (q (w 0x2faa797c6ef11b2 0x6244918ef90d92 0x24440ce831f071e 0xa5406c82b50566) (w 0x3c9415c4beb81aa 0x2fac797819b07a6 0x333c4708787122e 0x236451a84b709ae))) (q (q (w 0x66c3844beb8dde 0x23843c38beb14aa 0x3bd476147098dde 0x2bc45ec891b124a) (w 0x134426786ed033a 0x248c0ce85c9078e 0x1dcc3e4835514ae 0x337c31c80b5017a)) (q (w 0xbda5f5c0bb121e 0x1bb43848beb0586 0x28d447087d909d2 0xe41f888d913d6) (w 0x1bbc46b873909da 0x3b0a384cccf096e 0x387a5f5c41d07ee 0x3be60f78ef58122)))) (q (q (q (w 0xac410ec213043a 0xdd43ef807f032e 0x11347068e5506f2 0x20d479583d70876) (w 0x2f43ba87951b06 0x175a792c291016a 0x1c22795c291032e 0x4967968efb024a)) (q (w 0x2482384c19d1e55 0x151c19e4125824a 0x49609284ae9e57 0x1f7c04f87cb1d85) (w 0x278c55a409f83d6 0x1d7c09247cb93ca 0x263c6418af8824b 0x273c6e2888a95f3))) (q (q (w 0x3b8c6e2c9d5126e 0x35ca57cc3c715f2 0x1844771c6670b6a 0x27844e989d91e5b) (w 0x38142a3854515f2 0x67464a841907ee 0x2be61f88453032a 0x2fac3948ee91929)) (q (w 0x22f43e48af90572 0x1f6406a877d0ee6 0x114c4f588e10f0e 0x236451a84d509ae) (w 0x235c39c84ed0072 0x2be666784b70dde 0x27144ea8ead129d 0x1122797ca57130e))))) (q (q (q (q (w 0x3cce2508f318952 0xc7c3948f2f1251 0x36415a82b3033a 0x204c7954f2f852a) (w 0x8ec1d78779013e 0x7bc14987291e4e 0x5415a82b903d6 0xe42298af90336)) (q (w 0x235c39c84ed1e5e 0x236451a84d509ae 0x23843ec8787096e 0xf5a394cccf0dde) (w 0x22043f4883107e6 0x20c6229855910fa 0xfcc1fb87ef1099 0x20b41fe85b29103))) (q (q (w 0x233444083d7156a 0x2be622988310e46 0xfcc44087ef1da5 0x49439480469da7) (w 0x37166e289868e53 0x248c795cc831255 0x1d9c0ce8f0a9e5f 0x1c3c1d4898e9e6b)) (q (w 0x37146428c830d56 0x2db44ec43a98756 0x8e41d489e113a6 0x30640f481bb039e) (w 0xea63b3828f0526 0x2334190852d10f1 0xfdc72083a90562 0x1f6446b80bb096e)))) (q (q (q (w 0xfc437788e10f0e 0x1dcc3e4877b1b06 0xea63b380b5017a 0x320c35582dd131d) (w 0x1b8c6094dc5990a 0x37166e289229e6f 0x37144f08f371319 0x6ec0b783b506c2)) (q (w 0x30640f781e91c3e 0x20a414782930556 0x37163b3877b0fb2 0x29a4706843b1d6d) (w 0xebc195832103d2 0x2ec1d48dc50562 0x1e1c3ec80b5017a 0x5046c186ef11c2))) (q (q (w 0x3b9c44e43a98ece 0xea45f485c91b8b 0x23644f580d51e6a 0x2d405e879f0dde) (w 0x134401c8d83117a 0x1c6c3b643a98ece 0x240c25b8e41119a 0xff44264eb7855a)) (q (w 0x154c38d8de3119a 0x1b8c16e4ee7896e 0x24b41aa897c9e6b 0x3b9e773876c925b) (w 0x28d446b82ad1d6e 0x2d43bd86ef11b2 0x3ade6c18903017a 0x3cde2a98545109d)))))) (q (q (q (q (q (w 0x1dd41f98f398eda 0x2d405e8d831206 0x3cf653f8f349e77 0x1b8c60983911231) (w 0x34de1368d369827 0x304c0dd8b6d1311 0x387c4918d3703d2 0x154c6f183fd1d86)) (q (w 0x12dc14982ab0eda 0x1dd41f888d9146a 0x1dcc3e48d831206 0x3cec49580b5017a) (w 0x1bbc47087d91d6e 0x28d446b8f3b1dce 0x2d43bd86ef11b2 0x2db66c18903017a))) (q (q (w 0x172444e872b0ed9 0x13441d48b6d033a 0x1bbc46c89eb01aa 0xea601c8d831206) (w 0x17542da8abb1271 0x2db6364864316ce 0x304e32186270ba1 0x14da6f1c7671e15)) (q (w 0xff41da84410292 0x7fc70f81cf02de 0x306432081ef03d2 0x1a6c14982ab0b8a) (w 0x23843ec88290d2e 0x1f2445e877b0f3e 0x27ac0ce80390ee6 0x914048416f91b2)))) (q (q (q (w 0x1b43ef8e1f1b22 0xc840f781e91c3a 0xac41d783b10656 0x6741e583d102de) (w 0x1f6405d87671bc6 0x27ac47087970f0e 0x1e446c188bd1082 0x2f405a80390eea)) (q (w 0x1ce427683a909a6 0x236451a8ccf11ae 0x1db20b7c4b70dde 0xf2442788cd0dfe) (w 0xab425b83f31c82 0x133c3768eda8763 0x1ce427683f109d2 0x28d426983c711ae))) (q (q (w 0x246c02884b711b2 0x178c12081ed1246 0x1c0434987df14d2 0x23843ec876d0e5a) (w 0x11543ba8a8911da 0x134c64a843b1c1a 0x333c01c88d9146a 0x1bbc46b873909da)) (q (w 0xabc1d88241896e 0x2f405a8775032e 0x134c01c8d831206 0x235c39c84ed0752) (w 0x1bbc46c8a35199e 0x29a26f1c16f096e 0x10ec7068241064e 0x236451a84d3192a))))) (q (q (q (q (w 0x1ce42768ccf0072 0x1db425b86ef11ae 0x3adc19a82229d6f 0x325422b845503d2) (w 0x1f643b987c917d6 0x1ce4276803911c2 0x28d42698ccf11ae 0x1db425b86ef11b2)) (q (w 0x7ac69b8e1e9db7 0x1dd41208eb7064e 0x134c3b987c917d6 0x333c01c88d9146a) (w 0x12dc46b873909da 0x1db437788e10fb2 0x5fc03e42419db6 0x7fc13680ff06fe))) (q (q (w 0x1ecc76d82410402 0x1e943ca881b0f3e 0x10f421d87750f72 0x1dcc3e48beb192a) (w 0x13b401c88e10fb2 0x134c66788d70e72 0x12dc37788d9146a 0xe46c189031bc6)) (q (w 0x13b41d480b5017a 0x1bbc66788d70e72 0x1f605d816f096e 0x1bb479a839105f5) (w 0xaa4158828f0483 0x6ec3c38ccf01aa 0x1bbc47087d903d2 0x24641c88c1486ff)))) (q (q (q (w 0x59c12082a3041a 0x1f7c11c82450122 0x1e44470879700da 0x2f646c883350376) (w 0xdfc18f8727064e 0x7bc0f48e1f122e 0x1dd447087d90552 0x2ec42080bd016a)) (q (w 0xf2c49583d1033a 0x28d41d484d300fa 0x5bc3b680d511b2 0x13b401c8d831206) (w 0x12dc37788d70e72 0x9060928729199e 0x34dc11d8e1f03d5 0x3a221bfc7750fbe))) (q (q (w 0x904614837f064e 0x1f6405a80bd0eda 0x360c48188e10f0e 0xf2c0ce816f0072) (w 0x13b41d484d300fa 0x1ca466788d70e72 0x1bbc46c8a35024a 0x387c761407d896e)) (q (w 0x4940918d8482df 0xed40a4812a8483 0x37ec19882190753 0x29a260ac16b034e) (w 0x52c1da83310646 0x7bc0f48e1f0122 0x3dc095414b82d6 0x38340a583af1832)))))))) (q (q (q (q (q (q (q (w 0x325421d844d08ae 0x1f243e18c1517d6 0x1e7c3b9877b02d6 0x90426980191c8a) (w 0x2643b383ab00fa 0x1eb43ec88290e52 0x236451a88e10f2e 0x235c39c84ed0072)) (q (w 0x52e66784b70dde 0x5544ba83611b49 0x25ec4bc847507fa 0x49409181171e22) (w 0xe447087b30132 0x1bbc46b873909da 0x1f7a08bcccf096e 0x7b21b2c36506da))) (q (q (w 0x55403b82451c3e 0xed419181150fbe 0x1de3ba836502d6 0x306413780f71811) (w 0x2bc41e88077075e 0x5ac3c8811709a6 0x39143cf87750ef6 0xeac03e80170332)) (q (w 0x20a439480990ece 0x23843d687b30fb2 0x13b401c88d9146a 0x12dc37788d70e72) (w 0x245208bc14b199e 0x48e1d5807d0246 0x387c19880690751 0x5ac04c81ef00ee)))) (q (q (q (w 0x9bc6b5816e80ef 0x1df43b987c900ee 0x641e88e450f3e 0x45c09184d315e2) (w 0x2a2427680390296 0x1ecc3d68a350e72 0x235c04c88290fb2 0x1bbc66788e111b2)) (q (w 0x1ca409284b70ece 0xb7c48a407780fa 0x48e48c8917022f 0x52e1fb841d1dad) (w 0x5ae3be89030ed9 0xca638083290e59 0x1de03b807d0245 0x55203ec43b1d69))) (q (q (w 0x552121c243048a 0x90c0f4823f047a 0x9c211fc7b30fb2 0xea624b8243811a) (w 0x7a2394cef503d9 0x552604ca6906fe 0x387c125824d02d2 0x383453481ed10da)) (q (w 0x1dd43ef843f01f2 0x11043e781ce82d3 0x3aca3e7c3f307ee 0x6742298e05109a) (w 0xa4452a84d509ae 0x1092436c3f7096e 0x113c534cab903c6 0x14b443c855906c6))))) (q (q (q (q (w 0x12dc0ce8e41119a 0x305626888850522 0x378e0f481bd0fbd 0xac41d7832b0642) (w 0x29341274e458522 0x363460c8367037a 0x23341e48e050e0e 0x21b460a8e4109a6)) (q (w 0x203c1f983f70cc2 0x237c42488d9146a 0x23243bd84b711ae 0x23843c38cdb0efa) (w 0x65c0ce82910dde 0x135c2298c948cc3 0x7146354c1589aa 0x10ec03e8eb098d7))) (q (q (w 0x30546358e0d1d13 0x39140ce81970cc2 0x1f64407876719b6 0x236451a88e10f0e) (w 0x1dd425b86ef0522 0x21e2330c77d110a 0x3ac62968e458606 0x3ace1f989031e71)) (q (w 0x6f410983030fbd 0x7ac0f782b1119a 0x2bc420e83b1109a 0xfdc4368eb309a6) (w 0x28d447087870fb2 0x1bbc46b829111b2 0x240c3bd8775096e 0x30521d8c6610efa)))) (q (q (q (w 0x3b9a759ca55033a 0x240c3bd88d70522 0x28d41d886610efa 0x3ad60ce86ef11b2) (w 0x1c042f1824b1b19 0x39540b5872d0d26 0x10ec22a8e0d038a 0xabc75a84d3192a)) (q (w 0x23b4407819d032e 0x198446b82911512 0x236451a83b11d66 0x38c37788e10f0e) (w 0x213275ac4b701b6 0xc9c19a88cd1812 0x1dec148816b0e3a 0xc9c1bf8de282d7))) (q (q (w 0x364423a821d0eda 0xac40b583d51c1a 0x3acc05d817b1d6a 0x240c3dc86610762) (w 0x36c3be87751082 0x1e1c3ec80e301c2 0x236451a88e10f2e 0x1bbc46b82911512)) (q (w 0x66c52a416b896e 0x30646f143b1817a 0xa44158832b0642 0x1c760f18ab88cc3) (w 0x21e4227830714d1 0x2214268852d0ab2 0x8f40f6452d8176 0x1c1c6c681bd1572)))))) (q (q (q (q (q (w 0x134c20e83c90882 0xa4425b81970a5a 0x10740f7452d87e6 0x3ac419e84d30426) (w 0x12dc29682b10606 0x134a296c0bb0522 0x14b479b86ff1922 0x12dc1488e41119a)) (q (w 0x3a22296c3f3102a 0xea240ac77d110a 0x92403f43a980da 0x84c180837e94d3) (w 0x3be40f282429923 0x1e1c1d8816a8487 0x242a0b5c6ef11c2 0x242e4ea894f1d72))) (q (q (w 0x3b226f1cc8312a9 0x27826f1cde30b0a 0x1bb44858de3190a 0x272c64189c49217) (w 0x28b2485c90b139a 0x27544e7894f0b0a 0x1bec0b3890a9397 0xb1c3b688cd076a)) (q (w 0x106c04781ed0592 0x1fc78884d3083a 0x37ec0ff82170432 0x12dc27484cf034e) (w 0x1f6441480e111ae 0x236451a88e10f2e 0x1e543be89030dde 0xfcc20c87c30eea)))) (q (q (q (w 0x38c06d877b109a 0x3c44269479587ee 0x2332485c1ef083a 0x1ac163812b0a6a) (w 0x134c20e83c903d6 0xebc13783b30482 0x1e443d680e10756 0x1dec42687750f4a)) (q (w 0xfcc3ca890b07ee 0x4940b580471d52 0x236451a873909da 0x36c07188e10fb2) (w 0x1dc66786ef11ae 0x1df4481876d096e 0x333c06d80e3024a 0x9ac3b643af80ee))) (q (q (w 0x1f643ca890b075e 0x3aa446c8a3511c2 0x240c092816b008e 0x333c06d80e30efa) (w 0x235c39c84ed07e6 0x9ae25b80770dde 0xb1c46686ff1c95 0x155c269841d1dba)) (q (w 0x23843ec884d04d6 0x11c75488d9146a 0x1dec3e1812502d6 0xfdc66780e301b6) (w 0x1bbc46b873909da 0x2bc2135c4b700ee 0x36c1f9826b1e22 0x3aa446c8a3501c6))))) (q (q (q (q (w 0x1ce4276816b008e 0x333c25b86ef11ae 0x1db2135c077024a 0x10ec64a84d3023a) (w 0x69c0f481c51c1a 0x1f0c3be8903096e 0xebe07180db0ef6 0x40470f81730255)) (q (w 0x325421d843d1db2 0x235c25b811d09a6 0x1eb43ec882901c2 0x1bbc46c8a3511c2) (w 0x38c06d87750f4a 0x240c10b82190eda 0x80406d80e30efa 0x1ce42768ea9075e))) (q (q (w 0x1f6446c8a35096e 0x1bbc46b88e11052 0x21e44664101999e 0xb1c706884d087e) (w 0x80408081e9038a 0x23843ec8829075e 0x1ce427688d9146a 0x3aa425b86ef11ae)) (q (w 0x38c06d877b0efa 0x9bc3b64101999e 0x5ac1d582408433 0x1bbc46b873909da) (w 0x49403b8ccf096e 0xebe78a89188483 0x10ec64a84d30482 0x40410c8e1f1db2)))) (q (q (q (w 0x236451a88e10fb2 0x1ce4276816b008e 0x49425b86ef11ae 0x38c06d877d1206) (w 0x4061358077199e 0x7fc39686651d31 0x34dc0f481a7042e 0x3b6419481c51c3e)) (q (w 0x325421d84551c1a 0x1f64080855709a6 0x23644768a3511c2 0x5ac0238ea91512) (w 0x1bbc46b873909da 0x23243ba8125096e 0x36c3bd87c30efa 0x9ac03b8ccf01c6))) (q (q (w 0x1fc408a83b48203 0x31ac0b98697058a 0x66478884410eda 0x396456a83091c3e) (w 0x240c70681c50b62 0x93c3ef42198efa 0x90614b82c5058e 0x10ec48a8f031251)) (q (w 0x3772162c92b087e 0x6ec16289cd1e3a 0x21e418382c58596 0x38c3be83f10586) (w 0x13b4239843f01b6 0xc8c1da43b3896e 0x6f416481730fbe 0x16f40f781e91c3e))))))) (q (q (q (q (q (q (w 0x2a2412083b3119a 0x86423a84730eea 0x203c4f5826b0202 0x47426980db01c6) (w 0x3aa447088290fb2 0x1ce4276816b008e 0x28d40928ccf11ae 0x12dc03b86ef11b2)) (q (w 0xb240b983b4823b 0xcc474881e91c3e 0x38c06d811d0332 0x3aa447087d91052) (w 0x1ce4276816b008e 0x333c25b86ef11ae 0x4041358077024a 0x1df448181250eda))) (q (q (w 0x1dc66780db01c6 0x383433280d2823b 0xb120b9c77d1192 0x5cc2398c19052e) (w 0x203c16183ad04ce 0x5ac1f88a8911c2 0x1bbc46b873909da 0x404135877b096e)) (q (w 0x333c06d80e3023a 0x233208ec12500ee 0x9061658219860e 0x99e14b81e10b7a) (w 0x240c092811d0ed9 0x333c06d80e30efa 0x3084396411d80ee 0x3b0456a86ff0b82)))) (q (q (q (w 0x1ce42768e0d038a 0x6f419487de858b 0x7bc0f681990b82 0x246c77989248647) (w 0xb141fe832300a2 0x203c27484cf0dda 0xfc447688e10fb2 0x1dd446b873909da)) (q (w 0x17dc66780e301b6 0x3aa42ab84d3078e 0x12dc37788d9146a 0x38345ea8172858b) (w 0x24ac5da89108647 0x4aa1d6c9210663 0x5f40358271147a 0xca43808baa80d7))) (q (q (w 0xc7c0358d37052e 0xc8c21f8919075a 0x134c16282651852 0x4743b385570bee) (w 0x1eb4070826b0202 0x23644768a3511c2 0x5ac0238ea91512 0x1bbc46b873909da)) (q (w 0x1e943c88125096e 0x36c3ba87f70f72 0x1ae03b8ccf01c6 0x4aa080c17d0255) (w 0xa5c18082cb060a 0x71470f80891a6e 0x10ec22b8e0d1db2 0x4763ba84d1192a))))) (q (q (q (q (w 0x11c03580b914f9 0x235c39c84ed02d6 0x1dc3778125199e 0x37f43f2426b896e) (w 0x1fac46688590e02 0x3cdc2a287f90882 0xfcc212844f04d6 0x134c78b88df1092)) (q (w 0x6f446c8a350032 0x440f582c7038a 0x1ac00b88e10fb2 0x1ce4276816b008e) (w 0x1bbc46b8ccf024a 0x2462135c4b700ee 0x9ac162cf1f1e1a 0x3c5c05c80e101aa))) (q (q (w 0x11c03588e10fb2 0x235c39c84ed02d6 0x1dc3778125199e 0x9bc19f426b896e) (w 0x206442e830d0936 0x2efc45e88bb0a5e 0xc1610a864117e6 0x1cac52d87a91d95)) (q (w 0x10941828e8d1d7a 0x85425b84d307e6 0x2f145f48693058a 0x714163826b1d26) (w 0x7ac26981bd0592 0x6400b8f170172 0x5ac023806b0022 0x27ac39c884909da)))) (q (q (q (w 0x38407187d9146a 0x236446b88df01aa 0x1dc3778ccf11c2 0x3b4a035c125096e) (w 0x38143e782950406 0x381203bc3c9096e 0xf2401c807701b6 0x267c641899880ef)) (q (w 0x24a45b6892282d7 0x1c1c3ef826b8472 0xab43ba88cd0df6 0x150c26a80991c82) (w 0x7bc0ca819700ee 0xf1c1e6841d03da 0x28d456488e10fb2 0x333c276803911b2))) (q (q (w 0x1bbc46b873913c6 0x374c2694077896e 0xe446c8a3500ee 0x1ce427683f3199e) (w 0x1de25b86ef11ae 0xa547698f0f0565 0xb1625b88811c0a 0x152c5d08d8309ae)) (q (w 0xc161f984b70a86 0x233413886fb04d5 0x6540cb82ad02e2 0x1fd43e48ec30f3e) (w 0x34da135c0990ee6 0x38446681790e0e 0x16743db826b0522 0xf2470287730eea)))))) (q (q (q (q (w 0x39041e3841d0836 0x13542698099017a 0x1f6403b876b060a 0x237c44888e10f0e) (w 0xe446c8a351592 0x1ce44f18ccf09da 0x1d9425b86ef11ae 0x325476f8e7680ef)) (q (w 0x23343e5884c84d7 0x65c40c833d0606 0xacc15a88351066 0x1ce4001829507ae) (w 0xa4c11d809e860b 0xec479382b503d6 0x325476f826b0336 0x1f64268876b060a))) (q (q (w 0x28d456488e10f0e 0x1ce4276803911b2 0x333c25b86ef11ae 0x9ae2a5854300ee) (w 0x3fc0f4823f039d 0x8fe3ec8293055a 0x21e4185830702a9 0x166c3d9823f119a)) (q (w 0x1f243ba87a50f3e 0x273a11fc0990ee6 0x1852182c9a51e36 0x2752182c305190a) (w 0x6ec18289e1190a 0x1bec43c83071572 0x213411f8291119a 0xfc440789e508ea)))) (q (q (q (w 0x13b401c80990ef6 0x34dc0b7423f8e72 0x1f243ba8293055a 0x5c4138416f8ee6) (w 0xc1c100820302aa 0x5bc46688790616 0x21343ba87f70f3e 0x3a820aac0990ef6)) (q (w 0x233443c8eb1060e 0x8fc42681550522 0x1dac5d089e508ea 0x26405e8d830ef6) (w 0x203c2a1826b09ae 0x23843c387b30fb2 0xe446c8a351592 0x1bbc46b873909da))) (w 0x55603b8ccf096e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,7969952820925856006277),(35,3407744426338527382975780057587732),(50,109962438246537),(51,116560313417877),(53,415984427043286279477340577833),(59,171522419611207448545668777773408484499497),(62,12839492374438441771036),(64,4422080338314117699579800034803847),(66,557139212270719285252192338054),(67,4219251282054889266484086431613062),(75,62870636662092569238446216),(78,10404368998033204142103),(79,221502996905067614755245850329550170820898592370262022),(80,129660319644891343849947155),(82,108312298430598),(100,1139536064345972893),(103,1071984270166769830),(105,13208364209366676987945),(126,10404369016175280226331),(128,392052476234110596686111361828399920316428),(131,1126021967331434643),(136,37887561961829607508515083702670434452),(139,12953509940),(142,1044819714951541797070654069255539213228645758164578499737842310234116),(145,4295409716),(146,415986241059241028724246356009),(150,703187724824897537175839735820),(165,27038940047804415795905038687118715783924815118342),(169,232751467765222564116929134614),(170,1405115747668105097857588212984783427296731177),(175,8228094621026117386380),(180,1206579395054879264353954196841891402930007362878228214262162291474436),(181,1148523466418061376),(185,3992004909632995348338952957051789827819749380),(194,1148524020469325969),(208,11363649248705133256724),(250,1035937876733272169),(252,109960826789897),(258,220455974060076),(268,15237452002731777024050),(270,221518342828355277054510710555201892733420410266238980),(273,130870204740245898366582796),(276,1139544858761240750),(288,1022632167816675406883517251622),(289,1024599754348577035660568129026248279632649577787727660237836303515652),(295,130870278536229392593764366),(300,68629589608636693250689688603432738834),(307,68627683079462087417355803352367439909),(313,106115355779241),(315,106115355779217),(318,1139540463600345245),(320,9261373529272213880982),(333,7084364945114576453660),(347,128150748948012475185659933),(349,102266796662933),(354,2531913117983357104385650064732558056056827108494764310534),(361,128150822743997068924469279),(384,1396149423549374502),(388,881516070503235683983752314957),(390,124826092160020613624643610),(397,9076897086833086128283),(398,75564874335441879278280861),(404,14020088505352482938909),(408,8301904131263285936158),(416,106115557138606),(417,106115557081245),(421,616568497283720817802066059390),(422,4624939093347372650784298522361884),(427,16980025517),(434,1783461190794838047),(447,402911603858813451965425447752158568038404),(448,11732696719620923899934),(450,869299739899117598),(452,106115691282591),(453,140200686117036),(468,138237650393957466589269791549364583468348849769278822131506937860),(471,69277554573364),(472,11363577185613537157125),(490,59488956659663841706005026728650768388),(495,9076870067985173766183),(514,9408884439714182586569),(518,1121523315305422983),(538,614088385079247602024996962440),(544,224306412503116),(575,129757943029936),(580,131401304367238),(583,99135754568063921825587268),(584,462838519469914276700740816795513250979861),(599,16912474233),(607,124836643967869845626306610),(613,1139538263033618601),(620,15827720793143261036564),(623,118761551593620),(625,8449581680390569533588),(627,1139540462594072724),(636,9187550532977523703905),(641,999917878962077846),(644,1013428127551529110),(657,140204712976606),(662,51354817150140019961987374037044117333453651385590727292082496095385637291815695707947012),(664,1531276106215890964),(666,1270082716897075218),(667,126035018123768025208995866),(680,3121461),(691,1144031963700273247),(722,8302003224201131196575),(729,213861857525859),(741,9335151505514488570013),(744,1062977070777794724),(747,421971238504781358268365899946335844483076),(756,1076488417469587590),(757,118761550553109),(758,131404995559591),(761,118761551470739),(763,15385147564608570695757),(797,1139547610291798184),(816,67134046384001826190791403099948130340),(847,1927607717301207090),(889,140204444655847),(900,51510160846302823079829717666335080452),(910,93694038664126020339408905),(916,221518342828355277054247029325927264733150741308424196),(923,16980476092),(924,3383639),(937,140203706269886),(938,8486322015906839584791),(939,1148541615004565708),(951,213856219611140),(952,1135044007576961088),(953,216055242866692),(954,218254266122244),(955,11363649242107861958661),(956,213858904293420),(957,222652312633348),(958,224851335888900),(959,13134568226422340083780),(960,113945243463828613737652292),(961,31133308234815862091358230),(962,8412616123095850721344),(963,3547445),(964,9187541525778134745284),(966,567506331620311056),(971,3547409),(972,216057927548972),(974,3252501),(975,1992383480595044417540),(977,3186971),(980,3350811),(981,3514653),(982,3547421),(983,16783410208714565355270796704385048598),(984,3514655),(985,3547423),(989,3350817),(991,3219749),(992,3252517),(994,3350821),(995,3186983),(998,30829305680793252013326340),(1002,10957658747848140128288),(1003,3481897),(1004,3547433),(1005,126034501461787381667758092),(1006,128452353101016640017170444),(1007,217707194990636),(1008,128452426897000134244352014),(1009,222105241501740),(1010,224854020571180),(1011,126941269622481847775969294),(1012,213861052039244),(1013,216060075294796),(1014,37480242601799905253621788),(1015,222657145061452),(1020,218259904036963),(1022,3416373),(1023,16711589942),(1026,71951727107388618047669606339116867622),(1027,107598124629397786098835497),(1031,3547447),(1032,224307217989731),(1034,3791295480421495988646941484540379647260540932),(1035,37479061866046405432672284),(1036,3350845),(1038,38083524784862568542208030),(1039,3350847),(1040,1139531116745236680),(1043,8560320698775009566884),(1045,3187015),(1047,3252549),(1048,20605062413339159585956242541011763204),(1049,3318085),(1051,3187055),(1053,3252551),(1054,3285319),(1055,3318087),(1059,3481929),(1060,3514697),(1061,216060880781411),(1062,222108194734179),(1063,217709342736460),(1064,1878068121400131634),(1065,1945622115810689074),(1066,14757962780698666025018),(1073,12581143384562709635110),(1074,12581242475300793319484),(1076,3514709),(1078,309080196931331938853694193014916120376367108220665862),(1080,9408852906269715611798),(1082,2109625640725028670359478737354774),(1084,15053110685878018850874),(1085,3285359),(1088,30226798351064124178899015),(1089,3318109),(1093,9408979018052250345622),(1096,3514721),(1097,31133566489239492302766102),(1099,881506399244266231986032812052),(1100,9408979012007151444116),(1101,107598382910851808959569961),(1102,126034354072493372836585513),(1103,1148541615004664012),(1105,75566866777478066511241399),(1106,3481957),(1109,2941225),(1111,3449191),(1112,3481959),(1119,9335065928324669931654),(1122,1134992872366907445),(1123,1026930674324283433),(1125,762589200042650530362150666244),(1126,1860053722890649650),(1127,762589200042650530363560067078),(1128,15385071003414905503780),(1129,11437373174605322534943),(1130,1544768760739938326),(1133,139101174472878),(1137,76473007636265341965115548),(1138,1071984270032773325),(1139,140202833862860),(1140,1139548161054711981),(1141,11437553330685045284895),(1142,3416445),(1143,9002984002601855000597),(1144,869298093920936096),(1146,3383679),(1147,8302007721203017785480),(1148,3137895),(1156,495234353321644931647052955664),(1174,9334903781686459678748),(1175,4503170339070461922727576373280796),(1189,123709555335328),(1192,9298185943824139460677),(1211,8707673920001390084148),(1241,1067469668241670228),(1244,1135023662853529684),(1249,26296165952668867930267652),(1253,68917073527555444242677790),(1265,12618036868861838114889),(1266,12618036870511105556559),(1267,1540282755446382614),(1268,6383316631413488566420),(1269,3416421),(1270,2810185),(1271,886458763716739087168616841238),(1272,3383607),(1273,139102919237789),(1274,113260906021007),(1275,1071984270166614182),(1276,140203706269907),(1277,8486403092793753395252),(1278,1540282755446104086),(1279,1396149973036736534),(1280,11437373172956055117855),(1281,140204713124076),(1282,140204713017557),(1283,1531274456680013844),(1284,257517220870620737397615394824),(1285,73751411787513494880026761),(1286,12617964806318856790047),(1287,7969952822025367494789),(1288,126456656355462),(1289,1067452076055625780),(1290,139104798802156),(1291,13208364209916567396422),(1292,119305065365576),(1293,119305065463880),(1294,140204713083068),(1295,2810197),(1296,123709958062281),(1297,140204712624309),(1298,140204712665269),(1299,1139547611433074904),(1300,1121531562716569813),(1301,140204712566957),(1302,1148544913472061599),(1303,2941271),(1304,26296534923593984560586772),(1305,107598235323379625314820132),(1306,3416405),(1307,128101158518856),(1308,12282306624),(1309,4295409704),(1311,8523368657784919367830),(1312,8053588008),(1313,12147228712),(1314,9002984002601856114889),(1315,1148557009576886460),(1316,9408852905719019782279),(1317,140204712829133),(1318,1396146124410445839),(1319,972894631259349140),(1320,130857723297873),(1321,123709555286176),(1322,1387138925356941332),(1323,16980418748),(1324,139104663568468),(1325,3320765255823988736044),(1326,1148557009240989885),(1327,139104999710901),(1328,139105000128573),(1329,9076901584935490994326),(1330,1148547662855143593),(1331,139104999612573),(1332,9961593115210722435078),(1333,1139529467276443796),(1334,140204444541154),(1335,16980222140),(1336,2793781),(1337,1535756613347213332),(1338,25692699239112873404039188),(1339,25692699239113973116993556),(1340,12581165904211053658180),(1341,257522057164249056065618214932),(1342,69277554475036),(1343,140200551833772),(1344,9003056068993060806852),(1345,138544975421525),(1346,16980082797),(1347,4464580490782197825556),(1348,3383655),(1349,2941285),(1350,13171443699621292458022),(1351,1139534415481462938),(1352,1531270607113969684),(1353,140204712829116),(1354,16980476083),(1355,16710549556),(1356,11437553318590417354790),(1357,1387154318989631508),(1358,9187586568371679437001),(1359,1540282755446382662),(1360,1121530463204991192),(1361,12618144956902162448454),(1362,1148557009711120606),(1363,13208413748962578186278),(1364,8458606640825314068308624958464037),(1365,3320765255821304053764),(1366,886458763938104537795170590758),(1367,139100905971886),(1368,3300651863963010237463783144844842611832406022),(1369,1387141674270367780),(1370,30226466255621554296102916),(1371,9224371956382669463709),(1372,1396149973036736550),(1373,139100905914525),(1374,107598235332395619655786537),(1375,3514711),(1376,2810167),(1377,89464348029142593159110694),(1378,11437553318590417379366),(1379,76473634987712128990462130),(1380,12544222866021097578525),(1381,8781695133509798650032),(1382,16912474209),(1383,136905640370273),(1384,12885942369),(1385,136901345402977),(1386,36573843420999817516859428),(1387,17047715937),(1388,16711491636),(1389,8781695134059420057773),(1390,130857454665901),(1391,631425893670432554441829171358),(1392,13134568226422339821604),(1393,136904768676053),(1394,1400671166997774358),(1395,9408974512256620175567),(1396,1824010081726464031),(1397,130857454641328),(1398,140204578291884),(1399,28412966863738020437475350),(1400,12544240884268099321929),(1401,9298230997419579277484),(1402,67102393593621030745907350),(1403,8412616116498780954676),(1404,37726126181547741106013351828446088737181460037636),(1405,1040433780048076967),(1406,1148538315596882077),(1407,9335151507164830122148),(1408,267426484283635819374929559620),(1409,31133566403654604560826376),(1410,345768760463617649278324521429855204778139),(1411,9335097462319832473764),(1412,1531332180906229780),(1413,1544767661094092820),(1414,26297162157928486757777430),(1415,1148552611127369911),(1416,56829324605287432133439569433671221335),(1417,11437373174605322436639),(1418,1148557009711120574),(1419,75264709114047156589224070),(1420,1396146124611698710),(1421,1098997070630109205),(1422,8560320698775009263749),(1423,1540278906014556182),(1424,89464237222577360865640456),(1425,1031443076219117701),(1426,1098995421160185877),(1427,75566940623001156706558099),(1428,9297978755151536250903),(1429,963883583378350217),(1430,8080520668986331078804),(1431,13208332683068834390054),(1432,7084252354570109820981),(1433,1013428677173125280),(1434,8523404687681584226503),(1435,7748766872050519959116362566647870),(1436,124825649627337670324174870),(1437,12544348967910376710164),(1438,12544348966810663755796),(1439,23576857594774246954082331),(1440,1121523316177813670),(1441,74357239914028594649227462),(1442,9076811514592278274246),(1443,972895730301067411),(1444,9408965501208202059959),(1445,74357239909522245437104278),(1446,3468402264857574031380),(1447,1148555359033942175),(1448,841868142126996347231526092820),(1449,38387490413869084560539692),(1450,124825428261900238379884582),(1451,12654934849062871531528),(1452,1013431976446255264),(1453,1013428677844263072),(1454,123709555318944),(1455,1013430327178879136),(1456,9076843046387409543207),(1457,886468435123296013547863326727),(1458,1035937873579024425),(1459,139105000005820),(1460,73753182904656193364926645),(1461,1148553160883462334),(1463,140204511650014),(1464,8302021240249378193558),(1465,99135754491495030840434705),(1466,2109625640725028683870277619466262),(1467,108202919607636519171989542),(1468,1139540463466348708),(1469,139100838797477),(1470,1148553160883183793),(1471,37886162168527296696848037896486379542),(1472,12544348966810663952413),(1473,9076870068535266418886),(1474,1148553159809417388),(1475,93701159967618915289718806),(1476,9261364533069014925476),(1477,9371972920119111884869),(1478,9408947485157673500831),(1479,8781713156155719098565),(1480,123709958062287),(1481,140202833805519),(1482,9298185943824139755625),(1483,487343506729484181095382454188539709521961),(1484,3136320334185749331972),(1485,15384967400829514850324),(1486,1148557009710989502),(1487,140204713124028),(1488,1837521980522930254),(1489,8412584580857035210768),(1490,1396149973036482579),(1491,1148557008100319422),(1492,1148540514956067020),(1494,139104597016763),(1495,887303695062114436),(1496,108202698242201285109932073),(1497,11437229051169969717255),(1499,614092011044941609281114112148),(1500,1148557009106772159),(1501,9408708775685859303581),(1502,4575283472122610548780),(1504,4990022472863264925714901640593543),(1505,2361444477154332344336),(1506,107598382910851807147368453),(1507,1396185707433091110),(1508,1639378441399271473),(1509,1148557008100057247),(1510,886458763716739087169086742566),(1511,1396146124343336982),(1512,11437229051170506792998),(1513,13208337187768711176199),(1515,76473560971027511392895124),(1516,544994935452770340),(1517,312047956284874770178542230684041802311858688381468676),(1518,27918278760),(1519,1396220891536703526),(1520,96114251792847536963043358),(1521,1148545463832150192),(1522,13134568226422474448964),(1523,9334867750697800335508),(1524,13134550210374026240036),(1525,402943173672822258811090086770538495377414),(1526,1139514071965794452),(1527,1139516820744863892),(1528,200664764760108),(1529,37480722140567033904218156),(1530,68915450006910275297214518),(1531,140203236507838),(1532,1148544913740849353),(1533,13135104156977221902372),(1534,881489781753752353368714264644),(1535,74357461157846294518423702),(1536,10920940888539839766533),(1537,9408979015306088816799),(1538,1144019866589339712),(1539,12953534641),(1540,402911604487602814719810315675136176472068),(1541,881489779466072385641662685252),(1542,138551350992993),(1543,1148557009711014095),(1544,24093073512),(1545,1139536613296603300),(1546,6896266878942124277306173086023684),(1547,77078097798422107887231133),(1548,1819489987478298665),(1549,9076843046387410460847),(1550,7969961829224622252167),(1551,1148557008100057269),(1553,8276064947743246346145998492467204),(1554,1148553159809441964),(1555,31133566412661804285370376),(1557,139104597270716),(1558,16980082861),(1559,13208332683068297371689),(1560,1148544912331448513),(1561,76473634987715428330553532),(1562,12987449133546267705376),(1563,8523368657784785150088),(1564,1035953266741813289),(1565,139103590383803),(1566,9408979010357816631455),(1567,1108012515215138985),(1568,1139548157161939118),(1569,1148554809681100897),(1570,2941239),(1571,9408947485157740609695),(1572,1121530462063993028),(1573,136903627808916),(1574,139101979713693),(1575,15385071003414905503812),(1576,981902929958609095),(1577,609136625549358428175966994566),(1578,8560262142083443769477),(1579,73752444949314404689027219),(1580,1396198901773951014),(1581,77078097870501143609860241),(1582,1148555360443162783),(1583,1148554810553598168),(1584,76473782561659220706082997),(1585,1067478469435760772),(1586,7424248318089640411994315257593902),(1587,1607835650211070020),(1588,4706088535477877643381044008779910),(1589,51509674085803495879067915336741339140),(1590,11437445226701466550279),(1591,13208337187768711651407),(1592,1765480330611507246),(1593,1148538315999994054),(1594,9408961004756541432034),(1595,1076486768202145926),(1596,122608969900183),(1597,981886983952621719),(1598,8302034751047723458720),(1599,1148557009173799084),(1600,9408979022450632532133),(1601,17114833125),(1602,16980590821),(1603,16980418779),(1604,14020088505352483135548),(1605,140203236270257),(1606,1044961021591658672),(1607,4990042280206309504225034221305990),(1608,28319894875145055500856980001729688559345740070916),(1609,126039851215756279643807785),(1610,30225949719762040749342724),(1611,9003056068993060610221),(1612,28413151353713248679747604),(1613,9003074085041173471396),(1614,1121526065091354820),(1615,9076770979996407218326),(1616,1148557009576534173),(1617,1121527164602982497),(1618,12654934865557425012774),(1619,125908511531209),(1620,1148557009912316094),(1621,257522661737839327822798422036),(1622,1031448024021876937),(1623,1035925232349929606),(1624,15200585535083281694728),(1625,1062977070509400240),(1626,267426484283635822124312592404),(1627,1540353673946374166),(1628,1013428677844263113),(1629,1013431976446206112),(1630,1148541614467653792),(1631,1387141674270367764),(1632,1098997070630109317),(1633,1121515068766961797),(1634,1535760461839351828),(1635,29319587441475446460792861),(1636,140202632265903),(1637,77077212210581484134981782),(1638,20871848040),(1639,4464580491881843695638),(1640,123709958054089),(1641,972894630990553221),(1642,123709957603473),(1643,1148548761964372158),(1644,140202833731774),(1645,11363577191111095369757),(1646,1067452079008948356),(1647,139104060186781),(1648,139105000153276),(1649,1139548161054351517),(1650,1148548761964232863),(1651,140201625632927),(1652,1139534415213011092),(1653,139105000128717),(1654,1148557009710604447),(1655,9408979025201894645919),(1656,8302034751047723122833),(1657,257522057164172478927826354196),(1658,9076770979996205965462),(1659,1121518367436087446),(1660,139105000169660),(1661,1148554810553467081),(1662,36875853429412795251048468),(1663,9335174021313602404500),(1664,9408960992110882447510),(1665,140202632405182),(1666,9408965512751127822495),(1667,15385134050509878386741),(1668,1121531563521925336),(1669,136905574113496),(1670,1121530463137865944),(1671,1013431975909269661),(1672,1121531563521908952),(1673,9076798002144061571207),(1674,1121518367436087431),(1675,11363757329598631878676),(1676,1139547610493419735),(1677,9335007374382420426884),(1678,1121530463204942039),(1679,1013431976445862045),(1680,626473226745202418463415222453),(1681,76473745668179870453792949),(1682,123709555343455),(1683,1139541011276013700),(1684,9335025395928628043977),(1685,1139528917520589001),(1686,1148541613997555871),(1687,8560262141533687939208),(1688,96114251738804341434695710),(1689,206716306792489),(1690,1130525566757953671),(1691,1783457341564592145),(1692,1148541614534877392),(1693,206716307021865),(1694,1098997070629601427),(1695,25692699239116721896177684),(1696,1148541614736162970),(1697,74357129233564152391417988),(1698,9335151509362980856004),(1699,1139529467276435661),(1700,11437553318590417354774),(1701,9076798003793396162695),(1702,140204712960188),(1703,9371761210254561148956),(1704,1148545462221480112),(1705,1062977069301235887),(1706,9150634525732254580777),(1707,4990042282019735149658621567631494),(1708,9076798003793396162710),(1709,70126147096801536703266948),(1710,1044961020786090148),(1711,7932955736241568268438),(1712,36573843348953219870400532),(1713,1139529467276443844),(1714,9371954918370355814558),(1715,12618144951404268666911),(1716,810740302977540228),(1717,555400308323673603121236482456278089998377),(1718,586853704731496090487578239174),(1719,15237433991081509568534),(1720,591805464962424588981524570308),(1721,9408911461862038323398),(1722,812120100536059364814025449509),(1723,2109625644956638050465994297081897),(1724,1837528577726980174),(1725,1148545463832068262),(1726,887308094182588581),(1727,139101979844796),(1728,1139514621720789020),(1729,1842018980395655174),(1730,810717210481557556),(1731,103374594981762692249214998),(1732,1139548161054335150),(1733,1139540463332106397),(1734,421966752096624259329823143097241952206852),(1735,13909236889828251287559),(1736,12027736547755672788998),(1737,1400671166997897238),(1738,28412966877252667945951263),(1739,136905774579814),(1740,31133566520765789206003734),(1741,107598235323386772274618404),(1742,13135149190774271000612),(1743,1148557009576632508),(1744,1148557008301646014),(1745,9335097462319832539309),(1746,140204712976574),(1747,1121530463137833175),(1748,1067469673342738564),(1749,206716307038249),(1750,1076477972109123718),(1751,1013427027637182621),(1752,1148554809748136137),(1753,9187586568371679535305),(1754,16979435581),(1755,20737630312),(1756,9408852905719624155286),(1757,15385156568508619440178),(1758,1013427028107010208),(1759,123709353959584),(1760,954875284611965093),(1761,1148557008704037036),(1762,69293392384426545891881739316531470377),(1763,1139538264174731440),(1764,1013431976445870225),(1765,139101979811997),(1766,9408915952815201378438),(1767,1148557009912430780),(1768,1148555360644874430),(1770,56494238584414953737772551930726752262),(1771,9150598492536249680032),(1772,886458763716739078921877053478),(1773,108202919607636519910301769),(1775,108202919607636520111628361),(1776,77078356151936474907336882),(1778,123709958037705),(1779,9371702663459204046949),(1780,118479379334138030998536222),(1781,38084705520614419095715870),(1782,12618036865013211799574),(1783,255046176679795867854066466838),(1784,9408839397120100843670),(1785,7424248318089640411994315257397286),(1786,1396163716931960851),(1787,1918587496001439842308),(1788,846850122625723134857041223688),(1789,10773348927599706152964),(1790,831924723608170158329017245737),(1791,604183655802242451499356684420),(1792,123709957972128),(1793,1139534415213011140),(1794,1825632291587963895034968969199622),(1795,9408965512753745240223),(1796,1032535084037082625523725967380),(1797,11437553330685045162015),(1798,30830486416546749686530052),(1799,38386900045993434027507756),(1800,124808865546388),(1801,129757941997617),(1802,119311306784854),(1803,136903760986196),(1804,110512261111824),(1805,27203967239144242988359686),(1806,7383678546517717019819654160678953),(1807,2656412220204165152772),(1808,6247229764068414440926157362839558),(1809,1148557009912447198),(1810,1139541563179376841),(1811,99135754523024077261185092),(1812,7121298999746992775313),(1813,113945317250806005604073494),(1814,11438129849720592064565),(1815,999917878961954963),(1816,1139536613766406320),(1817,8560320685028630585465),(1818,11363649242107862130708),(1819,11363734836890000859156),(1820,9408979023550479843517),(1821,1067448230181314708),(1822,71939646596761015184359593),(1823,12618144951404268740681),(1824,247617931981227831982626873365),(1825,864795044384989340),(1826,15053110685878018850877),(1827,1783478785128718412),(1828,222854899623056136557652131844),(1830,36573843357957120254713887),(1831,9076870067985376362662),(1832,30830929165428868883472390),(1833,2109625640725028670359478737354783),(1834,11437445230550093045801),(1835,1148555360645005502),(1836,89464348038150891925479432),(1837,89767428043307229095829545),(1838,38387195256937462955900969),(1839,13245226167367962869833),(1840,1148555359906750654),(1841,604186074354943536044875022504),(1842,1071986469257355409),(1843,230282539858673816226593030148),(1844,9187491977934352736390),(1845,1139529467410686085),(1846,59489240657964740403864085509127462950),(1847,13134550210374361653293),(1848,31131795439656287464644612),(1849,609136020754362200886062203080),(1850,881444743842984925567394422825),(1852,1072180899449401205105204060198),(1853,1035941177416278183),(1854,255046176864326375480163336233),(1855,272378244514577812723161440294),(1856,1387199398966370324),(1857,11363649245956354228265),(1858,12544240880419607224340),(1859,810742502202318997),(1861,1531292598890307652),(1863,59485062437019034444343754795411193860),(1865,107598235323386772274356229),(1866,108203325431501441642864647),(1867,1842011282874712068),(1869,103374594995273491332653087),(1870,14647106637931078631428),(1871,108211478896886720403791879),(1873,14647097629632178044934),(1874,14905424107008606674981),(1875,6612798422729536300421297610293289),(1876,2454429081982990357641964999057412),(1877,89464348029139843910115333),(1878,1148557008301383839),(1879,12618000836216192884758),(1880,15053110685878018875453),(1885,120897230973367289347948574),(1887,12544240884268099321933),(1888,51509674147710170283055637128829517828),(1889,6004321182859828938078344638955526),(1890,89464347894028006462652423),(1891,74961702850856957379092637),(1894,866595810896173613225878339614),(1895,869299194304921649),(1896,1139536611953852444),(1897,4605275406414564230194776794708845885015932978),(1898,15053106165233746616398),(1900,27038940065497935781015113150859528935513658540036),(1902,6004316231099598000573751083728900),(1903,30225949715258441121996806),(1904,8523409190730717511876),(1905,1148545463832322246),(1906,93091014645392451370721300),(1908,60487095108641116949374121985440030740),(1909,76471679389609647989301396),(1910,614086269606659754159519703244),(1911,5132063717202663373562473340215453),(1912,2194755117516947126656064303126552666013683781319748812806),(1915,139103590424733),(1916,221518342828355277054247029325322801823343426721071108),(1917,12885942393),(1918,1148557009710653599),(1919,1148557008300326942),(1920,9408979011998492844051),(1922,11363487112520941248532),(1923,139104127500494),(1924,139104127500367),(1925,8456732772),(1927,15237452002731642806322),(1928,28110661603829374198628358),(1929,139101174407294),(1930,106111328813108),(1931,10920940892388331790341),(1932,139096677056540),(1933,1148544912062988454),(1936,12953493558),(1937,16980082788),(1938,11402729789550080222226711582726339132826497685977203781028743831500267526),(1940,89464532510089730620424200),(1941,16980418686),(1942,140203236565190),(1943,16979574884),(1944,123709689569486),(1945,15101280465),(1946,9408695262138332397718),(1947,1783494178157273166),(1950,9408663734191759081622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754677,get4 s2754677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c20b7cc131321 0x8fe6098b6706aa 0x24a4135c92302de 0x65415688cd0df6) (w 0x387c0f681ef0bbe 0x1f6446b879f02e2 0x236451a8ac911c2 0x26401c84b70dde)) (q (w 0x2662182c76b017a 0xc2e49b894f1dd6 0x26b2191c70b047d 0xc2c0b783231826) (w 0xeb62c484488647 0x10cc33e849f0ea6 0x26ac4e986270ba2 0x65419189e11652))) (q (q (w 0x395402881e906c2 0xb0c0708e59038a 0x23843ec880f060a 0xf1c05883f11592) (w 0x1dac21d8e0d0896 0x3254226859d02ce 0x1ce42768039017a 0x135404c807711ae)) (q (w 0x236451a84d3199e 0x1bbc46f8891096e 0xc16092806b02aa 0xa3c79e892d16cd) (w 0x9c410782130562 0x6540f581bb0476 0x24ac491870b04d6 0x1e7c0b88e1f1252)))) (q (q (q (w 0x23843c387d901aa 0x1bbc46c8a351592 0x1dac3ba87f7096e 0x1a843518d0484d7) (w 0xf1431383510ba6 0x2ca44d5893b13a6 0x6541918c0d13c2 0x178c17e81eb0b5e)) (q (w 0xd8433283830112 0x71472a8dd902f2 0x99413582c301c2 0x16743b58167060a) (w 0x1ee421d844d1c1a 0x1dd464a88c91036 0x26405e8d83078e 0x55426a84d30162))) (q (q (w 0x2a2447087d9101e 0x28d456488df1122 0x1ce4276803911b2 0x333c25b86ef11ae) (w 0x1d94092806b00ee 0x1dac035407780d6 0x22403b83ae8113 0x226092806b0a9a)) (q (w 0x32540b6844d0b39 0x6404c814b0f3e 0x5ac4d0414b8072 0x24a40aacd8514be) (w 0x3b7416388cd0df6 0x4944f1841d1022 0x1dec3e1877d0ed6 0x3aa40a580390132))))) (q (q (q (q (w 0x235c39c84ed0032 0x12dc46c8a3509a6 0x23843ec88df1122 0x11c0448ccf0dde) (w 0x387a0b5c06b00ee 0x113476c859d02ea 0x5aa135cc950876 0x3aa40a5826b0eca)) (q (w 0x134c27680190072 0x1f6451a87391122 0x236446b88df0132 0x12dc3778ccf11c2) (w 0x22403b804700d6 0x1df445e8ee880ef 0x1534044c3d3052a 0x135426b82b50a96))) (q (q (w 0x371444d414b833a 0x360c45e854b09a2 0x13b466780390296 0x1e1c51a88d70e72) (w 0x23644f584b711c2 0x35ac761416b8dde 0x3cf448b426b83de 0x6ec158828f1256)) (q (w 0x3874561820f043e 0x16746c8808b17b2 0x1e7c1358e1f02e2 0x6743c387d901aa) (w 0x1dcc3e488bd1082 0x24038408b8072 0x9ae1cb8da4843f 0x34da17ec9a7128e)))) (q (q (q (w 0x2492180cad50602 0x112217ec2fd1e36 0x24f44ab8dcb165a 0x3c6c4ec42fd85fa) (w 0x6ec17e89e112a2 0x59c0bc82f50602 0x364418f84690b3a 0x3841ea82b11c1a)) (q (w 0x1bb404582c30522 0x203c15485b9024a 0x2b2446f88911512 0x360c42080b107e2) (w 0x2d43b587750f72 0x333c01c814b017a 0x1e1c46b873909da 0x6744f588e10fb2))) (q (q (w 0x5ac26983d115e2 0x1bbc46c8a3500d6 0x1ac3b28077096e 0xc343b5833e8117) (w 0x73c07082c9013a 0x22f43d187c71032 0xe45e48bf3116e 0x1a4c2d882150476)) (q (w 0x3a4c5e281eb0d36 0x3aa400880171d56 0x1ac2a1854b0a9e 0x333c045804700ee) (w 0x23644f588e10fb2 0x1bbc46b873909da 0x39bc095409d896e 0x2334383816900d2)))))) (q (q (q (q (q (w 0x16c46b5825901f2 0x11ac6c884410932 0x2a243cf816d0b3a 0x1df442f88410ef6) (w 0x2f9c4cf40f98072 0x9ac4a0414b92da 0x3c540a5416992ea 0xa5c3ef82390297)) (q (w 0x3c6c4cd416b851e 0x6ec78a89a10f0a 0x21e413381ed02f3 0x6642de816b119a) (w 0x235c2dc84b7032a 0x1bbc47087d9101e 0x5ac0bc81ea82d7 0x10fc2ce81751c3e))) (q (q (w 0x2c42dc84011b22 0x1dd43be884107e2 0x3aa407c876b0072 0x2bc426983d307a2) (w 0x1ce4276809d146a 0x23644f588df1122 0x23843ec87b30f5a 0x1bbc46b80470132)) (q (w 0x49403580770116 0x52a0b5cccf096e 0x8e41658195051e 0x7140b9824b15aa) (w 0x5ac4f28d6b01a6 0x203c058812501f2 0x23843d687b30fb2 0x237c4488a8913d6)))) (q (q (q (w 0xf44035876b15e2 0x134c1e9877d1d52 0x1dc46c8a35013a 0x235c39c84ed0072) (w 0x333c04c84b70dde 0x1ac3b2808b008e 0x1ae1fc82c4808f 0x295c18f8e8116f1)) (q (w 0x320c49140778c86 0xf241fc8e048117 0x13c406f8d82813b 0x12dc1e4809d0882) (w 0x15bc2b580f9816a 0x52e3b589cc824b 0x22ec2b0888300f9 0x2fa43208bbd065a))) (q (q (w 0x225c2988f050572 0x5ae0ce84b709aa 0x13c40b9c0331d89 0x15ac2208d8301be) (w 0x24420bcc4b70ade 0xf440bc89171796 0x2364649819d0ab6 0x235c39c88e10fb2)) (q (w 0xbc0f541cf8dde 0x73e0e7892884b3 0x236451a89eb02d6 0x11c37788e10f0e) (w 0x13c401b825882d7 0x5ac495417382e6 0x60c6eb416b9e16 0x5ae3b0816a84b3))))) (q (q (q (q (w 0x99e2208be91d7d 0xf1c49480771245 0x3bdc49a407789ae 0x248a135c9c5132e) (w 0x9ac48c890f1dde 0x24a405d84e9099e 0x12dc785856300ee 0x2fa404440778ab6)) (q (w 0x67426a84d7056a 0x2240e7892a8113 0x1dc39c819d02e6 0x11c46b87d902d6) (w 0x236451a89eb0dda 0x12dc37788e10f0e 0x15a42b68266839f 0x5cc0448d83039e))) (q (q (w 0x1bb40b58077033a 0x1e1c3ec8047096e 0x23644f58a3511c2 0x1de37788d70e72) (w 0x2e72044c0231ad1 0xae20b5c6e30722 0x1df20e7c1970666 0xad41e98d79052a)) (q (w 0x67426a84d7112e 0x15bc3cf84f084cf 0xf4c14a847104d7 0x12dc26b82b504ce) (w 0xa4c6044267833a 0x13c406d876e858b 0x114c2ac883110fa 0xc0606d80a085fb)))) (q (q (q (w 0x233423b85e71099 0x21544368441037a 0x30543be87091b1a 0x46418080070ef6) (w 0x2a2440788df064a 0x14c46c788d70762 0x135c22982910566 0x236451a84b709aa)) (q (w 0x23843c38a55032e 0x36c27843058dde 0x391c55a877500d6 0xc1417e85610ac6) (w 0x135426b853108a6 0xec439c88d9146a 0x363c46b88e10f0e 0x1ae25b86ef0522))) (q (q (w 0x20541b1871d0845 0x15cc43c847108da 0x23343b08533111a 0x19840cb8c6b1022) (w 0x28d43ec880f11a6 0x235c46f884911b2 0x1dd43bd8d830176 0xa446c7806b016a)) (q (w 0x23843c383b1096e 0x71470642fd8dde 0x13c4191c2cf060b 0x12dc070856f024a) (w 0x199219fc0b50522 0x71472a85e70496 0x2334720884d0767 0x10fc21e85331846))))))) (q (q (q (q (q (q (w 0x232425b82911512 0x233418388788837 0x2a2455c85e71022 0x391446644338522) (w 0x7140f188110562 0x11dc40a84230866 0xa442b9847108da 0x2ec20d8433911a)) (q (w 0xcfc05a877b1b06 0xc32235c739096e 0xabc2eb83750e0a 0x179a186c291032e) (w 0x11ce0e28e550e8e 0xcf40ff807f0439 0x11cc40888cd0606 0x113418682b10933))) (q (q (w 0x15b407d84410792 0x5ec2358f250ad2 0xa445448739067e 0x1ed46c180bb096e) (w 0x1c3d3876f1026 0x11ae05a87730f26 0x13c4167852d0609 0x1ce425b843301c2)) (q (w 0x1dd46c180bb0522 0x1d1425f4305816a 0x10ce16782cd038a 0x10cc275841f0931) (w 0x5ec07d830d0562 0x1f422783050ae2 0x11ac269852b0ab2 0x1e5c3ec880f05fa)))) (q (q (q (w 0x212454488d9146a 0x221405d88d711be 0x1dbc40987b51b06 0x1dcc3c980070f4e) (w 0xec4023806b016a 0xa446c788e10f0e 0x3ee03b84b70dde 0x266217ec4eb0645)) (q (w 0xe5c185416f82de 0x8fc4a789d51746 0x199c730423f82de 0x2ca44ec8397060b) (w 0x23c11f89e1133e 0x2ae40ca81e303c2 0xc0c183807f0562 0x233437d88790406))) (q (q (w 0xecc14882c31022 0x115c3b582fd09e2 0x134c1e383c9089a 0x158c2ae8e471742) (w 0x1e4c07d85650ac2 0x360c3b987751192 0x1ac05880bb016a 0x28d43cb880f008e)) (q (w 0xec4544873911b2 0x363c46b88e10f0e 0x1dc25b86ef0522 0x3be40f283a880d7) (w 0x1e3c24b821d00da 0x1d4207dc76f0fe6 0x3ea0f0c70b19c2 0x1e4c0ce81bd00fe))))) (q (q (q (q (w 0x5ec1e583d10ee6 0x2b0a07dc76f0f6a 0x3ea101c19d1922 0x3ee1e5820310be) (w 0x11e410e806d0485 0x80c0de80fb08da 0xf2c1e8833f02f6 0x360c05d819d0e72)) (q (w 0x1dbc3f987b50f1e 0x14ac2ac40fb816a 0x3ec269420397d2 0x2ec0ce84b70406) (w 0x3afa07dcd83110a 0x3ec2b08e471742 0x360c3bd87750cc2 0x67452a82b1016a))) (q (q (w 0xa441d88d8f00d6 0x235c02384b700ee 0x1e5c3c387d9101e 0x23644f58a3511c2) (w 0x9ac220406b8dde 0xa5464a877d1c0a 0x2d4c2f34077896e 0x221c06c81c10ae6)) (q (w 0x1fac52d877d0ff2 0x108a07dc441109e 0x20441eb85e703c6 0x212446b8a89106a) (w 0x78c127420391be 0x7042f3421d83ce 0x108c1eb882d0b66 0x207c3f28381043a)))) (q (q (q (w 0x11dc2b6856f0406 0x13c407d846d08f2 0xc9c3918af9119a 0x1dc15a82b3032e) (w 0x2e0446f88491512 0x13542a987670a9a 0x1ce451a84d70a62 0x23843c388d911ae)) (q (w 0x126a03bc4b70dde 0x6fc21181ed04d2 0x296c1fc805310b2 0x1e320dfcab50fd6) (w 0x7b41eb882f1a6e 0x13c401780370846 0x11c4236856d0ade 0x5cc0cb8293037e))) (q (q (w 0xf5c419884c843b 0xbc01b84230bce 0x2334278846d08ee 0xc9c3918af9037e) (w 0x5cc0cb821d0566 0x237c4248a8900ee 0x13542a9854d1702 0x1ce451a84d70a62)) (q (w 0x1f643c388d911ae 0x1de25b86ef11c2 0xcd411d809f1de1 0x7ac0f7869b0526) (w 0x66c00a82b50572 0x14c42a980770002 0x1e1c3ec84d509ae 0x28d446b8a8911c2)))))) (q (q (q (q (q (w 0x1de25b86ef11b2 0x32543cf8beb09e1 0x1344396845502f2 0x1dcc3e482ab0d2e) (w 0x2f425b82ad02e6 0x1e7c757409f816a 0x5cc3ba81791e6e 0x154c05a80bd096e)) (q (w 0xab404f84d3037f 0x1ce447688e10fb2 0x1bbc46c8a3511ae 0x233204fc077096e) (w 0x13c404e8e410a66 0x2f439c81250f3e 0x393a10ec4b7016a 0x8ee36f85b50cce))) (q (q (w 0xe443a8423f924a 0x246448b82438dc6 0x9ae39686fb1256 0x242155c55b055e) (w 0x1742788245028a 0xdfc761840103d2 0xc9c19a87e31812 0x1dec2b982ab0562)) (q (w 0x1dcc3e4876f0f16 0x113422a84570eca 0x8741eb843b087a 0x210444687590ece) (w 0x1e1c3ec8d83106a 0x1ce447688e10f2e 0x27c05a80bd11b2 0x134425b86ef11ae)))) (q (q (q (w 0xe14497405d80ee 0x175435086a30ea2 0x1cb42d786391256 0x12dc2b58533119a) (w 0x4946f440918ab6 0x49605e8ab50fd6 0x90c3a886df1311 0x233437d8919070a)) (q (w 0xf5c495882d0b66 0xbc01b84230bce 0x11b423b856f09e2 0x2a242ad812508e2) (w 0x49625b8739017a 0x244092845504d5 0x2124476855b1246 0x236451a8b8111be))) (q (q (w 0x1d9c3ac8195078e 0x1f6439c8173055e 0x27c268805d11c2 0x1dc25b86ef11ae) (w 0x1ac3b2804700d6 0x15bc07284f080bb 0x1c22087a108e2 0x2d405e84b71b06)) (q (w 0xfe402984208123 0x8f40bf815081cb 0x1c0452d80ff04d2 0xd40f687f9119a) (w 0x13c4019803b07fe 0x1eec3d4873901be 0x1fac4438ecd0882 0x23843d987d91e6e))))) (q (q (q (q (w 0x153425b86ef11ae 0x249201dc5530a56 0x24641c287530cce 0x13c401b892b0bce) (w 0x11c423b856d0ade 0x65c04887670076 0x134c2958553037e 0x1dc05a809f00ba)) (q (w 0x23843ec80470ab6 0x2e0446b8a890e72 0x1bbc46c8a3500d6 0x18f4162403b896e) (w 0x38342d88bd9119a 0x2bc421f853309e2 0x5e40df80910f3e 0x5cc13380bd016a))) (q (q (w 0x12dc01d819d0bee 0x23843c387d9008e 0x1ce446c89eb146a 0xee03586ef11ae) (w 0x11b423b877d0405 0x233427880fb01b6 0x65c193872315f2 0x14c4159854d0aa6)) (q (w 0x1ce426a84d714aa 0x236451a8b811512 0x235c47087870762 0x12dc37782911b1e) (w 0x1de0e285e680bb 0x6f455c823d0e51 0xa440cb806d1b1a 0xac2036c76f0f1e)))) (q (q (q (w 0x2334380806d0e46 0x1d9c0bd80771022 0x11e423b856f083e 0x154c79b847108da) (w 0x1f64407854d09a2 0x237c4248a890f2e 0x235c46c8a351702 0x1dbc3da87751b06)) (q (w 0xa446c7805d016a 0x23843c383b1096e 0x203c20d406d8dde 0xec405a877b146a) (w 0x360c3ac88e10f0e 0x235c1488d8f00ba 0x24637788d9096e 0x27e44687650ae5))) (q (q (w 0x1d5448683430309 0x24ac3a886df1272 0x3634127823906c2 0xac40cb81e703c6) (w 0xb0c3c3880f0ab6 0x3ee23b84790522 0x6f455c823d03d1 0x3ec15783350fc6)) (q (w 0xbd446686fb0e02 0x108c03b80591022 0x11b423b83d709e2 0x24404f843b08e2) (w 0x1d6403684d3067e 0x2d46c1877b106a 0xaa402386ed00ba 0x2a2439c87d9101e)))))))) (q (q (q (q (q (q (q (w 0x1ac5c088df1092 0xec416188d9146a 0x363c46b88e10f0e 0xec25b86ef0522) (w 0x2b0c11e8ab880bb 0xcd43bd87e3037a 0x295415880b5064e 0xec46c7805d033a)) (q (w 0x1e1c035803b0522 0x1bbc470880f0fb2 0x375c490403b896e 0x3d406c80a080bb) (w 0xf5c41987c280d7 0xbc01b84231dba 0x4238846d09e2 0x3b7401b84f080db))) (q (q (w 0x2ad43e183f900a6 0x246000806d0fde 0x2aaa04fc08b1a9d 0x2862b5856f0122) (w 0x24a44958c8317e9 0x1acc2e640fb9b0a 0x4960598f1081ff 0x3ea0bcc26f1209)) (q (w 0x3c8448c40fb8ec2 0xec07d812282f7 0x25ac5e5894081f7 0x158c2b2855b12f6) (w 0x5fc3b5817a82ff 0xec02380fb1252 0xa647028e5081f7 0x2c4c46984f1038a)))) (q (q (q (w 0x5ee25b80e10ade 0x2124050829900d5 0x27ec32c807680d7 0xe5c36f875312ea) (w 0x23320bfc70b1c0e 0x2ac420041bf8e8a 0x1ac41c8003079a 0x13c404887ed0fd6)) (q (w 0x23843ec80e10ade 0x237c42488d70e72 0x135426b84530a62 0x1bbc46c8a35096e) (w 0x1b7c33a8aa48007 0x272a0f3caaf00d7 0x1cd43988233190a 0x2712101c6cd0e16))) (q (q (w 0x80e3858203190a 0x190c10ec6110b99 0x9164ea89db0b6a 0x11dc03b86cd0406) (w 0x99e6f5824f88e2 0x99a134c0db1749 0xf1c46b8a890ec2 0x28740f3899a84d7)) (q (w 0x9a20f3c6cd144a 0x26620dfc299037e 0x1b3452f87310c86 0x100416384f08533) (w 0x6c1e6801503d6 0x21340df88cd0efa 0xaae2b68739096e 0x1df400d801503d5))))) (q (q (q (q (w 0x1bec14c42af9bea 0x20e415781c50556 0x2443f787eb0882 0x99c2b68739096e) (w 0x1f64407891504d6 0x212446b8a8911c2 0x114c1e3853111be 0x28d425b84d509ae)) (q (w 0x24a400186ef11b2 0x25ec11d89748007 0x274706426792e6 0x44212426b8032) (w 0x134c092809e8533 0x70c0e2826704d6 0xda458982690376 0x236451a88e1101e))) (q (q (w 0x235c39c80e109e2 0x15ac1d784b70dde 0x24a400185710ade 0x99e0198edc813f) (w 0x99c27842ab8386 0x1efc3b980e30386 0xb0c1d582f484cf 0x80a162c0fb0dda)) (q (w 0x71420042f59bda 0x20b415582af1056 0x10f461183d70f8a 0x235c39c82f4860f) (w 0x37b412284b70dde 0x203c25b84eb060e 0x236451a88e10fb2 0x1b3437788d70e72)))) (q (q (q (w 0x1d4a122c019078e 0x179432c869b17be 0x80c17ac1c500ee 0x238440780470ab6) (w 0x24ac37788d71512 0x91601d8047048a 0x37ac185c3c90801 0x36c6fa84f1038a)) (q (w 0x2224133883d000a 0x12dc1228573110e 0x1f64407803b008e 0x1bbc46b873911c2) (w 0x2a241e3824f0032 0x27c00186ef11ae 0xb14023803b01f6 0x1a6c1b38df2848b))) (q (q (w 0x93e0e282cf05a2 0x80c6f585551a9d 0x15cc444887b049e 0x2384407847109d6) (w 0x14ac37788d71512 0x99c05c8f18849f 0x23843ec8573110e 0x93c27880990a56)) (q (w 0x27c46c8a3509a6 0x12dc37788d70e72 0x80c495430d8006 0x93c186847700ee) (w 0x28d425b824509a6 0x1bbc46b8a8911b2 0x11c01d80fb013e 0x80e3b08929058a)))))) (q (q (q (q (q (w 0x24ac490823f1395 0x6ec0de87df041e 0x1ef44668edd052e 0x1df43ba876f1022) (w 0x14cc18383f9083a 0x12dc13388870ae6 0x36044ba42458e72 0xd845ce81e10dbe)) (q (w 0x156c12280b304d2 0x3aea0f0c92b0032 0x37b46fa8007060e 0x13ac0f081c507fe) (w 0x78600c8739096e 0xbd40f3816912d9 0x24ac544855b03c2 0x25040bf896c82d3))) (q (q (w 0x325420c892103ce 0x1b427882f50132 0x24ac0b4843b08e2 0x2a2439c855b096e) (w 0x16d410e41698032 0x25d450986c902ff 0x8445e141e192e6 0xa5c3e08bcf1a6e)) (q (w 0x363c0b982ab1d4e 0x99c41c826b013a 0x23843ec880f096e 0x79e00c88d70e72) (w 0x213441f830b0fdd 0x12dc0f38005037e 0x15a4470880f11ae 0x27c0b484eb0ada)))) (q (q (q (w 0x28d446f88490006 0x238440787d911b2 0x5520b4c6ef11ae 0x1c5c101892b0e16) (w 0xa620aac1df0076 0x3604791421d889e 0x38c48a8f11048b 0x235c39c84f10132)) (q (w 0x15b401d80030406 0x28d4269804702aa 0x1c5c07d86ef11b2 0x2332127c4b703be) (w 0x8746fb4299852e 0x87607281250fda 0x1f7a122c0b90489 0xa5c3e08bcf0422))) (q (q (w 0x363c0b982ab1d4e 0x9141338e0d1072 0x23843ec880f043a 0x237c42488d70e72) (w 0x134c0aa856d0ad2 0x12dc37788d9146a 0xc101824f09d6 0x11c01d871701f6)) (q (w 0x78c3ee421183be 0xcec200842503ca 0x113c40c87e5107e 0xdd4426845b08b2) (w 0x6fc3f68433037a 0x2cc04d8df504d2 0x237446b8211000a 0x237c42488e1101e))))) (q (q (q (q (w 0x15a401d80030406 0x28d426981550ada 0x1c5c07d86ef11b2 0x11c12784eb096e) (w 0x77c01d891503be 0x7945e38d36837f 0x4020f2c7751c3e 0x14d41bf8d370426)) (q (w 0x3b7416388cd0e0a 0x1e9c3ba8dfb03ca 0x4063b787bd000e 0x1f8c77c811b0445) (w 0xb2c0de81e300fe 0x203c46687050e8a 0x8463bd87970fb2 0x7a40ca8bd702dd))) (q (q (w 0x84e366828f058e 0x1fc095808f02f9 0x7b42eb81bd042e 0x844382853503de) (w 0x115c0808213119a 0x110422683c908aa 0x1e5c3d687d9101e 0x1df426883c70162)) (q (w 0x6404c80070f4e 0x1e4c3db881103c2 0x38c4e182670efa 0x640b484f10132) (w 0x1f6425b81bf078e 0x1bbc46b873911c2 0xec07d809f0006 0x15b42b487170406)))) (q (q (q (w 0x1fe0ef804702aa 0xbf4165874700ed 0x5bc1a782c1051e 0xf240f281e9032a) (w 0x2c410186cd0882 0xf1c0aa856d0ad2 0x1dbc3de8edd055e 0x235c39c8a8916c6)) (q (w 0x1fc0e2880f1bea 0x11c01d80030032 0x3ec37788e10fb2 0xec48a81df0e2e) (w 0x3004733408f83be 0x37d45b1808f09a6 0x5542b6807f038a 0xec02384b70006))) (q (q (w 0x28d447087d9101e 0x235c544873911b2 0x77c38b80fb0dde 0x1fe14b82408007) (w 0x21e469b82131199 0x1c5c76e8e1f00fe 0x1dbc3de87750efa 0x387c13881ee811f)) (q (w 0xc0c0d3812b02ea 0x233443c85350402 0x1c5c04781bd058e 0x1ef400387a70efa) (w 0x13c41e484570ede 0x1df413588110882 0x15943d6880f1bee 0xc2ae85630ac2))))))) (q (q (q (q (q (q (w 0x13441e380b1008e 0x1ce400c82670fea 0x1bbc47087d911ae 0x77c01d871701f6) (w 0x79c278408f896e 0xec25b808f01c6 0x3ec37788d70e72 0xc2ae85610e2e)) (q (w 0x25d2047c1df008e 0x25044b6897b1806 0x4ae5f088cc8203 0x20e4420884b103e) (w 0x220410c8ed282ab 0x6f40aa84010792 0x26c6fa826909e2 0x404047800501b6))) (q (q (w 0x203c2ad803b096e 0x1bbc46b873911c2 0x15842b2871701f6 0x11c001855d0ac6) (w 0x92c165408f83be 0x1dc2f286650d36 0x29a43944155838a 0x554275811d05a2)) (q (w 0xf2422b8e1f02ea 0x1e5c3d68441089a 0x15742b185610aca 0x23246fb80470006) (w 0x12dc1338793055e 0x2d8c3b787bd1dba 0x37d446b87391512 0x640e2803b101e)))) (q (q (q (w 0x3ec37788e10fb2 0x23e04781df0e2e 0x1c5c14d8ed10699 0x37d460080be82d3) (w 0x7140b4810082df 0x1fa43cd816f02d3 0x23c269854f0a96 0x203c2ad803b096e)) (q (w 0x236451a88e10fb2 0x159438b80fb0dde 0xc2ae85630ac2 0xaba047c1df008e) (w 0x152c0488ba102d2 0x23c26a84d70a9e 0x203c2ad803b096e 0x236451a88e10fb2))) (q (q (w 0x237c42488d70e72 0x159438b80fb0dde 0xc2ae85630ac2 0x3c3a047c1df008e) (w 0x1dac04740fb852e 0x4ac13440038006 0xabc3be81bd0136 0x24a2047c81f0032)) (q (w 0x5a6001812b8eca 0x3b7204cc0990f3d 0x3a9c2788037005e 0x542017c1731bf6) (w 0x48a01bc1150236 0xc1a08ac1df0076 0x38c04884f107f2 0x77c01d8047096e))))) (q (q (q (q (w 0x28d447087d9101e 0x212446b873911b2 0x316a048c6ef11be 0x1b7c33386110962) (w 0x26844a2899b120e 0x6246e441239332 0x48c48889050a4a 0x133c27481239242)) (q (w 0xb1c76e80590dda 0x23843ec855b0076 0x77c02384190dde 0x1cb410d8f2882a3) (w 0x3b740de87e30672 0xa5c0a884f11dbe 0x11043de8533119a 0x1dec64a87591022))) (q (q (w 0x11c048877d0ede 0x235c39c88d911da 0xec37788e10fb2 0x48a0a8c4b703be) (w 0x325420c8df900b2 0x2cc0a8856d00da 0x1bb425b84e9099e 0x77c023855b0076)) (q (w 0x1ce447087d902d2 0x1bbc46f884911ae 0x1b600c84d1022a 0x80417f863f0e59) (w 0x1fe440f88b90706 0x37ac29988cd1022 0x37d413481bd0eb2 0x11c40488df70136)))) (q (q (q (w 0x12dc03689c309e2 0x5a40ef803b008e 0x236447688e1101e 0x45437788d70e72) (w 0xc494801909a2 0x20f4017808e80db 0x222444687bf1096 0x6439c8573110e)) (q (w 0x10ec21e83c9095e 0xec02384b700da 0x235c0b4800303be 0x1bbc47087d9101e) (w 0x1b7c492402f822a 0x2334036c92b170e 0x284426808f8136 0x1f64407855b15d2))) (q (q (w 0x6446f884911c2 0x77c023803b0ae2 0x235c39c802f01c2 0x24625b81150dde) (w 0x20e4036884b1199 0x79c002809b0802 0x15c4470880f0ab6 0x2441e4856b0ade)) (q (w 0xbc07084f1008e 0x45437788d70e72 0xbe0ef803b096e 0x37ac2aa855314f9) (w 0xec02384af0a56 0x134c0b4800303be 0x1bbc46c8a35005e 0x8fc491406d896e)))))) (q (q (q (q (q (w 0x270c60081bb1256 0x23843ec803b0aae 0x15b446c8a3509a6 0x1b423884f1005e) (w 0x235c39c81df008e 0x24a425b81150dde 0x1c0414c406d8006 0x3c5c6fe84248123)) (q (w 0x23c05f409b8022 0x394404887e30136 0x215c0b781c3037a 0x2ba43f4879d0ff2) (w 0x13c42ab85531e6e 0x3842b8856f013e 0x5a42ad803b00da 0x1ce447087d9101e))) (q (q (w 0x14ac46f884911ae 0x236451a802f09a6 0x11c25b81150dde 0x624488402f83be) (w 0x11dc0aa406d9242 0xc1c2b9408f80ee 0x5a4047847107ee 0x1d6413388c1110e)) (q (w 0x37dc2ab84d3008e 0x77c01d87d91802 0x235c39c8a8916c6 0x203c01781c51bea) (w 0x236451a811511c2 0x1ca2047c4b70dde 0x115c0a3814f023a 0xb446f684f1089a)))) (q (q (q (w 0x11c25b80e10142 0x237c42487970f5a 0xec3ec8c011bee 0x1ce45448b6303be) (w 0x203c0e28df511ae 0x134c04786ef11c2 0x2d8c6008df70aae 0x12dc08a81c51bea)) (q (w 0x203c01781df0076 0x236451a88e10fb2 0x1bbc46b8a890e72 0x172017c0031252) (w 0x2484487808f831e 0x1bb427484cf0137 0x24640ef80470ab6 0x28d459d809f8eca))) (q (q (w 0x24a401786ef11b2 0x2863b3802f8006 0x77c0508c0d0405 0xe001802f0756) (w 0xdc278823d1d4d 0x1dd403c8e9501be 0x213c6f58a5b1076 0xde29285a2805f)) (q (w 0x249203cc7670229 0x2864958911145a 0xdfc3ef81bd15a9 0x16ec31e8091017f) (w 0x34ec47087d911ae 0x1f6405f411d8eea 0x2fe3ba8d3b11c2 0x2fc34983390e59))))) (q (q (q (q (w 0x5cc08e83290b8a 0x23b44f588e10fb2 0x34ec46b873911b2 0xb441248728817f) (w 0xcc208ec1bd179e 0x246449589251916 0x13ac0aa81239242 0x46c0908497023a)) (q (w 0x15ac299872d063e 0x1e5c3ec880f109e 0x17043ac8a8911c2 0x391c461885b11da) (w 0x1dd43ef80470bee 0x66446b85bd0122 0x2cf405980b9017e 0x236451a8af109a6))) (q (q (w 0x77c04f85571a76 0x46e03c8003096e 0x245448c83410245 0x15bc61782390eb2) (w 0x1dd472387df0236 0x2a242fb80470076 0x235c2de80910332 0x2cf405980b9017e)) (q (w 0x28d426981df15e2 0x236404f8557096e 0x46e00180791a76 0x2f3c017856b1039) (w 0xcc39681ed0eca 0x13c4168869708e2 0x46c0718d8f0386 0x16f42e080910eb2)))) (q (q (q (w 0x2cc05c80bf0332 0x155c59e8af109a6 0x77c02384b7013e 0x23843d987d9101e) (w 0x23642fb88ed146a 0x34ec46b8a890e72 0xbe3b3800300f2 0x29f2019c10112f1)) (q (w 0x7142388e510ad2 0x36c6fa80b309e2 0x39b2002c4b7000a 0x34c0e2807f1a62) (w 0xeba03cca890b62 0x1fe0ef803b005e 0xb440cc83791c1d 0x363c0e18173052e))) (q (q (w 0x15b4427877501c6 0xf44002807f0ad2 0x135457884d307a6 0x203c3ec8a350e72) (w 0x34ec47088d911ae 0xec02384b7022a 0x16017800303be 0x1e40198f150535)) (q (w 0x158c2a78ba1103e 0xec25b85650ac2 0x11c002802f0ab6 0x238440788d703be) (w 0x1600181151a76 0x3b02019c12509ad 0x30bc74a83091d26 0x238440784b70b62))))))))) (q (q (q (q (q (q (q (q (w 0x2a2446c89eb146a 0x1e60018d3b11ae 0x248204fc02f1251 0x117c77640bf800a) (w 0x16a42d387370e1a 0x27c1a780bf14be 0x156c37684e9099e 0x11c03f857100da)) (q (w 0xec48a81df000a 0x245a002c91903be 0x1203fc92b183e 0x3bfc49540bf8ed6) (w 0x11c2ad807e8203 0xec48a809f03be 0x1fe002876103be 0xd9c1b182051111))) (q (q (w 0x270c46982cd0ae6 0x67c0cc84d70d36 0x1fb45f483d10612 0xbc001803b096e) (w 0x27ac51a88e1101e 0x2fc00286ef11b2 0x77c023852b00fe 0x1e42918924805f)) (q (w 0x27c03f80470ab6 0x249205fc1df1256 0x1d4c36f865901a6 0x32045db4115973a) (w 0xe941ce8aaf041a 0x2fc2b58911022a 0x1bb448a892b0d9a 0xc023855b0076)))) (q (q (q (w 0x1fc46b8a890756 0x12dc26a80b1013e 0x1437788d9146a 0x1dec75240bf83be) (w 0x3c440bd84d68237 0xbc13481c30aaa 0x12dc2b783691626 0x236451a88e1101e)) (q (w 0x1437788d70e72 0x11c05f852b00fe 0xe945c6402f83be 0x244451586df022a) (w 0xbc48a892b124a 0x27c05f852b00f2 0x1bbc46b8a8900fe 0xec023855b0006))) (q (q (w 0xe002876103be 0xc51d40059226 0xee1758004805f 0x363a023c3f109e1) (w 0x11b420f40798522 0x1e46c1407f88e2 0x2fe50f8dec813f 0x1d4c5dd866f0685)) (q (w 0x2ec4878397050e 0x159400289151222 0x2ec04d41158ab6 0x1bb427484cf122a) (w 0xec49581150ab6 0x357201dc4b7150e 0x246204dc6290352 0x29fc5c2403b8076))))) (q (q (q (q (w 0x31745c641158dc6 0x4861d28cc8823b 0x16c42e24123955e 0x1ac414f8ade828f) (w 0x1a8433e8aa4829f 0x16a438587350e6e 0x27e25b809e82a3 0x13c20aac2e10009)) (q (w 0x38458982691d2e 0x5a66f5844106d2 0xec0b7c7671251 0x5d62ef81cc82e7) (w 0x5ee1d2839d0419 0x2a945ce86751b11 0x19bc557417d8dbe 0x7ec505868f034f))) (q (q (w 0x5f6385817c837f 0x11dc2b78a170141 0x6fa0e6c55b08e2 0xb1c55341bf8d9a) (w 0x6fc21a83f109e2 0x4742d886b110a2 0x15ac29989110142 0x18cc25681cd02d2)) (q (w 0x246c3b589211456 0x2c400c83c707a2 0x2a2426a84d315e2 0x235c4078a350e72) (w 0x1c2c37788e111b2 0x13a426789171256 0xec2ad86ed096e 0x1742050c00502e6)))) (q (q (q (w 0x134c1e386290c86 0x6ac37788d9146a 0x140b984b71246 0x13c2050c1550142) (w 0x15ac0b441bf87f2 0xe9466541698ade 0x243c05d8914839b 0x5a412c891083c3)) (q (w 0x12dc27484cf07a2 0x78400c855b0dda 0x2384407808b1242 0x245c26988d70e72) (w 0x28d426a892b0ed6 0xec05086ef11b2 0x1d4a00cc173096e 0x38c0df403b8cb2))) (q (q (w 0x29fc55d8c2c8117 0x28d426a81e103cf 0x2e741d086ef11b2 0x32ca100c6e3096e) (w 0x80400c42038c66 0x662ad81730142 0x24aa050cabb02a1 0x48c51140198032)) (q (w 0x5462cc80188247 0x2484488818300b9 0x8063b3891882e7 0x133c490805d031e) (w 0x243c2ad86ed09d2 0x155c49442059252 0x2442102c019040a 0x544102855b0246)))))) (q (q (q (q (q (w 0x248c1e984d68423 0x1ce40b48c830172 0x236446b880f146a 0x155448c86ef11c2) (w 0x289410889171e32 0x54400c84b7040a 0x8163b3894482d3 0x5a648a815502d1)) (q (w 0x832108c54d1241 0xc02109c27504fe 0x6c3ba826901fa 0xa4404f82b509ae) (w 0x203c46f84b700f2 0x236451a88e10f0e 0x54449040fd8f52 0xacc1908bda82a3))) (q (q (w 0xf4c2d88775052a 0x135a10cca3509ae 0x15cc229888d1b06 0x21fa10ec52b1bd6) (w 0x87403e888501fa 0x28d425b80790a56 0x40449440fd91b2 0x1d9c51c89168203)) (q (w 0xe840f3421d800a 0x1b8c10e8929173a 0x79e2ad890f122e 0x54210ec1891285) (w 0x640f385570202 0x24a40b589188203 0xffc50b416b922e 0x2dbc49189250432)))) (q (q (q (w 0x235c64187871512 0x196437788e111b2 0x213c371870b154a 0x15bc48b892902d6) (w 0x2ec2ab85550202 0x14ac2ad84b703ce 0x6fa080c1690032 0x23c48c40df81be)) (q (w 0x1bb427484cf121e 0x1d9c0a8855b0b2e 0x1f240ba88cc811f 0x2d404f877310f2) (w 0xdcc22984d7017a 0x1fb416784f106ee 0x3f42b780e11402 0x642958003011e))) (q (q (w 0x12dc03c81510b2e 0x28d4470880f0522 0x1bbc46b873911b2 0x692047c1690202) (w 0x21e43de88cd0b7a 0xccc180877d0ede 0x135c00d83250232 0x2ec2ab8a550566)) (q (w 0x237c3c38a35011e 0xa4447088d911ae 0x5a408086ef00f2 0x642958003096e) (w 0xe7c1cc820c8033 0x6600c892a811f 0xd5404fc2870789 0x26605e809881fb))))) (q (q (q (q (w 0xeba080c76b005d 0x3f449441198eca 0x24440c080050eca 0x246425b8ac9121e) (w 0x203c51a80e11c5a 0x1bbc47088d9199e 0x4043b589190232 0x120c3a640fd8032)) (q (w 0x2c5424285908203 0x192c4454119973a 0x16f475888cc82a3 0x95455741698efa) (w 0x129c71287330d22 0x11220b5c6cd0c92 0x33aa0bac5890b1e 0x79e36681bf8e16))) (q (q (w 0xad4159877702d1 0x290c48a416989ae 0x1cd2111c0030433 0x245a11ec6cd155e) (w 0x24a20aac91502aa 0x24442c287670246 0x248448a8ccf01c2 0x88c07e801902aa)) (q (w 0x12b4319868e82ab 0x90655f84ec847f 0xca091c5850245 0x151c25b83f3013a) (w 0x91600d8c148067 0x912124c0fd1241 0x135c26a82b502d2 0x40c13983c4848b)))) (q (q (q (w 0xcc26a41038686 0x243c0f08b81048a 0x16140b181cd0206 0x24440368e2d09da) (w 0x203c3c38a350e72 0x235c06a80e101b6 0x246466788e111b2 0xbc14886ef00f2)) (q (w 0xaa407e8019096e 0xbe002824902aa 0x2e742c085771e0d 0x1b8c445815114fe) (w 0xaa448b81e11252 0x333c3b380d50492 0x3f60aa802f0032 0x6ec0e985e31249))) (q (q (w 0x29fc63f82dd0cb2 0x54434d828f0dc6 0xc7c6a689228207 0x24a426a82b302d2) (w 0x74c3118d7a82a3 0x1dd442783fd124a 0xcc15c891b0036 0x40c487832d0a8e)) (q (w 0x245c4948f0102a2 0x1e1c06a80050492 0xe41f88a8911c2 0x235c39c84ed0ece) (w 0x13542298019199e 0x28d425b80fd09ae 0x55401786ef11b2 0xe63b3802e8067))))))) (q (q (q (q (q (q (w 0xe449481cd0141 0x243c0c1858501aa 0x23843c3829119b6 0x38448882490dde) (w 0xcc0aa802f199e 0x113c24d40198032 0x199c13f868a805f 0xe1c10640338c3a)) (q (w 0x6600c892a8073 0xe2050c21d1309 0x442104039871a 0x392207ec3cd09ae) (w 0x28d407e4103879a 0x3f646f884911b2 0x88a0a8c8111b75 0x7820aac0190ec2))) (q (q (w 0x58e15484cf02e6 0x620b4c4a10b51 0x5ce0018a3b0ec2 0x2d405e87751e6d) (w 0x3fa10ec4d709a6 0x321431486430d92 0x88e494892301ff 0x542122c49f0cf1)) (q (w 0xf341e581030efa 0x133c76381e082a3 0x92e2bc84488493 0x15e40af84650891) (w 0x92466f83550b06 0x244448c81e11252 0x36ea0afc0b11242 0x113c22042498b62)))) (q (q (q (w 0x40c07e841f0efa 0x325207ec8df1092 0xad4229801b0b7a 0x3f40b1824f89ae) (w 0x1e1c03c86ed09d2 0x156c3af88eb146a 0x1cf4428856d0ad2 0x13ac13488d9096e)) (q (w 0xa4400c8743059a 0x5cc37788e1101e 0x57c26a40fd82aa 0xaa437684e901fa) (w 0x23ac46c8a35096e 0x55437788e1101e 0x1d7c3ac876102e6 0x372c22440fd8032))) (q (q (w 0x24a40b185830af2 0x2484488891903c2 0x54426b815f8552 0x1bb42748e3f07ee) (w 0x28d425b80790522 0x238440788eb11b2 0x643af87590ec2 0x1bbc46b8739153e)) (q (w 0x55407e8ccf01b6 0x38640fe415182e6 0x23448482870c66 0x246408f812700da) (w 0x36442ac805f0376 0x1e2c55c81c9149a 0x1cfc3ef8841110a 0x1df43ba876f0e06))))) (q (q (q (q (w 0xc7c10b885101f6 0x93c22981950036 0x57c26b82b50566 0x28d414884b709d2) (w 0xc3768151000a 0x1e1c46c84b700f2 0x238440788eb0f2e 0x643af87590ec2)) (q (w 0x1bbc46b8739153e 0x55407e8ccf01b6 0x57c26a400382e6 0x1d843ac875f0006) (w 0x23644078a3511d6 0x5540b986ef11c2 0x1bb425b84e90032 0x155c19b88648007))) (q (q (w 0x28bc59740059702 0x28bc6f640199bda 0x25cc4318b5080bf 0x2360d48b0680f3) (w 0x11a07ec66b0be1 0x160c22440478e72 0x49e1e887ec823f 0x1a320a8c58302d1)) (q (w 0x2fc57841558ce2 0x18a42e740bf896e 0x1944106415f8c86 0x5ce33584f882c7) (w 0x399a00bc0171385 0x1084578807f0022 0x1ce44248869153e 0x36c07188a1114e)))) (q (q (q (w 0xfdc65588930b8e 0x93e1e584b70b62 0x294212ccc670b8d 0xfdc6ef841f0cb2) (w 0x9ae40482cc84cf 0x174c2e780291b51 0xffc0e588748053 0x9ce53c84d284e3)) (q (w 0x22a147c3971ba1 0xa6625b8af1143e 0x2d5a14dc01509ad 0x335214fc08b07f2) (w 0x97c55d42ab831a 0xb1612f8d88855f 0x1174163c1ad07d5 0x1cc435987890b9e))) (q (q (w 0x2e32170c6c30c5a 0x192c6e742f5988e 0x22c447d8b3685fb 0x196c2768873157e) (w 0x313a17fc3fd0ada 0x18e413943018e4a 0x2a241e585b104ce 0x2bc4433884710c2)) (q (w 0xf6c2e84267896e 0xc49342738c8a 0xc06180886e8607 0x37b2183c2ef0605) (w 0x12dc2d880bf0602 0xc061838914817f 0x2c02183c5b514d9 0x3f41f8848d0b5e)))))) (q (q (q (q (q (w 0x2bec3358c3f0d1e 0x18c41a48abb0426 0x2bec07e43098db2 0xc2e359870f041a) (w 0x224c4378a351551 0x16c41e584b71bda 0x135c15685c6861b 0xab651a89eb10a2)) (q (w 0x37aa191c1a314ed 0x12dc27889e707e6 0x1a8435685d28653 0xa7c0188b0c8673) (w 0x29c466d403187f2 0xcfe1488ac90677 0x15941a0c3691b29 0xdfe5f8863e869b))) (q (q (w 0x8721c0c75d13b9 0x28d455f80f901be 0x2024406856f0ad6 0x28c41b48a011b2a) (w 0x87619780f9896e 0xcee148833b1701 0x1a421c1c39d15e9 0x1d744954385894e)) (q (w 0xc0a1cec9190733 0x1d7448c43a985d2 0xece28f8a528763 0x2c409c8231026d) (w 0x1c440828d3f023a 0x2b9c49184490796 0x11021ebc5851c02 0x21cc6c188471c4e)))) (q (q (q (w 0x16a41948031091a 0x12dc2a9854509a2 0x3b8a018c2910b2e 0x37b4278892507e2) (w 0xd9c10d8d8c8653 0x2e1c158872d06c6 0x203c3c388ed059a 0xc4194887710de)) (q (w 0xcbc148873b096e 0xc605e80b50b72 0xcc004801f18d1 0x26c0d4864707d6) (w 0x7341c18b8d0426 0xca40188b0a839b 0x10641eb81cd01aa 0x50436b8631099e))) (q (q (w 0x243c700832f0522 0xc0417489170676 0xc62c28303096e 0xc448d8a1b1975) (w 0x16142cb80031232 0x147c65d4031873a 0x246c55f8cb70283 0x234c070821d101a)) (q (w 0x24441d489170522 0xc418183011232 0x7363ae893c8063 0xfc41328d6d1965) (w 0x208c36184f1076a 0x27c42568c5f157e 0x38448d8a1b101a 0x244410e88d306d2))))) (q (q (q (q (w 0xa4419d890f0306 0x24641d4832f122e 0xc0400184b7099e 0x59c18186310b2e) (w 0x234a018c39d0062 0xc4494421b8522 0x283456088d28063 0xca63b48a1a843b)) (q (w 0xc41b1c7691241 0x77c0018a408063 0x243a018c9290062 0xbc401843678aae) (w 0xff455540318606 0x16140a043a987fe 0x4c21041418306 0xc8440788470bae))) (q (q (w 0x34fc43588670656 0x4e1488a7709ae 0xad460a801b09ad 0x234a190c7fd146a) (w 0xcae07085651b26 0x13521ebc5430139 0x28d466d84d7024e 0x6c41841278ffa)) (q (w 0xad426b84d509e2 0x1ff451a8abf19b6 0x12dc1668809101a 0xf4c19144018522) (w 0x106e46a89e68647 0x15a41b5812704d5 0x9ae14884b70ada 0x72e0e583ff1619)))) (q (q (q (w 0x8321ffc2911a91 0xdac200441d8c96 0x2aec50e44018ad2 0x10ce1e380fe884b) (w 0x1b2464286b302bd 0x10f61e38d3e886b 0x354a21fc651148d 0x11361a48abb0426)) (q (w 0x113461d821308fd 0x3262226c6290c86 0x3f410644538aca 0x23c16e86bb0546) (w 0x1c34799408f8dce 0x205a151cc8511c6 0x9ac2004455842e 0x30fc55d8c3284d7))) (q (q (w 0x243c49286d90803 0x13c46f683f10c62 0x12dc1ff880d157e 0xba448b80bb0d82) (w 0x4dc1ad821e88b7 0x1c340828735010a 0x60c0a88cd50892 0x112c490890f1222)) (q (w 0x3540718d830882 0x2ec05886c108b6 0x15a42b685710ab6 0x158c01882e9122e) (w 0x244209bc3030602 0x286c490890f1a3e 0xc0405d8003026e 0x4de2b885630ab6)))))))) (q (q (w 0x248c22483091855 0x18e471d86430c92 0x1fb210fc6c104fa 0x2cdc22785dd1b76) (w 0x23ec56284d3083e 0x203c51a88471162 0x21dc4378873157e 0x24941fb82ff153e)) (q (w 0x2c438b84b7043e 0x2484488818302a2 0xdac20d80e1121e 0xba448b8291026e) (w 0xc0405d80310606 0x43f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,37783433354946641343717405),(3,220453289377796),(9,95042183341600251779596748696933610324794396939272198),(11,26296165952673816068153365),(12,31133566489237843035340822),(14,7969952820925856006277),(20,604184865318429938479321612437),(23,12396644414229773402128),(24,1135000021809946709),(25,1148547662855119017),(27,74961702850856957379215560),(28,106115691372716),(29,140202632265839),(35,1860096053350121494),(46,9150584977339186413664),(47,13245226163519336554518),(50,109962438246537),(51,116560313417877),(53,1148557008704356527),(54,106113677393950),(59,108202919607636518030991401),(60,4624835079179773564950567679475732),(62,12839492374438441771036),(63,12101532538946816909380),(64,4422080338314117699579800034803847),(66,557139212270719285252192338054),(67,4219251282054889266484086431613062),(68,98967322140813),(69,12617964804669790674951),(70,9335097462319832473769),(71,70126220757663846895968406),(72,15237573608719084118071),(75,62870636662092569238446216),(76,25691666153878105062809606),(77,125907236135081),(78,27204041057644087159070738),(79,869299194304995488),(80,7121262956101197283358),(82,108312298430598),(95,2535558723118196651330077731618838),(100,1139536064345972893),(103,1071984270166769830),(105,13208364209366676987945),(111,12617964804669790478343),(114,99135754523020228232028167),(124,2535516627715661643373835234746399),(125,15237452002731642806327),(126,9076843046387410395302),(127,139103590449321),(128,9408965512753544028359),(129,27203967239142594794635270),(131,1126021967331434643),(136,37887561961829607508515083702670434452),(138,140202632208556),(139,12953509940),(140,631425893670441575936614187166),(141,250081419057316350360830394372),(142,9408965512753543741599),(143,1013432526336262303),(144,140202632143007),(145,1148557008301367455),(146,3431477246561202905094),(147,4649874170731078491449488320076337551983919124),(149,16912425057),(150,703187724824897537175839735820),(155,418462120510581954522848436245),(160,9408960997607634886813),(163,13134568226422474448932),(165,1144037459111125057),(167,631425892784853725417055871134),(168,123708950970527),(169,232751467765222564116929134614),(170,1062963875161702575),(175,9335151505515360886948),(177,1139541013222080686),(180,123709957988512),(181,9335178528760983527605),(183,16912425025),(185,9187523510829667704929),(186,140202699489439),(188,79169199677481),(189,140200551743647),(190,1148557009576845534),(191,1099008066954502340),(194,1148524020469325969),(208,11363649248705133256724),(211,1148557009240957109),(223,140204713083085),(229,31133049957870936080433159),(230,1144000075648213020),(231,11363433064927097757716),(240,98966516178965),(242,51510160880965144032246402327869702148),(243,140204712763573),(250,1035937876733272169),(252,109960826789897),(256,12885926009),(257,1062973220607885481),(258,864777998263328798),(264,123153691680853),(265,12483698857),(268,4295393320),(269,11437373174605322559519),(270,26297272838398426908868639),(271,28082517534496557178382928659073212437),(273,107763481935972),(276,1139544858761240750),(285,140203236565158),(286,139104999612590),(287,1071980419862626473),(288,1932095923027591238),(289,1148555358832697527),(290,9372022476213258363054),(292,126035202631746106753171506),(293,1013432525530955935),(295,2109625644956453574011459668967460),(300,257522057164280582913217036324),(307,574435614100210621241642098761),(308,1396163717401862163),(309,172884047377117962490721708410870633250836),(312,257522661221316971963724513287),(313,1044961021390299300),(315,106115355779217),(318,1139540463600345245),(320,9261373529272213880982),(327,9408965514402811355295),(332,30528771538038850943639559),(333,12544168821172140580869),(335,257517825333530543611818606599),(337,76473007712826535630413980),(341,123709957578897),(342,8458066893528130193255825274339381),(343,1139542110183596189),(347,128150748948012475185659933),(349,102266796662933),(354,1139548161054728383),(355,69218825511269061470003365),(361,128150822743997068924469279),(368,626472924218568073432918458537),(378,1148553159809269919),(382,1148557009912037549),(383,38387232159450403762200638),(384,761165517469425716),(385,136346421878869),(386,140204511649982),(387,140204444541157),(389,76473819464163364680597673),(390,302088503152122026567689216022),(397,9076897086833086128283),(398,75564874335441879278280861),(400,69288037731723697356539949256733245446),(401,30528513261087326856183813),(404,977349846669787201),(405,29319661241965289094397983),(408,8301904131263285936158),(412,1112516666678870180),(413,37782068178780599597047837),(415,29319587441478195374104605),(416,28412966877254317213392927),(417,106115557081245),(421,616568497283720817802066059390),(422,29319661241965289094422559),(427,16980025517),(433,15033409601),(434,1783461190794838047),(435,85770296336469),(447,4021840609816753848364),(448,1135043454063018049),(449,77077212197062438848536726),(450,1062977069167222960),(452,106115691282591),(453,140200686117036),(460,17046675521),(462,17047224445),(468,31133160660864922755940356),(470,1148540514352070815),(471,69277554573364),(472,12885942397),(473,136904298799264),(490,59488956659663841706005026728650768388),(491,240188478356786128389470199826),(495,9076870067985173766183),(511,11437553318590417379350),(512,626472017819364788883894378653),(514,9408884439714182586569),(518,1121523315305422983),(525,28412966877252667945926678),(526,139104127238318),(530,1148557009576378525),(537,139103590228037),(538,139103590228132),(542,59542732931841175828447252),(543,9408979022453384118445),(544,224306412503116),(550,1139536613699035293),(553,29319845718424220560777236),(554,37479061866046405432614940),(569,59489240672820323180530519413730222121),(580,131401304367238),(583,99135754568063921825587268),(584,462838519469914276700740816795513250979861),(599,16912474233),(613,1139538263033618601),(620,15827720793143261036564),(623,118761551593620),(625,8449581680390569533588),(627,1139540462594072724),(636,9187550532977523703905),(641,999917878962077846),(644,1013428127551529110),(667,126035018123768025208995866),(680,3121461),(691,1144031963700273247),(722,8302003224201131196575),(741,9335151505514488570013),(744,1062977070777794724),(756,1076488417469587590),(757,118761550553109),(758,131404995559591),(761,118761551470739),(797,1139547610291798184),(847,1927607717301207090),(889,140204444655847),(900,51510160846302823079829717666335080452),(923,16980476092),(924,3383639),(937,140203706269886),(939,1148541615004565708),(951,213856219611140),(952,1135044007576961088),(953,216055242866692),(954,218254266122244),(955,11363649242107861958661),(956,213858904293420),(957,222652312633348),(958,224851335888900),(959,13134568226422340083780),(960,113945243463828613737652292),(961,31133308234815862091358230),(963,3547445),(964,9187541525778134745284),(972,216057927548972),(981,3514653),(983,16783410208714565355270796704385048598),(984,3514655),(998,30829305680793252013326340),(1002,10957658747848140128288),(1003,3481897),(1004,3547433),(1005,126034501461787381667758092),(1007,217707194990636),(1008,128452426897000134244352014),(1009,222105241501740),(1011,126941269622481847775969294),(1013,216060075294796),(1022,3416373),(1023,16711589942),(1026,71951727107388618047669606339116867622),(1027,107598124629397786098835497),(1031,3547447),(1032,224307217989731),(1038,38083524784862568542208030),(1040,1139531116745236680),(1043,8560320698775009566884),(1051,3187055),(1059,3481929),(1060,3514697),(1063,217709342736460),(1064,1878068121400131634),(1065,1945622115810689074),(1073,12581143384562709635110),(1076,3514709),(1080,9408852906269715611798),(1082,2109625640725028670359478737354774),(1096,3514721),(1099,881506399244266231986032812052),(1100,9408979012007151444116),(1101,107598382910851808959569961),(1102,126034354072493372836585513),(1103,1148541615004664012),(1105,75566866777478066511241399),(1106,3481957),(1109,2941225),(1111,3449191),(1112,3481959),(1119,9335065928324669931654),(1122,1134992872366907445),(1123,1026930674324283433),(1125,762589200042650530362150666244),(1127,762589200042650530363560067078),(1128,15385071003414905503780),(1129,11437373174605322534943),(1133,139101174472878),(1138,1071984270032773325),(1139,140202833862860),(1140,1139548161054711981),(1142,3416445),(1143,9002984002601855000597),(1144,869298093920936096),(1146,3383679),(1147,8302007721203017785480),(1148,3137895),(1189,123709555335328),(1211,8707673920001390084148),(1241,1067469668241670228),(1244,1135023662853529684),(1249,26296165952668867930267652),(1265,12618036868861838114889),(1267,1540282755446382614),(1268,6383316631413488566420),(1269,3416421),(1270,2810185),(1271,886458763716739087168616841238),(1272,3383607),(1273,139102919237789),(1274,113260906021007),(1275,1071984270166614182),(1276,140203706269907),(1278,1540282755446104086),(1279,1396149973036736534),(1280,11437373172956055117855),(1281,140204713124076),(1282,140204713017557),(1283,1531274456680013844),(1284,257517220870620737397615394824),(1287,7969952822025367494789),(1288,126456656355462),(1290,139104798802156),(1291,13208364209916567396422),(1292,119305065365576),(1293,119305065463880),(1294,140204713083068),(1296,123709958062281),(1297,140204712624309),(1299,1139547611433074904),(1300,1121531562716569813),(1301,140204712566957),(1303,2941271),(1304,26296534923593984560586772),(1305,107598235323379625314820132),(1306,3416405),(1307,128101158518856),(1309,4295409704),(1311,8523368657784919367830),(1312,8053588008),(1313,12147228712),(1314,9002984002601856114889),(1315,1148557009576886460),(1316,9408852905719019782279),(1317,140204712829133),(1318,1396146124410445839),(1319,972894631259349140),(1321,123709555286176),(1322,1387138925356941332),(1323,16980418748),(1324,139104663568468),(1325,3320765255823988736044),(1326,1148557009240989885),(1327,139104999710901),(1328,139105000128573),(1329,9076901584935490994326),(1330,1148547662855143593),(1331,139104999612573),(1333,1139529467276443796),(1334,140204444541154),(1335,16980222140),(1336,2793781),(1337,1535756613347213332),(1338,25692699239112873404039188),(1341,257522057164249056065618214932),(1343,140200551833772),(1344,9003056068993060806852),(1345,138544975421525),(1346,16980082797),(1348,3383655),(1349,2941285),(1350,13171443699621292458022),(1351,1139534415481462938),(1352,1531270607113969684),(1353,140204712829116),(1354,16980476083),(1355,16710549556),(1356,11437553318590417354790),(1357,1387154318989631508),(1358,9187586568371679437001),(1359,1540282755446382662),(1360,1121530463204991192),(1361,12618144956902162448454),(1362,1148557009711120606),(1363,13208413748962578186278),(1366,886458763938104537795170590758),(1367,139100905971886),(1369,1387141674270367780),(1371,9224371956382669463709),(1372,1396149973036736550),(1373,139100905914525),(1374,107598235332395619655786537),(1375,3514711),(1376,2810167),(1378,11437553318590417379366),(1379,76473634987712128990462130),(1380,12544222866021097578525),(1381,8781695133509798650032),(1382,16912474209),(1383,136905640370273),(1384,12885942369),(1385,136901345402977),(1387,17047715937),(1388,16711491636),(1389,8781695134059420057773),(1390,130857454665901),(1391,631425893670432554441829171358),(1392,13134568226422339821604),(1393,136904768676053),(1394,1400671166997774358),(1395,9408974512256620175567),(1397,130857454641328),(1398,140204578291884),(1399,28412966863738020437475350),(1400,12544240884268099321929),(1401,9298230997419579277484),(1403,8412616116498780954676),(1405,1040433780048076967),(1406,1148538315596882077),(1407,9335151507164830122148),(1408,267426484283635819374929559620),(1409,31133566403654604560826376),(1410,345768760463617649278324521429855204778139),(1412,1531332180906229780),(1414,26297162157928486757777430),(1415,1148552611127369911),(1416,56829324605287432133439569433671221335),(1417,11437373174605322436639),(1418,1148557009711120574),(1419,75264709114047156589224070),(1420,1396146124611698710),(1421,1098997070630109205),(1422,8560320698775009263749),(1423,1540278906014556182),(1424,89464237222577360865640456),(1425,1031443076219117701),(1426,1098995421160185877),(1427,75566940623001156706558099),(1428,9297978755151536250903),(1429,963883583378350217),(1431,13208332683068834390054),(1432,7084252354570109820981),(1433,1013428677173125280),(1434,8523404687681584226503),(1436,124825649627337670324174870),(1439,23576857594774246954082331),(1440,1121523316177813670),(1441,74357239914028594649227462),(1442,9076811514592278274246),(1443,972895730301067411),(1444,9408965501208202059959),(1445,74357239909522245437104278),(1446,3468402264857574031380),(1447,1148555359033942175),(1450,124825428261900238379884582),(1452,1013431976446255264),(1453,1013428677844263072),(1454,123709555318944),(1455,1013430327178879136),(1456,9076843046387409543207),(1458,1035937873579024425),(1459,139105000005820),(1460,73753182904656193364926645),(1461,1148553160883462334),(1463,140204511650014),(1464,8302021240249378193558),(1465,99135754491495030840434705),(1466,2109625640725028683870277619466262),(1467,108202919607636519171989542),(1468,1139540463466348708),(1469,139100838797477),(1470,1148553160883183793),(1471,37886162168527296696848037896486379542),(1472,12544348966810663952413),(1473,9076870068535266418886),(1474,1148553159809417388),(1476,9261364533069014925476),(1477,9371972920119111884869),(1478,9408947485157673500831),(1479,8781713156155719098565),(1480,123709958062287),(1481,140202833805519),(1482,9298185943824139755625),(1483,487343506729484181095382454188539709521961),(1484,3136320334185749331972),(1485,15384967400829514850324),(1486,1148557009710989502),(1487,140204713124028),(1488,1837521980522930254),(1491,1148557008100319422),(1492,1148540514956067020),(1494,139104597016763),(1495,887303695062114436),(1496,108202698242201285109932073),(1497,11437229051169969717255),(1500,1148557009106772159),(1504,4990022472863264925714901640593543),(1505,2361444477154332344336),(1510,886458763716739087169086742566),(1512,11437229051170506792998),(1513,13208337187768711176199),(1518,27918278760),(1521,1148545463832150192),(1522,13134568226422474448964),(1526,1139514071965794452),(1527,1139516820744863892),(1530,68915450006910275297214518),(1531,140203236507838),(1532,1148544913740849353),(1533,13135104156977221902372),(1534,881489781753752353368714264644),(1535,74357461157846294518423702),(1536,10920940888539839766533),(1538,1144019866589339712),(1539,12953534641),(1541,881489779466072385641662685252),(1543,1148557009711014095),(1544,24093073512),(1546,6896266878942124277306173086023684),(1547,77078097798422107887231133),(1548,1819489987478298665),(1549,9076843046387410460847),(1550,7969961829224622252167),(1554,1148553159809441964),(1555,31133566412661804285370376),(1558,16980082861),(1560,1148544912331448513),(1561,76473634987715428330553532),(1562,12987449133546267705376),(1563,8523368657784785150088),(1564,1035953266741813289),(1565,139103590383803),(1566,9408979010357816631455),(1567,1108012515215138985),(1568,1139548157161939118),(1569,1148554809681100897),(1570,2941239),(1572,1121530462063993028),(1573,136903627808916),(1574,139101979713693),(1576,981902929958609095),(1577,609136625549358428175966994566),(1578,8560262142083443769477),(1579,73752444949314404689027219),(1580,1396198901773951014),(1582,1148555360443162783),(1583,1148554810553598168),(1584,76473782561659220706082997),(1585,1067478469435760772),(1586,7424248318089640411994315257593902),(1588,4706088535477877643381044008779910),(1590,11437445226701466550279),(1591,13208337187768711651407),(1592,1765480330611507246),(1593,1148538315999994054),(1594,9408961004756541432034),(1595,1076486768202145926),(1596,122608969900183),(1597,981886983952621719),(1598,8302034751047723458720),(1599,1148557009173799084),(1601,17114833125),(1602,16980590821),(1603,16980418779),(1604,14020088505352483135548),(1605,140203236270257),(1606,1044961021591658672),(1607,4990042280206309504225034221305990),(1611,9003056068993060610221),(1613,9003074085041173471396),(1614,1121526065091354820),(1615,9076770979996407218326),(1616,1148557009576534173),(1617,1121527164602982497),(1618,12654934865557425012774),(1619,125908511531209),(1620,1148557009912316094),(1622,1031448024021876937),(1623,1035925232349929606),(1624,15200585535083281694728),(1625,1062977070509400240),(1626,267426484283635822124312592404),(1628,1013428677844263113),(1630,1148541614467653792),(1631,1387141674270367764),(1632,1098997070630109317),(1633,1121515068766961797),(1634,1535760461839351828),(1635,29319587441475446460792861),(1638,20871848040),(1640,123709958054089),(1641,972894630990553221),(1642,123709957603473),(1643,1148548761964372158),(1644,140202833731774),(1645,11363577191111095369757),(1646,1067452079008948356),(1647,139104060186781),(1649,1139548161054351517),(1650,1148548761964232863),(1651,140201625632927),(1652,1139534415213011092),(1654,1148557009710604447),(1655,9408979025201894645919),(1656,8302034751047723122833),(1657,257522057164172478927826354196),(1658,9076770979996205965462),(1659,1121518367436087446),(1660,139105000169660),(1661,1148554810553467081),(1662,36875853429412795251048468),(1663,9335174021313602404500),(1664,9408960992110882447510),(1665,140202632405182),(1667,15385134050509878386741),(1668,1121531563521925336),(1669,136905574113496),(1670,1121530463137865944),(1671,1013431975909269661),(1672,1121531563521908952),(1673,9076798002144061571207),(1674,1121518367436087431),(1675,11363757329598631878676),(1676,1139547610493419735),(1677,9335007374382420426884),(1678,1121530463204942039),(1679,1013431976445862045),(1680,626473226745202418463415222453),(1681,76473745668179870453792949),(1682,123709555343455),(1683,1139541011276013700),(1684,9335025395928628043977),(1685,1139528917520589001),(1686,1148541613997555871),(1687,8560262141533687939208),(1689,206716306792489),(1690,1130525566757953671),(1692,1148541614534877392),(1694,1098997070629601427),(1695,25692699239116721896177684),(1696,1148541614736162970),(1697,74357129233564152391417988),(1698,9335151509362980856004),(1699,1139529467276435661),(1701,9076798003793396162695),(1702,140204712960188),(1704,1148545462221480112),(1705,1062977069301235887),(1706,9150634525732254580777),(1707,4990042282019735149658621567631494),(1708,9076798003793396162710),(1709,70126147096801536703266948),(1710,1044961020786090148),(1711,7932955736241568268438),(1712,36573843348953219870400532),(1713,1139529467276443844),(1714,9371954918370355814558),(1715,12618144951404268666911),(1718,586853704731496090487578239174),(1719,15237433991081509568534),(1720,591805464962424588981524570308),(1721,9408911461862038323398),(1722,812120100536059364814025449509),(1723,2109625644956638050465994297081897),(1725,1148545463832068262),(1726,887308094182588581),(1727,139101979844796),(1729,1842018980395655174),(1731,103374594981762692249214998),(1732,1139548161054335150),(1733,1139540463332106397),(1738,28412966877252667945951263),(1739,136905774579814),(1740,31133566520765789206003734),(1741,107598235323386772274618404),(1742,13135149190774271000612),(1743,1148557009576632508),(1744,1148557008301646014),(1745,9335097462319832539309),(1746,140204712976574),(1747,1121530463137833175),(1749,206716307038249),(1750,1076477972109123718),(1751,1013427027637182621),(1752,1148554809748136137),(1753,9187586568371679535305),(1754,16979435581),(1755,20737630312),(1756,9408852905719624155286),(1758,1013427028107010208),(1759,123709353959584),(1760,954875284611965093),(1761,1148557008704037036),(1763,1139538264174731440),(1765,139101979811997),(1766,9408915952815201378438),(1767,1148557009912430780),(1768,1148555360644874430),(1770,56494238584414953737772551930726752262),(1772,886458763716739078921877053478),(1773,108202919607636519910301769),(1775,108202919607636520111628361),(1776,77078356151936474907336882),(1778,123709958037705),(1779,9371702663459204046949),(1782,12618036865013211799574),(1783,255046176679795867854066466838),(1784,9408839397120100843670),(1786,1396163716931960851),(1791,604183655802242451499356684420),(1792,123709957972128),(1793,1139534415213011140),(1796,1032535084037082625523725967380),(1797,11437553330685045162015),(1800,124808865546388),(1801,129757941997617),(1802,119311306784854),(1803,136903760986196),(1805,27203967239144242988359686),(1808,6247229764068414440926157362839558),(1809,1148557009912447198),(1810,1139541563179376841),(1812,7121298999746992775313),(1813,113945317250806005604073494),(1814,11438129849720592064565),(1815,999917878961954963),(1816,1139536613766406320),(1817,8560320685028630585465),(1818,11363649242107862130708),(1819,11363734836890000859156),(1820,9408979023550479843517),(1821,1067448230181314708),(1822,71939646596761015184359593),(1825,864795044384989340),(1827,1783478785128718412),(1830,36573843357957120254713887),(1833,2109625640725028670359478737354783),(1834,11437445230550093045801),(1835,1148555360645005502),(1837,89767428043307229095829545),(1838,38387195256937462955900969),(1839,13245226167367962869833),(1840,1148555359906750654),(1841,604186074354943536044875022504),(1842,1071986469257355409),(1844,9187491977934352736390),(1845,1139529467410686085),(1847,13134550210374361653293),(1848,31131795439656287464644612),(1849,609136020754362200886062203080),(1850,881444743842984925567394422825),(1852,1072180899449401205105204060198),(1853,1035941177416278183),(1854,255046176864326375480163336233),(1855,272378244514577812723161440294),(1857,11363649245956354228265),(1858,12544240880419607224340),(1859,810742502202318997),(1861,1531292598890307652),(1863,59485062437019034444343754795411193860),(1865,107598235323386772274356229),(1869,103374594995273491332653087),(1870,14647106637931078631428),(1871,108211478896886720403791879),(1873,14647097629632178044934),(1874,14905424107008606674981),(1878,1148557008301383839),(1887,12544240884268099321933),(1895,869299194304921649),(1898,15053106165233746616398),(1904,8523409190730717511876),(1906,93091014645392451370721300),(1917,12885942393),(1918,1148557009710653599),(1922,11363487112520941248532),(1923,139104127500494),(1924,139104127500367),(1929,139101174407294),(1930,106111328813108),(1933,1148544912062988454),(1936,12953493558),(1941,16980418686),(1942,140203236565190),(1943,16979574884),(1944,123709689569486),(1945,15101280465),(1946,9408695262138332397718),(1947,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c1e383cb0445 0x246a10fc0310e2e 0x24440c1821f0766 0x106c0708921121e) (w 0xba448b829106d6 0x4dc18080bb0606 0x87e1748988826f 0x16a09bc763026d)) (q (w 0x1104210841f0926 0x1dbc3be88450f16 0x40c0098323024e 0x36c27580138522) (w 0x15b42b4826b01c6 0x1c5c18081df096e 0x2b1202dc1370062 0x23ec42887490bba))) (q (q (w 0x21bc55f8703101e 0xbfc54f801310ee 0x16c48b422387ee 0x30ca02dc30305d2) (w 0x40c1f88d3f063e 0x4e14887170026 0xf2c135c77d1021 0xc2669f8cfd079a)) (q (w 0x60c53781510891 0xc2418f832d121e 0x21f21d9c5290e06 0x13542ac801b0ede) (w 0x28d466d82b509ae 0x2a7c43b886f0f0e 0xecc009843b07e6 0x77c25b89250db2)))) (q (q (q (w 0x4dc01886c10e2e 0x38c18186311242 0x2444148841b01b6 0x88c180836b1b2a) (w 0xdac20d80e301b6 0x12dc17489170522 0x4dc38b830103be 0x4e02d80310606)) (q (w 0xfba02dc4ad1a49 0x7dc0fd815f1b8e 0x12b447b8c55085e 0xc84124812683ef) (w 0x7dc1f88a9f10de 0x16c20d80e301b6 0x1ab436c892505fe 0x18c437c829106d6))) (q (q (w 0x248450d891b122e 0xc25b84cf05d2 0x4dc36087170602 0x4e00980310606) (w 0x1b644c28db312fd 0x49e318821f05d2 0x1a3a09bc51f00b5 0xf1c21c8d7103f6)) (q (w 0x13b44378a3509ae 0x1ab40fb83f1026e 0x18c4256851f0df2 0x49c2ec898512fe) (w 0x1b0425b84e9099e 0x1d8c009412785d2 0x4de17489168027 0x1bec0fdc9eb17f9))))) (q (q (q (q (w 0x12dc6f6830d10de 0x2ff210fc5b10796 0x88e4f582ad0df6 0x1cd2124c1370605) (w 0xe946c442ad9576 0xece21281e0861b 0x1ac488855b0681 0xaa449083b319de)) (q (w 0xc7c518406b8d82 0x5f42c287351222 0x1c2c492806b1242 0x2a92035c6c11256) (w 0x2a7c6ef855b0cb2 0xf2c111886f115a 0x1b5c36084b70b62 0x33bc488417d87ee))) (q (q (w 0xfdc10e89210766 0xece14886c10552 0x286c37c86351235 0x1744196843c87df) (w 0x18b432881a9121e 0x33bc2c28b8d084a 0x87448889211246 0xfbc1fb817d0766)) (q (w 0x12dc035892b0dae 0x5f614886c10006 0x24aa10ec1950ba5 0x3174156432d8026) (w 0x1b5c1d9c70b055b 0xcb448789110d82 0x12dc0be833f0656 0xa4400983030062)))) (q (q (q (w 0x88a009c3010492 0x2902018c5b10796 0xfaa0bec1df0dda 0xb143a842238012) (w 0x2a241ea42498e9a 0x33cc3fd83d3058b 0x6742d88e5b056a 0x66c38443018522)) (q (w 0xf5462281e4865b 0x67472e8e5b03d6 0x72a212c1c50522 0x11cc27641cb81c6) (w 0x10ee4f887391512 0x10f60ce83cb14e9 0x1c0c39c809d1545 0xacc69f83090ff6))) (q (q (w 0xf5c26b4309896e 0x1ce44348aa309aa 0xf5e25b87fb1006 0x218440780fb0659) (w 0x90434f40fb90d6 0xcf42a18705013a 0x3ec56484d509ae 0x1df43b788111026)) (q (w 0xf5c15a82170336 0x158c06d80e30612 0x27625b8291087a 0x1e1c15984550569) (w 0x153c1ba837910ee 0x2745a6841b13ce 0x3ea04ec5630522 0xacc15a819b04d6)))))) (q (q (q (q (q (w 0x3ee148886b0f0e 0xfc448783551865 0x1ce44348aa31592 0x249425b87fb1006) (w 0x3ec0cd8c14842f 0x38c10b8e37056a 0x290414884b701b6 0x246c30f86f91436)) (q (w 0x1bb449286d90d82 0xf1c35985d2842f 0x135c39a8923032a 0x28d41aa8e37056a) (w 0x21dc437890f0f0e 0x85c5a689e70a9e 0x286c2b18291096e 0x1b0448d861f0df2))) (q (q (w 0x85e37689250db2 0x1122120c3f11865 0x372c619853f166a 0x9ae1aa81390e6a) (w 0x3844888181124a 0x187c37c851f099e 0x249436c86c11236 0xc2615481e10162)) (q (w 0xdec488818104d5 0x2c40f083090836 0x286c28f8563042e 0x133c48d861f0df2) (w 0x1bb414882a90d82 0x342210bc9250db2 0x13a426785970a42 0x17c2184c4190db2)))) (q (q (q (w 0x23c44a586770dee 0x1c3c232820d0892 0x38ec09f86b30e1a 0x24840c78cdf0e6a) (w 0x2c40f083550612 0x249436c82a90d82 0xfe45864309842e 0xfc4586433d8386)) (q (w 0xf5e2f885ef0376 0x193c10686770891 0x1cdc386870f0ca2 0x16d41eb86c10e6a) (w 0x1b6421e89230c26 0xfe625b8291124a 0x96c3fd80471681 0xfe418f88db0566))) (q (q (w 0x16d430986d907ae 0x12dc148843d1246 0x11ec2d44047924a 0x314c73483d78902) (w 0x174c32881b50012 0x1b426b83c70f12 0x36c07080e301f6 0x184c2da86f9008e)) (q (w 0x10f404e89231242 0x249436c82170612 0x5f43608717096e 0x290414882c30552) (w 0xaa431d40478dda 0x72c05e84251246 0x27605a84b70522 0x200c0f288690535))))) (q (q (q (q (w 0xcb415a81e903d6 0x20243e98e5506ea 0xc040e282910642 0x248403685a681f7) (w 0x156c2b185711436 0x27407d80db15de 0x12dc14881cb0dda 0x18ec491409d838a)) (q (w 0x10ec4508e7501f7 0x2904023809d07ee 0xaa40be86ed096e 0xb9c48b40479232) (w 0x5f624a8b72813b 0x11e48c80470139 0x22a445087d90589 0xa442d8819d0b8a))) (q (q (w 0x85e1db8e3883cb 0x1b5c360829b943a 0x11e02382c59256 0x1c2c3a784851739) (w 0x11e02389188613 0x11c196c2ed1229 0x211c4588b96808f 0x16c4437887313d6)) (q (w 0x25c44b98af71546 0xfdc20c84b712b2 0x25cc57b8d7687f3 0x397c03b44258832) (w 0x1d3c5ce86590ab6 0x246221dc3f70e16 0x29cc5644047808e 0x36b4629444f8176)))) (q (q (q (w 0x35f4141869088ab 0x16d43c485cf0856 0x116e30f86c10c86 0x10f4235c69b14f5) (w 0x11b630f8db2887b 0x10f60ce83cb0879 0x1e242e783531af9 0x106a238c64316ce)) (q (w 0x31fa239c57106f6 0x2aec1ad84778cde 0xae46da889688f3 0x124e3158db288ff) (w 0xe94557843f1719 0xf2c65a443f973a 0x6042fd826a892f 0x7141bd89251222))) (q (q (w 0x1be425b8aef0836 0x244c2b18597099e 0x2c4173891705e2 0x17ec17686c103c2) (w 0x1be42cb826a8933 0x60449285fb0d82 0x301c215869084d7 0x190c61d8d8b0f12)) (q (w 0x244413586011246 0x7841aa849901c2 0x1be429082ed0162 0x244c2cb84e9099e) (w 0xb9c48b829105e2 0x902135c5fb0d82 0x1ce44878aa306aa 0x38dc0ce87fb089e))))))) (q (q (q (q (q (q (w 0xbc448986ed096e 0x1b0417389170522 0x906023826b0bf6 0x2494120845b1245) (w 0x133c37c852105da 0x1b04178859709d2 0x3ea120c0470bf6 0xbb448982410c02)) (q (w 0xbb448a804705e2 0x1cc45dc8da48483 0x904162426b8e16 0x16fc26b42419232) (w 0x290430680fa858b 0xbb437c86ed1436 0x17ec360824105e2 0x249207dc919008e))) (q (q (w 0x180452042418db2 0x3ec02386ed0482 0xbc423889228483 0x1aac2fd86c105da) (w 0x90407d80470d5a 0x27b454f40479232 0xc7460340fb8842 0x287218ec3c50483)) (q (w 0x384239444f91b6 0xfac1a98d7e88b7 0x17342e7802b1afa 0x16d436486430c22) (w 0xc0e023830288e3 0x249a22dc29108b5 0x2ee43454473808e 0x126664586671b4a)))) (q (q (q (w 0xf861f081b30ba5 0x11220d9c1b31a35 0x1a2c386849b8cd2 0xd4c14184bf96ce) (w 0x173c2e683db1afa 0x248c36485b50c86 0x135e2fd89130c16 0xe24291c8db0789)) (q (w 0x12b411f84cb0cd6 0x24443af892100da 0xa1c0ef8a3b08b6 0x249448d84d70bf6) (w 0xe2618184730552 0x24941c484991255 0x1a421c4c3030bf6 0x301c1ed8449093e))) (q (q (w 0x271224cc5cd0e1a 0x236a265c95f0c16 0x1b2457f44d78cd6 0x30ec35984988a53) (w 0x126632186c916ce 0x248a295c6750be1 0x246c48984990c16 0x182c4ac452d8bf6)) (q (w 0x14b4181452f92e6 0x19ac345452d88e6 0x14bc46d8643180e 0x17ec2968345069e) (w 0x14b61c484730606 0x14b40ef83890431 0x17ec24c8c388433 0x14b417589628a5b))))) (q (q (q (q (w 0x8644d38975069e 0x8661c484730606 0x173c2e6834f0365 0x1b242da864308e2) (w 0x6ce2fd81f512c2 0x190c0d68d1b0b99 0x248c36485b502be 0x6cc49285fb099e)) (q (w 0x133c20c860f0c12 0x1a2c321892282bf 0x249414388db0cd6 0x183c30481b302be) (w 0x17ec26782190832 0xf520afc4730606 0x27ac3eb88b11d26 0x6742d888091016))) (q (q (w 0x126449141b38522 0x17f400185fb1236 0x8660af84730006 0xef448d8e331245) (w 0xc2fe85fb0432 0x172181c15f08e6 0x1fac1fe8a9f0ab6 0x15542a3876d1202)) (q (w 0x200c39c886909aa 0x2ec66382b30ff6 0xefc51d890f0522 0x1c5c25b84e9099e) (w 0x8641aa831f008e 0x57c23980030c0a 0x8641a789150606 0x11cc3018002808f)))) (q (q (q (w 0x2742023c15f008e 0x189c24c405d8d92 0x8662568e3082bf 0x10f2181c66b047d) (w 0x27ac60543898c1a 0x30ec60344718796 0x8946bf84be88e7 0x173c73185cd0456)) (q (w 0x266c36486430b6a 0x77c30586051332 0x11c48c42258bf6 0xce3258032808f) (w 0x1b7c1068afb0a55 0x12fe3b180468933 0x19ac106452b9242 0x192c359870f09f2))) (q (q (w 0x26a2297c7350a5b 0x3c6a298c6190c36 0x31fc56e82d50852 0x24aa214c6671b4a) (w 0x286c21485338ec6 0x11c1d58aa105e6 0x89c34544298a62 0x9ec04b45318c96)) (q (w 0x10a62148926812f 0x33c04780eb0821 0x2aec0c181d702a2 0x3ae214891a811f) (w 0x1a9c35181090a81 0x14d636089268853 0x19ac07e82510d15 0x3ae29a80ea84a3)))))) (q (q (q (q (q (w 0x14d63608a1d1255 0x1b0437c84bf1435 0x18bc48d453f8dba 0x14fe29a853f0a87) (w 0xbca2a5c1b31ca9 0x14fe02383ab0a7e 0x78449584771575 0x171445487870572)) (q (w 0x192c49286010b62 0x11de0ce831f0c72 0x11dc398870b1255 0x51a23bc6c11246) (w 0x150c37c41478c02 0x3ac23b45439436 0x12fc2a140eb8a7e 0x3ae36086dd01d6))) (q (q (w 0x11de02383ab05e5 0x1d8c4bd40eb81d6 0x150e1618a968a7f 0x11c1d580eb05e6) (w 0x11c1d582fa81d7 0x157633d8c7e8ab3 0x173a075c0eb0ab1 0x1ab45b38e630456)) (q (w 0x189432186c90d56 0x156431d80ea8457 0x148437c40eb9226 0x192c2ae45598dba) (w 0xa541498e8e8abb 0x157439845618d36 0xe244ea85738e16 0x12422ccc6c1096e)))) (q (q (q (w 0xfdc453884510d2 0x276c5c58e750062 0x124620c84b713aa 0x18642fd85990ae6) (w 0x106436085970ab2 0x11c3b184cf09d2 0x25ec2ae89768ae7 0x18642b9897507f2)) (q (w 0x13a426785590bf6 0x1b0407584190e2e 0xab44a743f98b2e 0x1b5c19f834d126e) (w 0xe244ea89870e16 0xab602386c1096e 0x13e21c4c6c10a5d 0x1acc3868a6f0936))) (q (q (w 0xe2636083890e66 0x126e3068a1d0921 0x181c21d817b129d 0x261c4e786d7069a) (w 0x12dc325849b13aa 0x126e15686c1008e 0x291c4ea860d0921 0xab436083890936)) (q (w 0x2aec676894e8713 0x27544c38937069a 0x96434d82b0869b 0x1df44358ba10f0e) (w 0x211424780e51baa 0x18340ce83cb113a 0x123e05a80bd096e 0x123c4ea86d70699))))) (q (q (q (q (w 0xab405d8047063e 0x124424d8dce869b 0xd341c485fb0c32 0xab625f86c1055a) (w 0xd360238b9f0a7d 0x123431c83f11601 0x95c347868b1af6 0x14c4187820d04a6)) (q (w 0x29b43338da50b5e 0x5c00c43898c32 0x714127854f00f2 0x25ac25b8975084a) (w 0x14fa00bc9730c1a 0x18341a680170712 0xfe4156897315ee 0x5e0758419008e))) (q (q (w 0xfdc00cc1f90841 0x1a3c492884904f6 0x128460d8671114e 0x192c224820d0b92) (w 0x1acc386870f0c72 0x156439a8a6f0e6e 0x1b0420c84e9099e 0x1e61e5860d0dba)) (q (w 0x39427685710131 0x87c018884510de 0x1e430c892507ee 0x183421e819d0796) (w 0xc616186c1096e 0x1acc3878c1b0419 0x14d4018892280f3 0x24ac23c81e08063)))) (q (q (q (w 0xfc46b389108133 0x75c33580cf011e 0x23e1ad8abb09d2 0x107c03e8059005d) (w 0xfdc133802f8842 0x15640f0808f124a 0x1c5c25b84e9099e 0xf2c30686c10832)) (q (w 0xbc6bb407d8132 0x1f430c892507ee 0x3946c1885f110a 0x227405d884510de) (w 0x12dc306843d0796 0xc4491831f0e2e 0x5e075801708ee 0x2452017c3891439))) (q (q (w 0x35fc6e04017802e 0x2d9c35987890b9e 0xc631286430d82 0x249c489863b002d) (w 0x1f63088c9a802f 0x11b2047c6010601 0x160c2d140998db2 0x58a10fc49d01d7)) (q (w 0x2b0427741638e1e 0x1cd40b18736849f 0x1a6c0fd41639576 0xf2c4f3841b10de) (w 0x65e0cb82b083f7 0x2be057853d0999 0x2eba133c0e30679 0x1b046cf42ad804a)))))))) (q (q (q (q (q (q (q (w 0xcf62c38df08603 0x9ca1a6c50d1cd5 0x1b0c68642738c4e 0xfe63008abc8713) (w 0x1692212c6d10b95 0x1b0c249443d8306 0xf8636883e088db 0x30f223bc6e71835)) (q (w 0x183473a448f8b1a 0x124e30c852c8923 0x53a0b1c6c902c5 0x1bb41f7414f853a) (w 0x9c60718270853b 0x39fa1f7c1c91bb1 0xe5c60b449b8c02 0x79630081e4893b))) (q (q (w 0x10021eac19d07a9 0x109406444018c3a 0x10962ff8dde8193 0x6ca266c3cb1cf9) (w 0x18cc0fb41b38c02 0x14b6171801683ef 0x35ea297c6c10131 0x2abc12b82531596)) (q (w 0x199c6d28521173e 0x14d6360861918be 0x246a29ec4e9099e 0x24ac360853d0132) (w 0xf2c306802e8a7b 0x24ac18386c11246 0x2abc50e402f8a7a 0x184c2da8c750cea)))) (q (q (q (w 0x5c0178912860f 0x1b0428f8cfa805f 0x112455783008a7b 0xe962c78589074a) (w 0x244432c8aa5162a 0x1ce45448e9b01a6 0x1b5c4358861101e 0x153c533890e8a7f)) (q (w 0x12dc29f84d48ab3 0x14fe3858559008e 0x163c2c4816b0891 0x15645a680e11222) (w 0x24422aec55b0e16 0x28dc2ae843f08a6 0x1b042ac853f1246 0x114e48d870b0dae))) (q (q (w 0x24942298a1b19f5 0x244c36087ff1236 0x114e00b802f1256 0x244449183a5087d) (w 0xe9636b86c10a7e 0x14fe25b88631d09 0xd8443a80e10749 0xfdc36b84b70876)) (q (w 0xe9649281c50c0e 0x394a21dc585087d 0x10ec488443f86d2 0xe94491843f1242) (w 0x7141fb86070a7e 0x1b0425b87ff124a 0x244c49586d7008e 0xbe00b802f08a6))))) (q (q (q (q (w 0x1ab41d2c6431a41 0x2482229c46d0d56 0x11c297855d8ec6 0x160e2bc85a28ae7) (w 0x160e2c1821f0891 0x10ba2ccc0e11222 0x20241f88a351612 0x5ac2cc82d110ea)) (q (w 0x248437c84ad0d56 0x248c30087631436 0x11c1b586c1096e 0x15cc3178925038a) (w 0x15ce00b802f0ffe 0x15cc3b18a1b1a45 0xbc02386c10c5e 0x15ce489891b002e))) (q (q (w 0x190c01882bd00f9 0x166e35987308b33 0xc431282bd0b9e 0x6f408d45a58c86) (w 0x1c1454c8e9314f6 0x7e208dc6970d26 0x125c0f686391cca 0x17bc06785af0376)) (q (w 0x2a7c3a483f10cb2 0x21ac3ec860d0832 0x3a1443088f50e72 0x78c54c45b3896e) (w 0x114424b85c90d36 0x107c02b877d0882 0x203c30683cb1412 0x219c452884710d6)))) (q (q (q (w 0x2abc39944419d0a 0x125c33586b30c72 0x6ec34d80cf0bea 0xfc427582d1059a) (w 0x18342b4856d0882 0xdac435880f04d2 0x218439c808b008e 0x2412220c4b71d0a)) (q (w 0x994137868f0962 0x11043a485b30cb2 0x2294134808b0236 0x219c407873911ea) (w 0x1834742886b10c2 0xdac36084b70796 0x46e30c86d9008e 0x133c08d85991245))) (q (q (w 0x14fa08dc4190d82 0x46c4928923038a 0x133c2d287ff0a56 0x15cc48984190d82) (w 0x4dc017c017005e 0x243c1d989108237 0xa4419f86d70656 0x12dc48a892b1242)) (q (w 0x46e08d80470d82 0x165c49586d70539 0x46e01786c10236 0x1cd439b870f0839) (w 0x1a3a20ecabb067f 0x49a220c49f0ce2 0xfac2e84127897e 0x46c093802e88a3)))))) (q (q (q (q (q (w 0xc8416282b4824f 0x21dc4378787146a 0x2a7c1f881f6858b 0x133c20d80db058a) (w 0xa440e580131236 0x1ab402d84b7008e 0x24842978925053a 0x11c1b586c11236)) (q (w 0x49c25f8a1b097e 0xbbc48a802f0236 0x17ec009405b805e 0x14842cb806a8237) (w 0x1b5c00986f90bfe 0x13a4267892b122a 0x1ae20c80470d82 0x46c017805b026e))) (q (q (w 0x46e797802f008e 0x49e17082750d21 0x1f3448782390839 0xa4419180db19b6) (w 0x24541ff8ac50116 0x218440787870e72 0x12dc74285ff10d6 0x4dc02381df0d82)) (q (w 0xc7c2198d3e8117 0x245449182910062 0x22c20c84b7099e 0x16c08d81370026) (w 0xbc1778047005e 0x252c599824a805f 0x1a2202dc1831a3e 0x51c1e386391ae2)))) (q (q (q (w 0x2a243eb83d48117 0x7de25685828237 0x179214eca3708a5 0xbc49342c58752) (w 0x8343598da2805f 0x9545578c3b16ce 0x39e443042e18d12 0x31142f2432190d6)) (q (w 0x28740d38c7e8647 0xea651581a78d9a 0x243a170c2e10431 0x14cc023417782ee) (w 0x157449543ff9242 0x5ac0ba811c8837 0x1b5c38580e11222 0x3bf208ec62f1456))) (q (q (w 0x71449244338dae 0x27f443b880f1626 0x10cc488832b0aca 0x133c2748535023a) (w 0x249208ec0470ffe 0x1564491891b099a 0x13a408e85211a16 0x476366870b099e)) (q (w 0x1744290866f171d 0xd1c15e86f91882 0x133c3218b670c4a 0x47436b86cd0e16) (w 0x244c1ff801709d2 0xeac1d482f8823b 0x4741ff8017008e 0xaf612b823a823b))))) (q (q (q (q (w 0x3843d7432b9b4a 0x47608e8920868f 0x16d4309867318e9 0x1c3c11781108753) (w 0xd644f9873717da 0x14b448b411194ce 0x946397825087ff 0x2bc443388a51815)) (q (w 0x3c2439b44338796 0x33e43868433024a 0x26448d8923121e 0x10ce05881110d82) (w 0x1a6c14b8ea504b1 0xfc46ba8258852f 0x6ec07e80cf0b5e 0x203c42382970596))) (q (q (w 0x1834578886b10ce 0x96633582390796 0x7e42588187012d 0xfcc2b680fb00a2) (w 0x10cc5578259024a 0xdac25b80e30ef6 0x183430c86d9008e 0x2cc05c89230796)) (q (w 0x1b0404c891b121e 0x13c204bc0b10222 0x21bc35982d116c2 0x12dc23887351012) (w 0xa643bd825881f7 0x14c14f4259896e 0x7ec3598250852f 0x96414b81250ada)))) (q (q (q (w 0x2cc04b80fb155e 0x243c30683cb0172 0xdac25b86191246 0x26448d86d9008e) (w 0x25e05881110d82 0x24442b880e116fd 0x1b0404c891b012e 0x444489804706d6)) (q (w 0x5ac0fb40978162 0x18bc36086f90d56 0x3841278e0a8167 0x2cc48840b98ae2) (w 0x133448d8a1b0172 0x71413882ff024a 0x248c48789250c02 0x24ac1b58913012e))) (q (q (w 0x2c425b811107fe 0x11c08e8597005e 0x181c5ba4097802e 0xa7448d40b3838a) (w 0x169205cc5b90d82 0x133c05c84190d82 0x25e04b8017023a 0x167c6c482530d1d)) (q (w 0x369433386191a16 0x2e638586c116de 0xfdc21f81231221 0x248c492860d038a) (w 0x245c29e891b0172 0x11c25b891305c6 0x249436083068173 0x24441b480e10166))))))) (q (q (q (q (q (q (w 0x244c48b891b0876 0x11b402386c1096e 0x25c17186d70172 0xe9a00bc11d002e) (w 0x5c4934097861e 0x203c4588bcc802f 0xeca059c87710e6 0x1b5c01781e10d82)) (q (w 0x2e649084bf1256 0x5c48a8341026d 0x2e44888565008e 0x116c48840b99242) (w 0x147c62f805b1256 0x16e48a81e10d82 0x1ae42cf8ab70891 0x1a3c0c181510d66))) (q (q (w 0x744335891101fa 0x192413a86d91a16 0x249422d841d04fa 0x24540f085ff00d6) (w 0xba448b805b1236 0x11c00985fb0d82 0x1ae01780b9002e 0x248c0b18643024d)) (q (w 0xba448b805b00d6 0x11c05c80130bf6 0xbc0f08017099e 0x4e493801705de) (w 0x5e009814b008d 0x258a017c8c712b9 0x16e61c89610bfa 0x16a035c6051249)))) (q (q (q (w 0x28ac53f8da51906 0x2e43b080168173 0xeac17d82f90006 0x2e600986ed008e) (w 0x2fd207dca2b1b85 0x18244b041119bce 0x442017c8c7005e 0x1c5c02d80fb0ec2)) (q (w 0xc2cb82c3008e 0x1e41d240fb8026 0x1b3437385b51b46 0x7d425682e080f3) (w 0x17ec07d864300f2 0xeac17c82fb0006 0x2e400986ed008e 0x17c4352873280f3))) (q (q (w 0x29fc16a864b0a62 0x1b9c3858da50cce 0x3ee2bc85a68173 0x446009876b008d) (w 0xce6d2803314fd 0x4761098adb0931 0x38941a081751299 0xcc4d1855b130a)) (q (w 0x1824385866716de 0x17ec4b889c5139a 0x11c03c876b0006 0x192434440338026) (w 0x1b7c60787570952 0x24ac385866716de 0x4c00185fb0066 0x4962fe89248067))))) (q (q (q (q (w 0xcc49180130006 0xce00980470ec2 0x1f411d81f114c9 0xcc00b86430d92) (w 0x4c023876100f2 0xa8c321827c802f 0x1e402383ab002e 0x320c4e640178066)) (q (w 0x11c3b080330222 0x320c4ed41118026 0x9d40b182a2824f 0x11c1d589ad0432) (w 0x5c08881270c06 0x4c00180790066 0x11c3b080331906 0x1dac49040178026))) (q (q (w 0x248a019c013008e 0x2eb41064111824a 0x269a092c6cd155e 0x273a093c6090bfa) (w 0x49e09389a50c06 0x1c2c5b781e711cd 0x1d8401980171256 0xc0888013008e)) (q (w 0x6ac21a40338026 0x5e03c80170066 0xce35986a50e69 0x29644938a190df1) (w 0x1ff44f5847e808f 0x68c4654079833a 0x382209bc1a10572 0x1314535414b8ffa)))) (q (q (q (w 0x9c26f416b8186 0x28120d0c3e7163a 0x79e365870b11d2 0xd5420e82790789) (w 0x7ee305814a83ef 0x1cd2127c2530419 0x11741f642518926 0x9c614982b284b3)) (q (w 0x2a72149c345180d 0x112214bc6d90c3e 0x351c22442999666 0x1b407d894b0b5a) (w 0x298214ec5971222 0x9bc0f7429f8d96 0x2a5434189f68547 0xb861f1844885ab))) (q (q (w 0x11ec1f68009162d 0x1924321868f1c22 0x10040e8827501fa 0x147430c86d904fa) (w 0x1b0420e866b1a16 0xd541288cde84fb 0x146c68542e38d82 0xc1e083844885ff)) (q (w 0x9f6171827d05e5 0x7da1b4c58f1c45 0x3020fbc41d0726 0x2ae2060c76f0f36) (w 0x2eca1d2c379037a 0x3a0c4e843b381c6 0x2b8474143e792ca 0x1cc44e28639033a)))))) (q (q (q (q (q (w 0x2c9444e43f3990a 0xae21ffc6cb00f2 0x358a200c89d0bd6 0x1b2403e443387da) (w 0x10d60e88d8880fb 0x22c471a80b707a9 0x202440587fd0fae 0x1504224443b8522)) (q (w 0x2e743a986af0cda 0x362221fca4b0e16 0xe861d086cb0e16 0x176c37744539316) (w 0x1ce46b788d909e6 0x32fa238c7fb0ffa 0xe2c71c86af1636 0x1b2c549831f06a6))) (q (q (w 0x1594070892508e2 0x19bc227447f9222 0x5d43a9444f8d96 0x292c23f8397089e) (w 0x287452e8752889f 0x292c36584490b12 0x246223fc39719ce 0x1b8c48b444f889e)) (q (w 0x124e1a9838b1c72 0x113c24bc6cb143a 0x1c2c6c48118889f 0x113c48c44998dc6) (w 0x12fe2408410889f 0x894067843512b5 0x13cc37783f10bf6 0x20344f88abf11ae)))) (q (q (q (w 0xd841548a0101c2 0x5d44a2855b1b4a 0x1c2c5b7826b1496 0x89622786cb0cce) (w 0x9ac11283a112f9 0x249c3b5844f1b4a 0xaa417b42258d96 0x1e6405b81ce85ef)) (q (w 0x93433188c10ee6 0x11d401a86950e92 0x23f40ab84f309de 0x3dc3fe87b1157e) (w 0x2024406880f01ea 0xdec0708a0102a6 0x1d7c49540358522 0x3d61128927016f))) (q (q (w 0x54e4ef87631339 0x54e0a9876b1809 0x249448880e108e1 0x2c424b8157997e) (w 0x1abc2ad842b09ca 0x19bc71c87530d1e 0xc7c36588db0716 0x2c40ab41cf86a6)) (q (w 0x10b42ad84e50926 0x38e40e787530d5e 0x236c1c58c070cde 0x1b2c18f8353068a) (w 0x13a429386cb143a 0x55e365826b0b2e 0x55a0e7c1c516a9 0x2dc07a892708fe))))) (q (q (q (q (w 0x3845728a00816f 0x5b401a415786f6 0x2dc49340358ac6 0xd741888de0816f) (w 0x130c64181e70b6e 0x11e47218499044b 0x2dc3b58918849b 0x38457288d284d7)) (q (w 0x9344c543a18522 0x13a44eb83f70742 0x254c4ce82a90d96 0x30fc3fe83e6849b) (w 0xe9c1f888090656 0xb0c14883a11402 0xd8436f8953133a 0x369418784531b4a))) (q (q (w 0x2862195c70b053e 0x1cd400b832b049a 0x165c36589530aca 0xc4c21f424d8e16) (w 0x1b2c0f38d89041a 0x292c0ba81210e16 0x9ac12681759526 0x2de07a80b702a6)) (q (w 0x361a07ac34f1229 0x238446b880f0e72 0x9ae305824d8dde 0x1dac05b8717075d) (w 0x156c2ce40b78ebe 0xebe71586ee8657 0x20205bc0b7124d 0x1b2c14d40818086)))) (q (q (q (w 0xbf41c5429b8dae 0x2da17ec6d7042e 0x89408c429b8536 0x390c6c486cb1b4a) (w 0x165c27482f308f2 0x896365870b0dae 0x16dc1ae83110d7d 0x4642618c8303ce)) (q (w 0x25c38586cb1b4a 0x2c63140979c86 0x46615d82a709ca 0x2cac09981310125) (w 0x1afc2db8e3d04fa 0x97425984c30232 0x2b7c58a868f0b22 0x320c502866f04ea))) (q (q (w 0x25c20e835b0692 0x89431882e9153a 0x1b5c525859709d2 0x1b2c39a86cb0e16) (w 0x89c34640938e16 0x18c417940978c96 0x11e41d382530d1e 0xc24187809706ba)) (q (w 0x19b4711847d0dae 0x1c2c36587350126 0x25a049c29b016e 0x384488413388fa) (w 0x32a467383ac844b 0x292c38586cb1b12 0xda2129c6d719da 0x94c05b427d8cda))))))))) (q (q (q (q (q (q (q (q (w 0x193c22440938126 0xaee385830c8537 0x1cc46618c6309b9 0xfdc0ab43098d96) (w 0x55e4b4893f12ba 0x243c491843b1c15 0xc3648881c51256 0xc461aa89251226)) (q (w 0x1f643c38c011c69 0x6740f281471152 0x7960e282910c02 0x6ec1f884d7019d) (w 0x38439c8d6f09e6 0x275401a89368693 0x18641a487fb1d06 0xc4448989110bb2))) (q (q (w 0x13a42b3831f06aa 0xd448743118522 0x244c186892b1222 0x55c3178440806b) (w 0x55e4b18449083a 0x55c49281e51245 0x18e4387870d180e 0xb8c6e58cdf0e6a)) (q (w 0x159c3658311006a 0xb9c4c3403589d2 0xd601a809c82af 0xd2186c62f1539) (w 0x1543ba40358c76 0x8541ba87df1786 0x7ac6fa83b3074a 0x180421d81e51572)))) (q (q (q (w 0xa440e28e5b1cba 0x18e45fd4055833a 0x200434584f9114a 0x236c1de82b10cd6) (w 0x94210ac619063e 0x183410a87370d96 0x249430c86d9008e 0x243c491819d00aa)) (q (w 0xeac37680171256 0x7da023c9130522 0x27436580470302 0x2dc48a863b006a) (w 0x2b4449540358126 0x2cbc4558b20808f 0x24e049804680ab 0x1bc41844035806a))) (q (q (w 0x24a0fbc6ab0d5e 0xd605b803505e2 0x321407f870d05c1 0x19a464382e08127) (w 0x8563218ca3193a 0x2c3416786990645 0x94e129891084a3 0x384212bc2570249)) (q (w 0x28145118c63057e 0x35ec24084110012 0x29b46d2821504ae 0x1e0c4928c430c32) (w 0x244c51584e901c2 0x1594365830d1236 0x24ac3ff86d704a6 0x246210ac0b7006a))))) (q (q (q (q (w 0x2b4c10a425385da 0xd210ac035016e 0xd605b821505de 0x33041df8dbf18c5) (w 0x1abc39887351ac6 0x112205bc6cb0d56 0x36fc4a584a91042 0x1ad41f942158b5a)) (q (w 0x23843c386cb07fe 0x226a12bc8d913d6 0x1ad431c84e5078e 0xc2618f87350e6e) (w 0x27ac03c80b104ae 0xd437786cb11b2 0x27244af89c50996 0x1cc212bc03512e2))) (q (q (w 0x3a0c35a869b1b3a 0x6744f586cb07fe 0x1b2c03c80b10612 0x1e1c491830993d6) (w 0x231c37788e111b2 0x95c48989270a32 0x8561df82148623 0x182c03cc07917b9)) (q (w 0x29ac05889271246 0xc4410a87350d6a 0x245412b86cb1226 0x175474384e484af) (w 0x236c60381548623 0xb842508155868a 0x1acc35a870d0622 0x248439b873106a6)))) (q (q (q (w 0xd436582570c86 0x31fc0998aa484af 0x2ae2099c66d0dc6 0x15dc5b74311999a) (w 0x95e12b82fa8647 0x2cba17dc7fd0611 0xd44904309838a 0x3841bd824c868b)) (q (w 0xeac521424d8ae2 0x244403681508693 0x3c842248151849a 0xd243058a5f0e1a) (w 0x248c1a787370c92 0xd1412b80351e26 0xb0c17c424d924e 0x69c48b42f9849a))) (q (q (w 0xbe477d83571256 0x69e493824d04ae 0x295c1a78efb1e55 0x69e4938257034e) (w 0x2612126c8db067d 0xe5c673425785ca 0x84c6a9820c85f3 0x190c359870f011a)) (q (w 0x1d5c3a9408d8c52 0x934525866f072a 0x335a109c92b0d96 0x3044212433f872a) (w 0xcfc4ea89ad13b6 0x8fc34785fb0c3a 0x11a425086710cca 0x1db447f88370426)))))) (q (q (q (q (q (w 0xa1c1d580350e2e 0x84e365824d0472 0x1bac30e81d1019d 0x16bc15384110d7e) (w 0xfb42e1800b0012 0xacc05884e5078e 0x1cc439a8639063e 0x1b2c222870d0986)) (q (w 0x12a434641d18416 0x8fc0e884490c92 0x22fc08c41d1850e 0x1afc153800d014e) (w 0x1b2c38684c30e62 0x2494212891a8233 0x4642248dc70c66 0x196433585b70dd6))) (q (q (w 0x1e1c4f58a8903a2 0x1bbc47088d911ae 0x82c14384e90522 0xb0c39d86cb049a) (w 0xb9448b89151246 0x444181891a8233 0x46449182870c12 0xd1410986cb049a)) (q (w 0x4660d382eb034e 0x1a3c2fd803502a1 0x93433882870942 0x84c17289170d96) (w 0x249c1a281a70232 0x208478384e6806b 0x234c09089108233 0x2384189880f041a)))) (q (q (q (w 0x1bbc26185771a82 0x28740f386090892 0x24ac491891b1496 0x54614886cb1232) (w 0x37944958a4b0ead 0x168a0a8c91502a2 0x15dc5ce41d18952 0x79c3718a7f0892)) (q (w 0x54449589171496 0x2c0628dfe82a3 0x11242618d41021e 0x3243658a4b0246) (w 0x24ac1ab81250416 0x8fc337892a818b 0xd5c0928275018a 0x2442062cefb02a2))) (q (q (w 0x245c1b082bb1c9a 0x4cc2c086090ea6 0x248c48d8a1d0cda 0x4ce36589151256) (w 0x97424580810829 0x48c3a981690326 0x128422384430b02 0x24ac1ab81250ce2)) (q (w 0x9d4338868f0c3a 0xd5c25084e9024a 0x64a040c1330192 0x9d414482291576) (w 0x379410f8485047e 0x1b2c04085191b7e 0x1b2c66084328103 0x31477d80808247))))) (q (q (q (q (w 0xd40d38345124e 0xa240318086806b 0x390c0668193001a 0x24a040c131095a) (w 0xd4043cc85011a 0x1a646ed4035834e 0x156c32c808d93c6 0x4ce05180cc818b)) (q (w 0x54628c84a50b45 0x295c31d86b316d1 0x69e3128643190a 0x37ba0f3c6cb18c1) (w 0x246c48a80e10522 0xc22109c51b053a 0x25b44c882fb115a 0x1bb452081c50426))) (q (q (w 0x8fe04e89188427 0x342c49282530425 0x84e11f851b0d96 0x1cd432486b50245) (w 0x85636582150e6e 0x84e01a82130689 0x1cd463186b51ac5 0x32e15f80cb0e6e)) (q (w 0xbca129c8b105a5 0x5e212ec3ab0586 0x1d041da8487012a 0x168c0b3801f004a) (w 0x1a14631892b053e 0x226435a84a11296 0x33fc08c84e709be 0x146c36581f70df2)))) (q (q (q (w 0x1e1c14f82b882f3 0x51c09188a90d6a 0xa760ce86390c92 0x20041e388a507f1) (w 0xc7c35a813709ba 0x2c414e87370e62 0x10940e081c702f2 0xbec41288ad165e)) (q (w 0x2a5c49289131236 0x146c3658d0b04ba 0x4de1098035068a 0x3aa0bcc6790d19) (w 0x121c04a40eb8942 0x168c0c9801f0383 0x3ac3428c63055a 0x139c26f84a11296))) (q (q (w 0x1b2c06540eb8232 0x32c1ab80ea8197 0x84c1d581370192 0x146c36581f70df2) (w 0x18c44918035068a 0x146c36581f70df2 0x28a2064c035068a 0x32e3128c850d56)) (q (w 0x1b2c170829b1a89 0xd1406580c881d7 0x32140fb40c9806a 0x3242fd8a290d56) (w 0xbca064c035068a 0x1abc36e81e7016e 0x324186851b0d56 0x2de01a83450d96))))))) (q (q (q (q (q (q (w 0x20414480630381 0x18e09884ad0326 0x1d4031821f0495 0x8cc6df8de50262) (w 0x1cc467f8d291986 0x28a435586af0e6a 0x2dc31a82ef05e2 0xd41a2851b0d96)) (q (w 0x1abc23640638192 0xd140648063195a 0x5c48e4035806a 0xaa41794035806a) (w 0x49203ac2c300c7 0x1b240d3408186ae 0x1f640e28804816f 0x57c14982188193))) (q (q (w 0x46656e8a7e8197 0x398a09bc0590545 0x295c3598353069e 0x8320afc643190a) (w 0x196421241a784f6 0x79e06d8e9c8383 0x2cbc3f5824718e1 0x11742e641f7884a)) (q (w 0x18244c8421388be 0x180c4b742199332 0xf1c5bc421f92ea 0x92e2618afc848f) (w 0x97621c8043085d 0x2a2459c82c90bcd 0x17e02f85e48513 0x4965578b7b0249)))) (q (q (q (w 0xa4e379861918bd 0xf2c679869d14f5 0x317a14dc19d0c1a 0x1b14186429d8a2a) (w 0x13042868500853f 0xa9e1df87368547 0x19a45c142ad8c92 0xb2635385008577)) (q (w 0x1352169c18f0b4d 0x152406042fb9536 0x3063ba884f1e6e 0x762181c9b91361) (w 0xcfe2f885ef009e 0x155c15985510e59 0x2e021a2c3370176 0x29d21a4c0bb198a))) (q (q (w 0x43a1a7c19b079a 0x5640558313025e 0xd6e256882086af 0x1cc43418d19123d) (w 0x8321aec70d0d82 0x140c3728e7b04c6 0x19f448f84471ab2 0x5740ad8a210d0e)) (q (w 0x169c01a810b02b2 0x1cc439a82330b46 0x2a3c48f415b8e1a 0x247a0adc03502b6) (w 0x1a9c2a081590a0a 0x1c3401a815b0d42 0x3420941598b4e 0xc4c1ab810f0a06))))) (q (q (q (q (w 0x576689841282b7 0x56c39a86a11ce5 0x104c23b820c82b7 0x35642808d1301e6) (w 0x1cdc350864b0d06 0x42409780330e6a 0x169c22384c7151e 0x1c3408381590b46)) (q (w 0x4be00b891e820f 0x5642d38193020e 0x98e2d184b11442 0x18e448981fb1089) (w 0xfc439b82e5083e 0x344c055835701e6 0x56c3728d590a02 0x131c54786090796))) (q (q (w 0x246c48f8923122a 0x5642d1848d088e 0x7846428a21002e 0x98c0c7870d14be) (w 0xb642f841fb8b4e 0xcc39b86830cfa 0x344c055835701e6 0x2a3c0ad86e51ab2)) (q (w 0x169c3868447098e 0x41e08381590b46 0x168c083835d1381 0x168c25681fb002e) (w 0xd6c01a89ae82b3 0x12b408381590b46 0xd448f41078b46 0x56e02782dc82b3)))) (q (q (q (w 0xb400780f11781 0x1cd436483e9036e 0xc5c189831900e6 0x1c34222810f0412) (w 0x832016c4c70dd2 0x30b2039c03917fe 0x104c03981b786a6 0x2ac08680ad0a16)) (q (w 0xb6032802d001a 0x6440c7806705ca 0x2a3c52f84470312 0x1434263870d0dd2) (w 0x1962ba81070a26 0xb2039c3530e6d 0x19c26386e9088e 0x2a3c66a870d14be))) (q (q (w 0x15d408385130a1a 0x9dc291402d85ca 0xb546af40678106 0x104c03389f50912) (w 0x3bc0b2850b0092 0x1ba4223810b071e 0xe41e24049898e 0x337c0848c070c96)) (q (w 0x2a3c024802d06aa 0x15d42d481070a26 0x4c52c402d80ca 0x15dc12140139382) (w 0xd4016891e8093 0x1962018500805b 0x30746288b47001d 0x14341a682151a56)))))) (q (q (q (q (q (w 0x19e48f802d0982 0x2472041c57b02d1 0x350a033c03500ce 0xd34075857b1c5e) (w 0x2b637484c10a1a 0x247a086c5fb02bd 0x19c48e802d015a 0xf2c5f24067806a)) (q (w 0x5960978066815b 0x1962bd851300c9 0x24520fdc2e7124d 0x1e6489892300f2) (w 0x7ec017806703c2 0x1e2104c2e505be 0xb9416f81fb005e 0x1194041844880f3))) (q (q (w 0x63c03c80b1027e 0xb4104835519be 0xb4224407982ca 0x1c2041ccdf0c9e) (w 0x31ec09d81390042 0x128c23d850b01de 0x1c3c041857b0b52 0x1cd432786510d6a)) (q (w 0xb41aa8cdf031e 0x8636481650dd2 0x1284321815514ad 0x654123408380f2) (w 0x1e1c18f82b91736 0x193c47088d90e6e 0x244c48d84491a66 0x7ec016808303c2)))) (q (q (q (w 0xb9403c82df0042 0x8616f891500ce 0x19e289857b18f9 0x8428982ad1665) (w 0x32e4224407982ca 0x8428980790107 0x1402010c02d02ca 0x1b84552402d8d72)) (q (w 0x3be0ce8b0280f3 0x28520aac57b19e1 0x15d408341658d42 0x82635082c883f7) (w 0x20e28981fb0105 0xfc21883bf1afd 0x102c2898b33094a 0x98e3558280848f))) (q (q (w 0x98c0b28a630e61 0x144c20582470c92 0x3ca041c083001e 0x1d4a041c0830012) (w 0x17ba123cf2d097e 0x98e36c85b50c26 0x9de796804f0475 0xa0636782e109b9)) (q (w 0xc2a0cbc335032d 0x1f540f742ad8c3a 0x278a164c26f00b2 0x1e2216ac4bd0ad2) (w 0x189436185d319ba 0x1f6321807c85b3 0x107a185c57d00f1 0x3a8a189cc6f07ea))))) (q (q (q (q (w 0x104c2854319816a 0x1fec08d8800866b 0xf5c208411b8522 0x1a6454285c286a7) (w 0x14021abce85063e 0x13721adc6db0a2a 0x15f41ad435d8da6 0xda628e84dc86b7)) (q (w 0x344a1c7c57b1a25 0x4746b943a58aea 0x187435987110e26 0x246a08ecb6f0cce) (w 0xcdc1a443a79a66 0x27ac51984d28693 0x1da44f043b3946a 0x103c15d43d7806a))) (q (q (w 0xf9e0e28b188577 0x9421f4c6251501 0x29521f9c1c507ee 0x103c5a143ff9b6e) (w 0x16c467944158dca 0x10b63698c568857 0x2d6c5ae8b5f0891 0x10b6262842c8867)) (q (w 0x5fa215c19d0855 0x1f6364807d058e 0x3b82163c5751ab1 0x71454644358812) (w 0xfe630085b107f2 0x3a0c1fc83cf0235 0x1a7400244398522 0x18bc68c40058d2e)))) (q (q (q (w 0x1b0402e443b8a2e 0x365c1a5826280bb 0x19341c2434b8b6a 0x19143148690887f) (w 0x140c4f88c588883 0x309c0f683f10fa2 0x113e3128ae283db 0x141a229c25f0419)) (q (w 0x24066445f98a2 0x33046318cde88e3 0x11d628884c109ba 0xd6a23bc3bb0b4d) (w 0xd6e35a8d350bd2 0x11e6361862518bd 0x1b6c23fc6c31a21 0x8cc22944818a2a))) (q (q (w 0x8ce18786910d1e 0x114e36b8b6b09f1 0xa5a243c51719f5 0x19ac57942978d8a) (w 0xd4a244c34306a2 0x16d413185f1009e 0x98e36c846d0c26 0x90635986bb0481)) (q (w 0x3232057c0af1609 0x236c2394353894e 0x14e435f446d84f2 0x29e05180a70a0a) (w 0x5fa15dc6e50575 0x352c20944738c8a 0x9dc208449398e6 0x2f4c63644119e5a)))))))) (q (q (q (q (q (q (w 0x12662218d64892f 0x1b8461282171859 0x12966e38c508947 0x1e2259c28b1c51) (w 0xaea03cc66d0b16 0x1b8461242bb8c22 0x132e1378c26897f 0x345467b80a3001d)) (q (w 0x11c6006847089af 0x29626e80a50a81 0x9221b4c6c506d1 0x135c62542498e16) (w 0x135e26085111986 0xfaa273c317049d 0x3a12012c02508c6 0x89c12744eb8efe))) (q (q (w 0x31e416e4227861e 0x18740e989f7019e 0x1d644dd41d38dce 0x13be3ad892a849f) (w 0x13c63ae875b132d 0x2b1a282c6d1192d 0x4bc48e4507898e 0x2314598899e8a47)) (q (w 0x12dc1a445278562 0x26dc00b89c08a57 0x22604484668a5b 0x14c623284631939) (w 0x1ca0aac19102a9 0x184c1a540738caa 0x4e36080128697 0xd2a29ac6c11a15)))) (q (q (q (w 0x1d8c1eb434b8bb2 0x41e2bb810687af 0x12229cc5191489 0x131c1d240498e22) (w 0xfa636183e8874b 0x10d21a9c62706a5 0x1b0418644358a26 0xab635582ac861b)) (q (w 0xf52113c2270465 0x190c03e42338522 0xece1e583b280fb 0x11d21eac6010855) (w 0x9dc123442b8d8a 0x9de30383f2848f 0xd3a064c6010191 0x180c4c4434f817a))) (q (q (w 0x5c25743f392fe 0x474202875688eb 0x16d413984751256 0x24aa257c0030bf6) (w 0x14f649484c78eb2 0x7c411d453f802e 0x17ec257853f17c6 0x9ca0f8c003095a)) (q (w 0x24a2044c6450112 0x60c488423b802e 0xf6c239427383c2 0x1124202892a88e7) (w 0x11d42da80030bf6 0x11cc3688088880b 0x7c4256840507b6 0x7c638883228113))))) (q (q (q (q (w 0x24aa002c0050691 0x22623a808903e2 0x14175c2eb1229 0x244c14386910c72) (w 0x343c492890f0c0a 0x8042bb84ad0bf6 0x14fc04484b70006 0x276a002c0171252)) (q (w 0xa1c10043238eb2 0x24ac6a88448880b 0xc2fd835308e7 0x101411d4005800a) (w 0x8ec3ac8913000a 0x16044800300d6 0x1600281110005 0x2464035cc8b17c5))) (q (q (w 0x24a43ac87671256 0x12b400185fb002e 0x3ccc56e4005800a 0x2262fd866703e2) (w 0x77450882db0ea1 0x7c388857703fa 0x12a41f580090892 0x26c0d486910942)) (q (w 0x7d4093827f0c8e 0x2262fd82070112 0x110414387671335 0x26e4ec84490952) (w 0xba103c1f5024e 0x74e33381d3048e 0x110414387671321 0x180c4d584490952)))) (q (q (q (w 0x7d40938207048f 0x29fc2c0857703a6 0x22400b84e9022a 0x74e2678003000a) (w 0x1400b82470005 0xc0fa81270136 0x86204dc005002e 0x2e545798c8b0ece)) (q (w 0x15dc04d86670822 0x17ec00b84e90b02 0x133c00180050112 0xbc15e8aec8137) (w 0x199c08e8b6f0ea6 0x5c1008928840f 0x22404d87530716 0x8062678003000a))) (q (q (w 0xb3450082051651 0x5c29387fb13e2 0x87c00783070522 0x7d40ca81ab035a) (w 0xc00283f3024e 0x24c43018938840b 0x1d9c51889548433 0x91e05d8017118a)) (q (w 0x8641238349133d 0xa4425b80170006 0x174c012813c8433 0x10a46a086b90052) (w 0x3502012c30f062e 0x1b4416080290d72 0x17ec0128219043e 0x11240e983f3024e)))))) (q (q (q (q (q (w 0xe2c04d82070cda 0xc54187831702f6 0x224100866f041a 0x960018005099e) (w 0xaac03880d10279 0x81410f800d0432 0xc3c01281ab035a 0xd841c5817b062e)) (q (w 0x74c1f9812703ea 0x19b43378aed041a 0x22404d82070402 0x960018005099e) (w 0xa627486ed006d 0x173433e8005099e 0x7d42fd81ad07d6 0x1a841038201024e))) (q (q (w 0x2240128b850d5a 0xc002809b099e 0x19fc0048c68806f 0xce42e783eb003e) (w 0x2e1435086ad006e 0x7d40e985fb004a 0x22404d8207024e 0x19bc0028003099e)) (q (w 0x12a401440038402 0x14267809b0006 0xba001c4751256 0x12842244025850e) (w 0x3407483348053 0x2f440f4402f8dd2 0x540088cf2806f 0x396c55981eb0236)))) (q (q (q (w 0x6742d88291038a 0x1b842be8d128023 0x1c60618d3c802b 0x112404dc57b1721) (w 0x5ee3178d1c827b 0x3a120aec15d0411 0xea420841ab896e 0x74e34c84d8835b)) (q (w 0x16b20f4c7711319 0x11ac53a41f58306 0x203c54489ee8403 0x126a102c8e111ae) (w 0xf4c08d4207838a 0x87e33384528433 0x91e38885890ea1 0x135425c84bb0205))) (q (q (w 0x11645cc42bd89b6 0xb6e1e584db1d0a 0x195a183c7691251 0x4ea11ac23508ca) (w 0x2c7c166430f89ce 0x16a218ac9f10e72 0xa140d343178aee 0x576353815c834f)) (q (w 0x228a142c1891b7d 0x36e219ac20d15da 0x12a4220433987e2 0x203c3ec80368753) (w 0x16045ac4037837a 0xfce05d8cbe837b 0x345a202c58102d1 0x186c03544118176))))) (q (q (q (q (w 0x1a43ed406b895a 0x18f4737819904da 0x3cc42d1406993d6 0xe941c784488333) (w 0xe3e0e283ae84db 0x2b321d7c50d16bd 0x1d6c4904429802e 0x1a941738c528883)) (q (w 0x187c20680990812 0x26636d851f05e2 0xa4471a821907a9 0x209c01382d88433) (w 0x147431783dd09c6 0x1aa4351831c804f 0x1a4412f8244863b 0x1502122c3b90d16))) (q (q (w 0x163414740ab8156 0xee61de848884bf 0x1a2a1a5c6670695 0x9141e243d59c76) (w 0x4431c8265063e 0x24ac30081e51cba 0x244c14b8db1124a 0x18bc173891705e2)) (q (w 0x33ec1158ad6848b 0x8ae36182a908fe 0xd4c1f483bd0481 0x91c17c844907b6) (w 0x2bba120c6d7072e 0x90448880e10aca 0x24ac1a58925038a 0x24a41a4890f0eb6)))) (w 0x145c48f8523096e 0xa4448984cf0456 0xcb449182e7122e 0x115c91b05e2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(2,1013420425197838421),(3,220453289377796),(8,314468205850280745918492221481),(9,139104664338552),(10,9408852906269715611783),(11,16979255381),(12,812149117375320899519030788137),(14,7969952820925856006277),(16,139103321989303),(18,8412616123651780976745),(19,616563358906180017919574311080),(20,123709689569484),(22,9076820523440800456902),(23,569519521387309359252769267859),(24,9335174023512558469308),(25,16980402364),(26,2072663),(27,130870057143776410199203876),(28,106115691372716),(29,140202632265839),(35,17047224417),(36,1148541614736023735),(42,255046176679795866753950859272),(45,1035953269896061033),(46,139104663568484),(47,2109625644049759195789689912344598),(49,105565331456053),(50,9076811512392852299977),(51,1013428127551529120),(52,8458074321168365905515481684746257),(53,1148544913673625793),(54,106113677393950),(56,1098997070629675155),(57,139101979812013),(58,105564391006261),(59,108202919607636518030991401),(60,140204712845519),(62,76473081517828225705246889),(63,12101532538946816909380),(64,16980025518),(65,5132006767728730303081102806540434),(66,557139212270719285252192338054),(67,139103590588585),(68,77077322990138862961893481),(69,3969848465594639959279380343780892915039281188),(70,886468435344661454830715985993),(71,314467903544966805623409025044),(72,15237573608719084118071),(73,1139536614101991593),(75,1139541561568633005),(76,9187519003930767466689),(77,123709555400911),(78,16711688246),(79,869299194304995488),(80,7121262956101197283358),(82,5071206582755552506971799168393350),(83,4990076945549871644891738849583251),(85,9224371956382669398163),(86,107598382910852910686052425),(87,2832537685717955782889244512186651633551384731),(89,103669226418631032005124134),(91,139104932896936),(92,1148557008771539127),(95,2535558723118196651330077731618838),(96,309513120224685469469543284740),(98,886468440104457354753797185609),(100,130879428305966674848686121),(101,1139536614907257025),(103,1071984270166769830),(105,13208364209366676987945),(111,12617964804669790478343),(114,99135754523020228232028167),(117,9335083945472965648590),(119,31133566403654605366173704),(122,139101174472756),(124,2535516627715661643373835234746399),(125,1013430327178428575),(126,9076843046387410395302),(127,139103590449321),(128,9408965512753544028359),(129,27203967239142594794635270),(131,1148557008301678808),(134,9335151505513146286185),(136,126459139006569),(138,140202632208556),(139,12953509940),(140,9408911461860494532791),(141,93393320049403090404974596),(142,140203236507817),(143,1013432526336262303),(144,140202632143007),(145,76472970778817538450620616),(146,139100369043621),(147,1035953272043544681),(149,16912425057),(150,703187724824897537175839735820),(151,16980295765),(153,810733704968315012),(155,89464347903048400192700433),(158,1013429777423065292),(160,9408960997607634886813),(163,13134568225872583925796),(165,126034501659974902867107860),(167,77078356052838589461323934),(168,1013431976244912329),(169,139654621298785),(170,8302007728900203356305),(171,1121521664493649974),(172,2072790),(173,74356280566225577106915463),(174,609140554521360683072675758280),(175,9335151507164829851816),(177,139103590269085),(178,16980566252),(180,123709957988512),(181,1139529467276009619),(183,16912425025),(185,9187523510829667704929),(186,140204712829087),(187,85768417058849),(188,76775497444674020832575662),(189,1121530462735098057),(190,99135754568056224505733137),(191,1099008066954502340),(194,1148524020469325969),(203,11363757328498919055401),(204,1013431976580546766),(208,8560320698775210991749),(211,12483698833),(213,12544240881519320178708),(214,9408961000908049268936),(217,93997782959226897801060393),(219,16980123821),(222,1148541614534811808),(223,140204713083085),(224,13208945173718608044105),(229,3800421137435417001991),(230,1144000075648213020),(231,1022569908321486752808014635049),(232,123709958062285),(233,15827752322189144653844),(240,98966516178965),(242,3984960646211910934569),(243,1787976884513071108),(244,1135044003617046582),(246,2475676756727030871907466699316289960468070408),(248,140203236532443),(250,1013428677374107805),(251,7261414630130764430353781572075593),(252,109960826789897),(253,1139534415481471191),(256,257522056684620191652699734036),(257,1062973220607885481),(258,113945095885355379520225302),(259,33249260523575288963399721),(260,1103503968993730758),(264,123153691680853),(265,9003056068993060839629),(266,76472970819351584565690561),(267,1148557009710751933),(268,31133566480215799031472148),(269,11437373174605322559519),(270,9003056068993060732965),(271,9408961001457939103841),(273,954875284611965063),(274,86867257516055),(275,127557309030589),(276,1139544858761240750),(277,9187347798417530855496),(281,886454532439467932373360123908),(282,138554371768461),(285,8322211925),(286,139104999612590),(287,16710631478),(289,1148555358832697527),(290,75263491489315705106243637),(291,1148553159608090783),(292,1148557009711169758),(293,1148538315798208669),(294,139104597057710),(295,1144030861974249556),(296,257522661221262924919569956886),(297,108505778175259344835493919),(299,1008912430745255990),(300,1026935627428962436),(302,8560262142083443753095),(303,9408965514402341593247),(305,75264413961647174977241248),(307,26297162171439285639913479),(308,1396163717401862163),(309,299612018352387029025778114582),(310,74357239914028594649202823),(312,1387141674538803220),(313,8301845569618615451669),(315,31133049917338539434254358),(318,1148557009912193183),(320,8449590689239293116622),(322,1013427027637182623),(324,1022571721747150195295640870967),(327,9408965514402811355295),(329,140204444541144),(331,136904701550793),(332,8302016736649146867872),(333,30528992889953937791459348),(334,9408961008055076266199),(335,136905708183753),(337,9076811516241478590662),(339,139104060186785),(341,123709957578897),(342,1139548709937578153),(343,1139542110183596189),(347,128150748948012475185659933),(349,127008962699471),(350,102762089251001896586608646),(354,59485062437019035182344139724971720708),(355,9076811514592278274198),(356,2109551357672841624852033526038545),(361,1013431976446140573),(362,12618144960200965808201),(364,75264081897717705106325636),(365,6896289166698645400124815182970884),(368,1031444175731146949),(369,9335174024610794676321),(373,12953395252),(378,1148553159809269919),(379,136351657033781),(380,140201625657503),(381,102770058275970783923052564),(382,1148557009912078527),(383,1121530463137833173),(384,1148557009912176828),(385,1135030265627795540),(386,140204511649982),(387,16912228417),(388,108202661339699891323461673),(389,1148557009174143191),(390,1139547611432919241),(391,57733144659601960666898572),(392,4464580474287509905446),(393,886464203882927368394676707396),(394,15237402456538739040278),(395,1148541614736146592),(396,1787975784867209222),(397,9076897086833086128283),(398,74053827750395782869803165),(400,103064763508823717417771046),(401,1144040757578899558),(404,977349846669787201),(405,12987512183940916576288),(406,16711688244),(408,8301904131263285936158),(410,631423173033954123608812273836),(412,9408852905719623761991),(413,37782068178780599597047837),(414,1148538315932745878),(415,609138438975003871658447847592),(416,28412966877254317213392927),(417,106115557081245),(418,37783433354946639397535773),(419,16783410208714565355270796705995677725),(420,4612068869479248314397),(422,1139534415213011077),(423,25692699261630871540932613),(425,125907840344240),(427,59157542458123093588501104699806031892),(429,42374233867021091497122782124558704840),(430,972894631594852533),(433,15033409601),(434,1783461190794838047),(435,85770296336469),(436,1121513419298119876),(447,4021840609816753848364),(448,1135043454063018049),(449,77077212197062438848536726),(450,1062977069167222960),(452,136904701681880),(453,140200686117036),(455,36574064795469738422902806),(460,17046675521),(462,17047224445),(464,28412966809700322802835487),(466,9076811514592278274183),(467,206721608785961),(468,1031448023484727465),(470,1148540514352070815),(471,1013430327111753888),(472,12885942397),(473,126034354072506568654004260),(476,76170886965428710440149149),(490,71939646349049290038681748),(491,139644487000129),(495,9076870067985173766183),(496,8560320698774204096645),(499,11437445226701668032534),(500,1121522216464916676),(503,108210298305266000844955695),(505,11363577188362450542621),(508,31133566412668951580811305),(511,4464580470439084851220),(512,69292256797301140698157940413340917796),(514,140202833731744),(520,11363757346091440709661),(522,8523409190731657134287),(525,17047486529),(526,139104596902045),(530,13208364209366677250121),(532,69825498636373),(533,626472923923357118407934222493),(534,972894630655205523),(537,123709555400864),(538,1040455223410761924),(540,255046176163273525740431646761),(541,139104932782281),(542,8302003224201131188381),(543,1044947826982125741),(544,15033426045),(550,1139536613699035293),(551,136904567349461),(552,584377824689800799288105926788),(554,40878608940755437874414784485063458950),(557,4685864854622742945823),(559,609132393755537921765214331030),(566,139103590424753),(568,98966516703367),(569,8560271147083675074686),(571,1013431976446140607),(572,140204444524760),(575,136905708314840),(576,136904567431383),(579,1148554810553458889),(583,1148557007630278815),(584,107598198429891477224464425),(585,5172623584951930333818784113606856),(587,886458763716739102561779728391),(588,1144037465621373086),(590,9408947485158948462749),(593,1148557008100319425),(594,626467785877956803690145308848),(601,869299194304897169),(607,1148539965200146604),(611,17046675577),(613,255046176052570540550318596104),(614,31133566511758590756855849),(619,136904097587413),(623,118761551593620),(629,7221379650771543236784768674201620),(631,17046675553),(632,123158188253309),(636,9187550532977523703905),(641,999917878962077846),(642,1044961022799421613),(643,76473634987712128990503090),(644,1013428127551529110),(657,16980295892),(660,1139538264443338916),(661,4612077878327770497053),(662,1139547059529613432),(663,1139547610426384585),(664,1121523316177870989),(665,17046446145),(666,139104932913368),(667,126035018123768025208995866),(668,9003024534998502449353),(670,17047715961),(673,16711606324),(677,257522661737839316826474324009),(686,15033425985),(688,7261360160767892008836136314413060),(717,139104597410019),(744,1062977070777794724),(758,131404995559591),(761,118761551470739),(889,140204444655847),(923,16980476092),(924,3383639),(937,140203706269886),(955,11363649242107861958661),(956,213858904293420),(957,222652312633348),(958,224851335888900),(960,113945243463828613737652292),(963,3547445),(981,3514653),(1004,3547433),(1008,128452426897000134244352014),(1009,222105241501740),(1011,126941269622481847775969294),(1022,3416373),(1027,107598124629397786098835497),(1031,3547447),(1038,38083524784862568542208030),(1040,1139531116745236680),(1059,3481929),(1060,3514697),(1063,217709342736460),(1065,1945622115810689074),(1076,3514709),(1080,9408852906269715611798),(1096,3514721),(1102,126034354072493372836585513),(1103,1148541615004664012),(1106,3481957),(1111,3449191),(1112,3481959),(1125,762589200042650530362150666244),(1127,762589200042650530363560067078),(1128,15385071003414905503780),(1133,139101174472878),(1138,1071984270032773325),(1139,140202833862860),(1142,3416445),(1143,9002984002601855000597),(1144,869298093920936096),(1148,3137895),(1241,1067469668241670228),(1244,1135023662853529684),(1249,26296165952668867930267652),(1265,12618036868861838114889),(1268,6383316631413488566420),(1269,3416421),(1270,2810185),(1274,113260906021007),(1276,140203706269907),(1279,1396149973036736534),(1280,11437373172956055117855),(1281,140204713124076),(1282,140204713017557),(1283,1531274456680013844),(1287,7969952822025367494789),(1291,13208364209916567396422),(1292,119305065365576),(1293,119305065463880),(1296,123709958062281),(1299,1139547611433074904),(1300,1121531562716569813),(1303,2941271),(1304,26296534923593984560586772),(1306,3416405),(1311,8523368657784919367830),(1312,8053588008),(1316,9408852905719019782279),(1317,140204712829133),(1318,1396146124410445839),(1319,972894631259349140),(1321,123709555286176),(1323,16980418748),(1325,3320765255823988736044),(1327,139104999710901),(1334,140204444541154),(1335,16980222140),(1336,2793781),(1341,257522057164249056065618214932),(1345,138544975421525),(1348,3383655),(1349,2941285),(1351,1139534415481462938),(1352,1531270607113969684),(1354,16980476083),(1355,16710549556),(1360,1121530463204991192),(1363,13208413748962578186278),(1366,886458763938104537795170590758),(1367,139100905971886),(1369,1387141674270367780),(1371,9224371956382669463709),(1372,1396149973036736550),(1375,3514711),(1380,12544222866021097578525),(1382,16912474209),(1383,136905640370273),(1384,12885942369),(1387,17047715937),(1388,16711491636),(1390,130857454665901),(1393,136904768676053),(1395,9408974512256620175567),(1397,130857454641328),(1399,28412966863738020437475350),(1415,1148552611127369911),(1416,56829324605287432133439569433671221335),(1417,11437373174605322436639),(1425,1031443076219117701),(1427,75566940623001156706558099),(1431,13208332683068834390054),(1433,1013428677173125280),(1436,124825649627337670324174870),(1439,23576857594774246954082331),(1442,9076811514592278274246),(1443,972895730301067411),(1444,9408965501208202059959),(1445,74357239909522245437104278),(1447,1148555359033942175),(1453,1013428677844263072),(1454,123709555318944),(1458,1035937873579024425),(1463,140204511650014),(1464,8302021240249378193558),(1467,108202919607636519171989542),(1470,1148553160883183793),(1476,9261364533069014925476),(1478,9408947485157673500831),(1480,123709958062287),(1481,140202833805519),(1484,3136320334185749331972),(1485,15384967400829514850324),(1491,1148557008100319422),(1492,1148540514956067020),(1496,108202698242201285109932073),(1521,1148545463832150192),(1527,1139516820744863892),(1531,140203236507838),(1532,1148544913740849353),(1539,12953534641),(1543,1148557009711014095),(1548,1819489987478298665),(1550,7969961829224622252167),(1554,1148553159809441964),(1560,1148544912331448513),(1562,12987449133546267705376),(1563,8523368657784785150088),(1564,1035953266741813289),(1569,1148554809681100897),(1572,1121530462063993028),(1573,136903627808916),(1574,139101979713693),(1576,981902929958609095),(1583,1148554810553598168),(1585,1067478469435760772),(1586,7424248318089640411994315257593902),(1591,13208337187768711651407),(1595,1076486768202145926),(1601,17114833125),(1602,16980590821),(1604,14020088505352483135548),(1605,140203236270257),(1607,4990042280206309504225034221305990),(1615,9076770979996407218326),(1616,1148557009576534173),(1617,1121527164602982497),(1618,12654934865557425012774),(1619,125908511531209),(1622,1031448024021876937),(1623,1035925232349929606),(1624,15200585535083281694728),(1625,1062977070509400240),(1630,1148541614467653792),(1631,1387141674270367764),(1632,1098997070630109317),(1633,1121515068766961797),(1640,123709958054089),(1641,972894630990553221),(1643,1148548761964372158),(1644,140202833731774),(1647,139104060186781),(1649,1139548161054351517),(1650,1148548761964232863),(1652,1139534415213011092),(1657,257522057164172478927826354196),(1658,9076770979996205965462),(1661,1148554810553467081),(1662,36875853429412795251048468),(1664,9408960992110882447510),(1665,140202632405182),(1667,15385134050509878386741),(1669,136905574113496),(1671,1013431975909269661),(1674,1121518367436087431),(1676,1139547610493419735),(1678,1121530463204942039),(1683,1139541011276013700),(1685,1139528917520589001),(1686,1148541613997555871),(1687,8560262141533687939208),(1689,206716306792489),(1690,1130525566757953671),(1692,1148541614534877392),(1696,1148541614736162970),(1702,140204712960188),(1704,1148545462221480112),(1706,9150634525732254580777),(1707,4990042282019735149658621567631494),(1708,9076798003793396162710),(1709,70126147096801536703266948),(1710,1044961020786090148),(1711,7932955736241568268438),(1712,36573843348953219870400532),(1713,1139529467276443844),(1718,586853704731496090487578239174),(1720,591805464962424588981524570308),(1727,139101979844796),(1740,31133566520765789206003734),(1741,107598235323386772274618404),(1744,1148557008301646014),(1747,1121530463137833175),(1749,206716307038249),(1751,1013427027637182621),(1752,1148554809748136137),(1754,16979435581),(1756,9408852905719624155286),(1758,1013427028107010208),(1763,1139538264174731440),(1765,139101979811997),(1766,9408915952815201378438),(1767,1148557009912430780),(1768,1148555360644874430),(1778,123709958037705),(1782,12618036865013211799574),(1792,123709957972128),(1793,1139534415213011140),(1801,129757941997617),(1802,119311306784854),(1803,136903760986196),(1805,27203967239144242988359686),(1808,6247229764068414440926157362839558),(1814,11438129849720592064565),(1819,11363734836890000859156),(1825,864795044384989340),(1827,1783478785128718412),(1830,36573843357957120254713887),(1834,11437445230550093045801),(1835,1148555360645005502),(1837,89767428043307229095829545),(1840,1148555359906750654),(1848,31131795439656287464644612),(1857,11363649245956354228265),(1861,1531292598890307652),(1871,108211478896886720403791879),(1878,1148557008301383839),(1887,12544240884268099321933),(1895,869299194304921649),(1898,15053106165233746616398),(1906,93091014645392451370721300),(1922,11363487112520941248532),(1923,139104127500494),(1930,106111328813108),(1944,123709689569486),(1945,15101280465),(1946,9408695262138332397718),(1947,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc35686af004d 0x248c1158a19123a 0xbc419682a90dda 0x91448e422b9236) (w 0x22b411942419236 0x396c37e8d07017a 0x12dc49485b10432 0x247c29189251256)) (q (w 0x133c36d86d90dae 0x99656786f8848b 0x196418f8ecf040d 0xd8408d8e571d06) (w 0x180410c854b017a 0x9944958293124a 0xa4412286f90d46 0x244c31782e7122e))) (q (q (w 0x81e120891b05e2 0x2074390803710a5 0xb3c08d80e11d06 0x6cc2a5863d017a) (w 0x16c430081e50432 0xa4425b819d038a 0x14ec11a813a8367 0x310c1dc84730d16)) (q (w 0x24943338c311916 0xa441a4890f0366 0xbc4489862f0756 0x245c49584b70b72) (w 0x148c494875b05ce 0x133c1038517123e 0xcb448d822b0482 0x246c50d8a528277)))) (q (q (q (w 0x4ee09d86ed1242 0x2bba0d9c6390689 0x3842b28925038a 0x6044908911043e) (w 0xa441a4890f031e 0x24741788913096e 0x11ca0c0c62f1b62 0x7942c38639070a)) (q (w 0x1a8c49189250ea2 0x145c243847f0526 0x81e317892b0dae 0x247c29181811251) (w 0x18bc4958db1040e 0x243a0c0c2f11226 0x11040c78cb30366 0x1bf4148862f0367))) (q (q (w 0xeec17389170302 0x81e09d891b0786 0x79430087270021 0x1ab435780271246) (w 0x247414b829f124a 0x60448982a9040e 0xf0c1dd82e7122e 0x9e09d891b05e2)) (q (w 0x9c103c0351251 0x247437e81b2804f 0x247c21d8ae31252 0x245c1488181004e) (w 0x18bc17383c30776 0x9e196813b1236 0x1f8209dc579156d 0x293432e81c907de))))) (q (q (q (q (w 0x101c217418186f2 0x13c02084308367 0x8662be8114809f 0x8ae201857b0915) (w 0x2a9a120c0210a79 0x27540a5c14b115a 0x91602d89db12d2 0xb720a5c14b13a5)) (q (w 0x91429c81bb0d52 0x1ba41f884fd09f6 0x144c69c8240848b 0xa0c21f4241895a) (w 0x2474002891e84cb 0x247c001824e800b 0xa7e1208004849f 0x742ca8c31082d))) (q (q (w 0xa7c28c8151050a 0x242568443088a 0x3364224401d8482 0x8429e83910092) (w 0x24a200ec01d0483 0x15d4668424f849e 0x18e43ac8244853f 0xeec6af85ed0d1a)) (q (w 0x28c48a8b470786 0x32b400786a90162 0x14e42be84df06ba 0x54459983d9183a) (w 0x176428984ad0982 0x16b41e1868c848b 0x754027867908c2 0x292422184ad1abe)))) (q (q (q (w 0x144c60e86bd01e2 0x301c3268178809f 0x5e61c38039071a 0x12b40788a49009e) (w 0x110c0bc404f8886 0x16c0a5896682f3 0x137c05882450bb2 0x109c31c86bf0daa)) (q (w 0x2bac34687150b6e 0x32bc2f6820b06a6 0xfc4222802103b6 0x24546af81bb168e) (w 0x144c438817905be 0xa9407484ad0992 0x1ba42ec804f001e 0x21c4191405b85ca))) (q (q (w 0x13c4ec800f0992 0x13e28980210c36 0x864010832313b1 0x357a0a5c04f04ca) (w 0x2d1c35e800f0082 0x52c2048a3f186e 0x12b402782650072 0x3a400740398a26)) (q (w 0xe602d803901e2 0x26d2020c519149d 0x4ca027c9bf0006 0x146d7804105be) (w 0x76c12d8b0e80b7 0xb946188f350a72 0x33423882a5098a 0xa142ca839105be)))))) (q (q (q (q (q (w 0x146d781510082 0x110c222803900b6 0x246c013801d0482 0xe601a89bc803b) (w 0x1122020c51503f5 0x1d744dd405b87ca 0x52e25585ac81d3 0x10020a8c2e71231)) (q (w 0x8020bcc19d0ffa 0x24a20edc29b0d32 0x74c40342018eba 0xadc15c88a51006) (w 0x155c0ce83370176 0x199c3598e6083a7 0x3474291420b94da 0x167c08c42418d82))) (q (q (w 0x199c359874d0e9e 0x186436c829314da 0x54412089290732 0x186449086d91452) (w 0x145468c82008233 0x46608c891682a3 0x33e06781f315d5 0xb9c0f9c7691231)) (q (w 0x14ca120c119122e 0x6740ed40b98172 0x4620edc3cb0c1a 0x245c17389190172) (w 0x2e612089290c32 0xc1a08cc3eb05b1 0x14c409a4241802e 0x2440cb87e2826b)))) (q (q (q (w 0x22a44508787006e 0x67430682911b36 0x2463608aa0806f 0x916148819d19e5) (w 0x32fa12dc6c51891 0xbc40f94285865e 0x14d401a8e148537 0x2474376829b1252)) (q (w 0xa9417f8920854b 0x2442152c91d0d8a 0x4742ad85850682 0xbbc48a89190732) (w 0xbc448f82a50172 0x148c494411d9242 0x47615284cf023a 0x133c291829b1251))) (q (q (w 0xa7208ec11d054a 0x1d74490892b0de6 0xa6e08e86210ed2 0x1574048c5150121) (w 0x188408e829b1252 0x161c0678448854b 0x199c621807909ee 0x248429a82a51256)) (q (w 0x188414d89290122 0x77c3768a41023a 0x33e79885ac8123 0x74c487818f0865) (w 0x245448d89230796 0x248417680990712 0x248204cc0911226 0x33a04cc0990a2a))))) (q (q (q (q (w 0xc741c9833f0cd2 0xee422d89110276 0x1a8c35286a7031e 0xa4c685890f1256) (w 0x290448f81d30c32 0x2e416186d90dda 0x16e404887170756 0x26419680270796)) (q (w 0x2bc09c411d9242 0x116c48886f50772 0xdc2d78a6d1256 0x2d40f0877b031e) (w 0x76c1a782670162 0x186417689150522 0x133c38b82c30db2 0x2e404889130b72))) (q (q (w 0x47450d891f096e 0xde49080990dda 0xd0c06881350231 0x1154335800d0012) (w 0x116c48880af04c6 0x12dc1a4890f031e 0x24426787170586 0x1b6430985b50d86)) (q (w 0xa4420c81ad1256 0x247c17680b9122a 0x248401b80271246 0x28a448e40378132) (w 0xdc30c80999242 0x369c29140378db2 0x852057c6c1099e 0x26448e86130a36)))) (q (q (q (w 0x24a4490852f015e 0xbfa01bc6d9006e 0x29b41cc40998d8a 0x24a401b89190b6a) (w 0x2b7411a830e815f 0x12a457585a10d12 0x1acc224874f0e9a 0x29b43338ae703e2)) (q (w 0xbca068c6190db2 0x2e41618d0b0d8e 0x24441a3890e8233 0x89c2ad858501a2) (w 0x1d3c3a684a906c2 0x2b9c0f886b30892 0x247c4958a6d0cce 0x46428a8a1b0eba))) (q (q (w 0x2e436c86ed0c32 0x26448e89190122 0x248c49480371242 0x1b046d34037815e) (w 0x248401b80990a46 0x2663398cd6806f 0xd449481ad09dd 0x2be01b84e90832)) (q (w 0xd4494875b006d 0x18e4468880881a3 0x199c3458e2d0b5e 0x24ac645821f14da) (w 0x183448c803701a2 0x2bc4918915033a 0xbb430c80911226 0x29b456b40af9232))))))) (q (q (q (q (q (q (w 0xdc04885b5016e 0xeec1ea838a816f 0x24ac10586671916 0x78417189290eb6) (w 0x2dc49181db0162 0x24417689151226 0x186448c8ae3123a 0x9c01b80af123e)) (q (w 0x1da401b40af9232 0x8f417940b7815e 0x24a4651870b0cea 0x24405c82c31246) (w 0x2dc05783ab006e 0x34601b80af0a66 0x4660578763006d 0x148c05780790a65))) (q (q (w 0x47605b8929006e 0x170c2d781730101 0x244489860d13d6 0x34448e83cb006e) (w 0x24a430c89151236 0x2ea46214135816e 0x47408c892b0602 0x2dc4948523006e)) (q (w 0x24ac19582488233 0x153c3478763091a 0x243c0bb866b04f6 0x241408c8359155e) (w 0x4d4422888f02fa 0x183436080af0db2 0xf2c01b80911226 0x245448d80d1123a)))) (q (q (q (w 0x34605b89290c32 0x1b04335859b09f1 0x373c29941198c32 0x34431c8119155e) (w 0x24a401b80af122a 0xeac1618063016e 0xde04880b9015e 0xd43768e150a69)) (q (w 0xde05b8929006e 0x2dc4944091852e 0x14d428b8522815f 0xde01b8091015e) (w 0x3342048c18d0295 0xd6c3a940af8afa 0x15f428a86d70ea2 0x824080815c816f))) (q (q (w 0x24a205cc57d0d46 0x13c44cf40d1873a 0x46636d8b448203 0xdc28a80b90539) (w 0xeac52040b98dae 0x14542d3411d8dda 0x4e60d18cf2826b 0x386c15e413b87a6)) (q (w 0x5762bb85a68297 0x6620b9c5130b59 0x5de0fd857d00f2 0x124a0ccc58d05e9) (w 0x24520d1c4470b0e 0x1a8c5c441ad8542 0x826160891483b7 0x2452066c2a90199))))) (q (q (q (q (w 0x1b1c48a420b857e 0x87e3668914842b 0x2452113c6d31229 0xaa41af42358da2) (w 0x6be0d78914847b 0x24520dac2a90369 0x123c48a4263955e 0xa5e62689148527)) (q (w 0x245214dc5f31229 0x2fbc48a429d941e 0xa9652f89148543 0x390a15bc2a91ab5) (w 0x53c48a42bf8552 0x78615481e0829f 0x2452160c3e11229 0x20448a4125824a))) (q (q (w 0x4ce15481328103 0x245216cc35d1229 0x141448a42dd885a 0x9ce154827285bf) (w 0x1dda154c2a908e1 0x26d2171c3d31522 0x1f8a176c9b7006e 0x1e84073837306ee)) (q (w 0x1742003c0070ef6 0x39e322869108ba 0xbbe28684c10501 0x3792179c5770555) (w 0x1d644d082f58afa 0x267c1ec8369133a 0x7217fc4c11a56 0xc3e17389270832)))) (q (q (q (w 0x278218ec38113bd 0xbfc695876105ea 0xc3c17f8767061e 0xbfc1b482f5063a) (w 0xc3c2608d2b07b2 0x11242ba8a2085ff 0x130437480650a26 0x34ac29e42ff85fe)) (q (w 0x13041b4892705ea 0x29422442f587b2 0x1aac66081330a12 0xbd426085130d42) (w 0x3cc163845e814b 0x1122136c51304da 0x102c289850916e2 0xb1c27f8de4858f))) (q (q (w 0x1a84660800f058f 0xbfc260851304da 0x2946ac430f85ea 0x28c28484490aea) (w 0xbd4289800d0536 0xc3c2bf8de4801b 0xb1a006c00d014b 0x144c669800f05ea)) (q (w 0x10f2163c00d0186 0x30c163826d095a 0xbd417f84c1001a 0x15d40558d58801b) (w 0x1a8c03280a50892 0xbd400684e10d42 0x80a006c4c10a26 0x60c7004065850e)))))) (q (q (q (q (q (w 0xb2c34d8bb0814b 0x238446b880f1512 0x142426480828157 0x5ea041c513082a) (w 0x161c3a640c3842a 0x36620bdc6e10e22 0x295a070c0e10aca 0x6b4136418381ea)) (q (w 0x380a0d6c6b10d7a 0x3439b834d1a4e 0xbdc10f82288407 0x8405088db078a) (w 0x27a114c9210dda 0x95c01080a111b6 0xde448c89290452 0xd8411c836f06fa))) (q (q (w 0x2860e280aa813f 0x2a241b0803b00ed 0x4fa01dc8d70142 0x28d417d40a186a2) (w 0x52455c40ab8ffa 0x70c06e82ce827f 0xa4409f82ce81bb 0x23cc64484d4827f)) (q (w 0x526401878710d2 0x17320e1c2870751 0x8a61ed86450c4e 0x3320e9c3cb03a5) (w 0x137c35c84c50342 0x189c1ee86cf09ba 0x18469784488343 0x130c15b800f0452)))) (q (q (q (w 0x137459180710d72 0x68431383dd0d9e 0x112424f81b280c3 0x18416e800e8343) (w 0x129c12e41b387ba 0x1ae414e41a18342 0x6840d942298582 0x189c030822907ba)) (q (w 0xf7403082d88343 0x4aa030c1a10986 0x4ae030850f02b2 0x24820d0c4c30891) (w 0x4ae03085190256 0x1742026c04d02b5 0x27020adc647035e 0x3fc0af41af806a))) (q (q (w 0x1840958a1881ff 0x922030c4cf0832 0xe9420941b38dae 0x46636d85150232) (w 0x462114c75d0475 0xaf208cc037088e 0xabc39b42398632 0xb8a12bc30b1b42)) (q (w 0x39540c1425d817a 0x190c407817f124a 0x1bbc49188e10d92 0x246c1bd860f0796) (w 0xa620bfc3c7122e 0x19e28981fb00ce 0x9b649580af02b1 0x19414384a51ad9))))) (q (q (q (q (w 0x144c0fd800d0c66 0x3142032c0cb095a 0xa6628981fb14de 0x2c05181b90411) (w 0x1424115804501e6 0x35b422481ad0cf6 0xa6439b864b0c92 0x244c2a580f5043e)) (q (w 0x249c491811100ca 0x176421d84ad0196 0x7ec006891d0586 0x1b41bd81890a26) (w 0x9b42cb815900ce 0x32cc1e08d7e808b 0x112430d84350c92 0x62402289250106))) (q (q (w 0x56428981fb00ce 0x4cc28140458586 0xb4c2d184e108f6 0x15ec1a684c10a1a) (w 0x1963658035123e 0x19e16186ed05ed 0x18e416d8cdf03c1 0x19403c85228107)) (q (w 0x2b424b80828147 0x20e14885b104ba 0xaf42a3855514b5 0x1de43de81a50002) (w 0xfcc1ff83250666 0x23843c3890f03c2 0x637788d9146a 0x6040418923089a)))) (q (q (q (w 0x1e1c40784690522 0x23644f58a3511c2 0x77c46e88d71512 0x1bbc051892b00ce) (w 0x11448d8065123a 0xb2c04f80008107 0x17d433b81bb02c6 0x248c2da86170bde)) (q (w 0x11a414887170b2e 0x77c37788e1101e 0x7841ab83f28003 0x5a204fc3cb121e) (w 0x103c000809f031e 0x24ac04189250dca 0x28d44f580670146 0x1bbc47088d90f0e))) (q (q (w 0x15ec48e80451236 0x2492000c0650a46 0x182430189230576 0x11448d85230002) (w 0xf2c077400180ca 0x29040fc84811246 0xdc28a892502aa 0x246c291891d124e)) (q (w 0x403280450756 0x11240128dc68003 0x130428681fb0502 0x196022891a804b) (w 0x249449181c300f9 0x244c3048603008a 0xe2033c0650c1e 0x244c0338025010e)))))))) (q (q (q (q (q (q (q (w 0x4022860f0c12 0x244a012c0650bf6 0x183439889d7055a 0x274463180730bfe) (w 0x2b8c0fd80eb0892 0x1b2c701834d0a1a 0x46449340678bf6 0x11400080250892)) (q (w 0x1ce2fd82871b8e 0x17602e8d1d13a1 0x17430680731225 0x17601280650bf6) (w 0x1c346e3805b07d5 0x190c398846d01fe 0x19c2fd805d0d92 0x1140008065004a))) (q (q (w 0x14b4049815e80b7 0xbc4086405d8026 0x4e00985fb00ba 0x9402d82f1035d) (w 0x244c306803880bb 0x9402d801300ba 0x1122009c00100ca 0xa9c2d640258002)) (q (w 0x10479880250c92 0x40ac89270a2a 0xe60f0891c804b 0x372c39b831f197e) (w 0x1bbc47087870c92 0x249202dc0250026 0x2b435088f101fa 0xcc39a8683041a)))) (q (q (q (w 0xd5468781090c72 0x248c04f818f19be 0x2a3c38681b7190a 0x11448d84490aea) (w 0x28d447087870002 0x4c37788d913d6 0x16c48e812f004a 0x961d780ce8027)) (q (w 0x247c10183bf0a1a 0x60008013006a 0x562009c2eb1225 0x247400080f50406) (w 0x16e00082ea8067 0x176000832d124d 0x1cdc152870d1e0d 0x2d2a032c00101ea))) (q (q (w 0x1a3c0798637081e 0x19c400580090312 0x6e40b484a1180e 0x494321822f0af6) (w 0x11416180b10542 0x1aac07a8737065a 0x4152870f0d6a 0x13aa005c06500b6)) (q (w 0x244478a892302fe 0x2c52b81690312 0x28d44f580650af6 0xb0c30786ef11b2) (w 0x16c48980450e2e 0x1cdc31c803300ba 0x11448d800101ea 0x1da000c033025e))))) (q (q (q (q (w 0xe7c6af400b87ee 0x246a019c0f103aa 0x176408886030256 0x16e2ff80ac808b) (w 0x260a02ec54f121d 0x1964c289810006 0x19e0ef83ab00e9 0x244a039cad91225)) (q (w 0x18c44894075850e 0x2f4544823280ef 0x12440478e5b1142 0x20e1298b2e80fb) (w 0x1b7c5fc84090059 0x21e1418236805b 0x2472047c38b0789 0x27e46dc40938006))) (q (q (w 0x247c2be8bf6813f 0x34b2051c91d0006 0x18cc48940ad8312 0x33e28c8b328197) (w 0x6ca075c6e10345 0x132401740ef8d82 0x3ce3708198805f 0x73a053c0a9014d)) (q (w 0x2f409d40a98c0e 0x20e1fb808281eb 0x8ea008c6010021 0x17fc05f40f981f2) (w 0x244a05fc3cb0476 0x18a448940fd84fe 0x42630e891281ff 0x244a086c2e91225)))) (q (q (q (w 0x9d4489411185ca 0x4ae0d48912824b 0x762097c1fd1225 0x77c0da413b83be) (w 0x57e0ef828c82ab 0x18a0b1c1df05ed 0x11448e406383be 0x2cbc5458d9a808b)) (q (w 0x66c2b041698b62 0x3f4095812e82ff 0x17e409d81088303 0x2dbc33386b30bde) (w 0x265421d89908277 0x338a0ccc027133e 0xdc49241a38e1a 0x3f4092820c834b))) (q (q (w 0x54603b8150824b 0x17420d4c5150135 0x1a420d6c64507c6 0x12a4322807501fe) (w 0x8b40118154835f 0x12a432285d508ce 0x6ce52584488047 0x6b20dacc8f193d)) (q (w 0x18c03b41ad8c4a 0x2a5401941b99a32 0x11841548593083a 0x358c2708cf507da) (w 0x1b6c00480f11a2a 0x346431286c50982 0x31c00740099042 0x6d2019cc4b02d6)))))) (q (q (q (q (q (w 0x10c64f40c78982 0x329406f403f807e 0x5ae1fb8607038e 0xb120dac32704e1) (w 0x1c7c67e82951ce2 0x51c26a863d0a8a 0x200c54488a510d2 0xf441e987fb1002)) (q (w 0x18040ce8a7b0572 0x51e11d84b70b62 0x6fa0e1c6e1042d 0x19bc0bd41bf843e) (w 0x6fc13181c78892 0x70c53741cf80f2 0x161c25141d59232 0x1e448c81d50892))) (q (q (w 0x24843b58035123e 0x75649087651252 0x247a0ecc17b0891 0x75449541df840e) (w 0x2ab20eac9210ebe 0x2a24470880f038a 0x285c49141fd91ae 0x27fc06a850b07e2)) (q (w 0x235c4078a89122e 0x247c49286ef11c2 0x119a103c127006a 0x35841e384491e66) (w 0x43c18f8231151e 0x192c12b873703c2 0x454756839b005e 0x19646d08361040e)))) (q (q (q (w 0x2043538c83024e 0x1b84124830b0cde 0x15f4668870b16de 0xd448f81d500f2) (w 0x1d844954207923a 0x1a32103c2070413 0x25e33c809702be 0x1a243468d550249)) (q (w 0x86010891682bf 0x82015c02b02a9 0x81c48c40218002 0x2520aac1d50042) (w 0xa6c0c9800f007e 0x19e413082bf04aa 0x15fc098870f02be 0x2d7423181650e62))) (q (q (w 0x318c12c8a4b03a2 0x80c04d82e10246 0x33a426086cb0dda 0x7ec701834d001a) (w 0xd448f81550a1a 0x2814104403f83aa 0xfc20a82e118c6 0xd3400681fb0982)) (q (w 0x247c0aa850d1c06 0x8448c81d5006a 0x3f4348402183aa 0x5ba01ac0ff0c8e) (w 0x355a01fc9190042 0x56370857d002a 0x1e1c44e88ef0571 0x2560ce88b5115a))))) (q (q (q (q (w 0xce204dc0211251 0x48e1c7803b01aa 0x194c0d883e503b5 0x1d4c241801482ab) (w 0x15f4260850d0546 0x125c1898b9882bf 0x341c4078a891092 0x238446c88d711be)) (q (w 0x1bbc1e585b101ea 0x249448b89230522 0x112c0d780f5923a 0x1d4437d87110892) (w 0x336401f857d0dc2 0x24c48f416583aa 0x5960ea81650127 0x6bc02788e7097d))) (q (q (w 0x59409386030112 0x49e48d803f03aa 0x10c50b81811245 0x3734340865907e2) (w 0x15f4687817b067a 0x248c31c805a8087 0x128433680350d1a 0x35448780430892)) (q (w 0x27ac54482cd0822 0x236446b880f0f0e 0xc4437781bb11c2 0x247449289170522) (w 0x2241b0809b00ea 0x75401f81270716 0x1c641e58780806b 0x3d449186ef0e36)))) (q (q (q (w 0xd422581af123a 0x49c1c580890136 0x252201ac1d5007e 0x247c03280031c9a) (w 0x246a021c1d50b2e 0xe5c0448043006a 0x75409383610716 0x1bb40b14035807e)) (q (w 0x1d4438884488087 0x16e370857d19b2 0x1b843a886b50245 0x7542be87530cb2) (w 0xd2044c36100cb 0x4c01f40358086 0x35404f4035806a 0x7f416883f10cb2))) (q (q (w 0x203c2be81c50076 0x27e492804391c2 0x2d9437780651249 0x1941b0809e80cb) (w 0xd45b289170dde 0xd60ea809303aa 0x1b84286847702bd 0xd401f81d50afa)) (q (w 0x8f41078e2080cb 0xcc4125810b063e 0x2ce45008269044a 0x246c1fb84250512) (w 0x1ce474f82910e76 0xfc03a80211512 0x23843c3880f11ae 0x1d4c32c81a11a82))))))) (q (q (q (q (q (q (w 0x75466c84490aee 0xfdc48d409f924a 0x1d4c32c8b3901eb 0x156c07a84f28217) (w 0x1bbc46b87390216 0x12a40568225124a 0x247c3778917013e 0x75401f803500ca)) (q (w 0x1160228924813f 0x27e01a84cf013e 0x1bbc470880f1c59 0x11401f8065123e) (w 0x4c01a84cf013e 0x2c48d4035807e 0x1614112400b924a 0x7141fb82050076))) (q (q (w 0x754492891b074e 0x247c01a891716ca 0x2bac014403580ca 0x7c4084807517c6) (w 0x12c6dc40298cce 0x27e436f813b0bf2 0x15f45b786b30cce 0x12a4326868c8077)) (q (w 0xd2025c449008b 0xea032c1d50146 0xeec2d58525081e 0x12c1ca84a10b02) (w 0x1bb4032838b0506 0x199c0ea81f1007e 0x58c105403b806a 0x139426e85a1078a)))) (q (q (q (w 0x301c254868d08c2 0x1a8c35a87130892 0x7c45fb83050132 0x1012025c0290cce) (w 0xa0c02284490776 0x199c01d804b0716 0x754376803503e2 0xfc0888035807e)) (q (w 0x3c40268db88077 0x1a446aa8155001e 0x1ad435b82190c9a 0x1b8c2be8b49005e) (w 0xe4466c84490952 0x1bb401d80930092 0xbe0ea803f006a 0x45439c8a890189))) (q (q (w 0x13c69988d716fa 0xa0c5b28219123e 0x1b8c00e802f00ea 0xbe0ea803f006a) (w 0x1acc35183e30045 0x19346aa86908047 0x1b8c1218c250046 0x336422484a9022e)) (q (w 0x2492027c0490722 0x23632c8065811a 0x1d3c57580231aa9 0x2a24027855b011a) (w 0x2d9469988d70e72 0x57c48f801d0076 0x33642248117005e 0xe4437186ed0092))))) (q (q (q (q (w 0x8e0ea803f006a 0x156c39c8a8900c9 0x34cc08a865911ae 0x1d41418b7d16ca) (w 0xbc0af891f0046 0xd41c886e3003a 0x2c42011c1d5007e 0xcd446b81d70e72)) (q (w 0x247c64580450dde 0x15f435986b50d6e 0xc14587860f0ab6 0x8c333802917ee) (w 0xe440248cd90892 0xfc0ea8035003a 0xa6263809a8047 0xbe010824f03a9))) (q (q (w 0xa201acb5b0891 0x2d6c01240238046 0x3ec08f40258a1a 0x8c65e80928077) (w 0x227c2d5404983aa 0x146406784ad062e 0x8c0ea8049009f 0x5cc6de802e8093)) (q (w 0x12401181d5095a 0x9941dd805a805f 0x14065857d097e 0x75401f802f0046) (w 0x11242bb8de4805f 0x35443478d7107b2 0x12b403580cb00ea 0x754017800d0a32)))) (q (q (q (w 0x58a017c023007e 0xbc0118419003a 0xa401f81d50dda 0x4e01f8013005f) (w 0x7546d580890085 0xb448b89250c0a 0x106400e85130afa 0xfc00981d50046)) (q (w 0xa401181d5000a 0x75400e8916800b 0x76011803f0832 0x296c59f85490a6d) (w 0x1a7422584f507fa 0x11241bb83730d2e 0x156c2bb82d1059e 0x37944078069157e))) (q (q (w 0x178c45a88ad1166 0x16c40e286590cda 0x1d3a016c0611246 0x112429c86af0d6a) (w 0xeec66c87530aee 0x1b44878905005a 0x6440c78227124a 0x89401085971252)) (q (w 0x1840098c39003a 0x624017800d123e 0xfc0118005009e 0xfc0ea806b03aa) (w 0x1402002c0290046 0x1d4c35a8d3518ee 0x1122006c6e10ea2 0xdfa009ccd9048e)))))) (q (q (q (q (q (w 0x191c228401d8392 0x1e40df81d88043 0xa62af814a8047 0xdb41b283191195) (w 0x1e40df8ba8805b 0x1bc043402f974e 0x14c081403f8c8e 0x12614881968087)) (q (w 0x2472027c1cf1a99 0x10c211405380ba 0x6741d94043883e 0x186109844880b7) (w 0x280c07785871e0d 0x1dc68c406580f2 0x11242db80a680d3 0x33d46958ca700d7))) (q (q (w 0x4cc15480cd018e 0xac2e640758982 0xae64286b30a52 0x10ec28880090065) (w 0xce3128d188013 0x14446258cc300e9 0x1b0436d80370982 0x24a4043c91d00eb)) (q (w 0x1894321802a8113 0x194299402b8d82 0x2363b489271252 0x33a401281310405) (w 0x26614f81188127 0x11242548d3901d1 0x26c428a81a90132 0x27e04c8f308137)))) (q (q (q (w 0x67416483711255 0x246c4918911120a 0x24418f85ad02ce 0x17ec53784a903ea) (w 0x10451380690892 0x248424085150352 0x23436d843b00ca 0x29e04689208147)) (q (w 0x11242548d390731 0x24a428a81a90132 0x1aa051c0a70146 0x31c67a8ca707b2) (w 0x1b141548133019a 0x96c2888c4b1986 0x1ae36d80370982 0x226035809b0111))) (q (q (w 0x83433c81a70089 0x1cc415f80970e1e 0x112432484a914de 0x19436080370352) (w 0x24841d589290082 0x168c5c8809e8083 0x732022c5150afa 0x248402280410aae)) (q (w 0x145403489288083 0x24f204bc0411242 0x25c022855702a2 0x23404489210082) (w 0x4f2020c9270146 0x3aa044c1d103f6 0x12b4254844903e2 0x6e2046cd391726))))) (q (q (q (q (w 0x26ca004c9930012 0x260431c82ed03ca 0x241738cdf0856 0x1a421d80410e2e) (w 0x24ca004cd190c4a 0x2492004c00900d6 0x25e01b809d00fa 0x2448c809b9246)) (q (w 0x1c5c0cc80690e76 0x346431284e90082 0x24742a789208013 0x26004811300d6) (w 0x274a034c2e70201 0x27e4c689d907f2 0x271c4e283f91309 0x327c1f8809f0eb6))) (q (q (w 0xfb403b849901da 0x11fc013841915c6 0xf1c00780690202 0x330c362806b00e2) (w 0x1b6c01b84c104b6 0x2402083030e76 0x1a61088928801f 0x1a3a007c009001e)) (q (w 0x112423e84850dee 0x93413c8dcb0346 0x17470b40718d82 0x246449084e900e2) (w 0x26e202ec00f0082 0x1744908a830a22 0x26c48e400f801e 0x135c004830280bb)))) (q (q (q (w 0x244948211001e 0x6dc015809a8013 0x66448c8e17023a 0x2402084e90e2e) (w 0x2403483028013 0x42004c00f09ae 0x2472007c1e51b6a 0x1ac02940119506)) (q (w 0x1b0448c892b1942 0x16c4122402b8082 0xb8448b85fb1246 0xf1c05882e70df2) (w 0x1b1408e85870b16 0x135c12d85111896 0x249448c80111256 0x1b6c01b80410056))) (q (q (w 0x2649389210012 0x462ba857b05dd 0x272015c3671239 0xac49440018002) (w 0x16b40c7806b0002 0x6a404c84490952 0x246400489270a2a 0x1bc05040018082)) (q (w 0x1062c58d028013 0x4628680110111 0x125c2f283f51731 0x2b241e683c90d32) (w 0x22b4401886909b6 0xa4405583f31012 0x7409f40538176 0x136c22b822101ee))))))))) (q (q (q (q (q (q (q (w 0x1eac434812d0252 0x2ac40181491012 0xcdc0b680bb0822 0xfec1fa8028803b) (w 0x5f4211859d0792 0x203451a88471122 0x16430388091016 0x1a014c171092a)) (q (w 0x1e1c0f580490336 0x35c2ce88950fb2 0x39541f380dd029a 0x16424a81710052) (w 0x1e14881c50c0e 0xa618f8053121d 0x1d2029c3cf0271 0x249c4e980698856))) (q (q (w 0x24ac007892880df 0x6942778a4100de 0x2472007c9270c4a 0x694491892b00fa) (w 0x9c520800f00df 0x249a007c9270c4a 0x1d6c0f4406980d2 0x1894173898f00d2)) (q (w 0x2472034c00f124e 0x1a40ab892b012e 0x9c5208625001e 0xd54018400f924e) (w 0x249401380310052 0x714566891d006e 0xdc492892b0c0e 0x9c0378ae3004e)))) (q (q (q (w 0x4007809d15c6 0x1aa007c9271482 0x964908025031e 0x1894012805d1255) (w 0x120404d4025804e 0x2b8c4958921123a 0x249c013800f004a 0x6ca007c9191482)) (q (w 0x14c08d402580f2 0x245c71b85b10522 0x312c05889251246 0x2b8c23f82e70bf6) (w 0x290436d80370a22 0x1a42014c927004e 0x191c359871100c2 0x3cc17c825f0506))) (q (q (w 0x2ea2018c6c30c4a 0x70c17e8dd10602 0x23a029c0790e16 0xc7c0ca83c71aba) (w 0x28d405582b509b6 0x50c61a405d8ffa 0x12cc1a1866f0d1e 0x39541f38361029a)) (q (w 0x1861458809111e 0x62c145803f011d 0xd0c02081c6807f 0xa2c073803f076e) (w 0xc7c004808e807f 0x2c401f81951566 0x62c03087fd00ba 0x1c48789050516))))) (q (q (q (q (w 0x245c4888291003a 0x16e431282e70062 0xdc492802709d2 0x1e48e80531252) (w 0x22a445680c90139 0x1c491849100b6 0xa4492891d0c0e 0x3c52080370002)) (q (w 0x32000c927004e 0x14542be81350776 0x44908007806e 0x3402000c00f124e) (w 0x2462004c04105ae 0x120420d40018002 0x14545138200801b 0x1dc49587631242))) (q (q (w 0x24c043400f8db6 0x14cc000401d899e 0x248400e82008053 0x249c000892b0052) (w 0xe4772890e803b 0x2440c680348053 0x248428a81190052 0x1e1c09b89050ec6)) (q (w 0x247424888a90fb2 0x248c303819d003a 0x3c492891b1256 0x44938037001a) (w 0x24a400a8362801b 0x1dc03180250012 0x13042888ae301d6 0xc1a004c3ab006e)))) (q (q (q (w 0x634482400f80ca 0xcbc0e982c9121e 0x24a41b08167033a 0x4d449185fb00ee) (w 0x120405c8177016e 0x3c49085150afa 0x3448d8009123a 0x342000c9270002)) (q (w 0x420c80270876 0xc1c48c4009924e 0x9c00480af1242 0x249c00084190876) (w 0xe8c05280128003 0x71412840098dc6 0x2a4658400d8522 0x125402c83f70c0e))) (q (q (w 0x77411185d0801f 0x3fc0c0812b0c8e 0xa1453881aa8027 0x39c01040158476) (w 0x134c16a8102803b 0xfdc25b83210166 0xc6c593810e8043 0x1b8c26187111a82)) (q (w 0x262c28008804b 0xa6148822504ed 0x562018cb5d0075 0xc42d340358002) (w 0x1b5c36282488063 0xee01a82008073 0x18a018c51b0061 0xb841f4403f804e)))))) (q (q (q (q (q (w 0x22c44e40418892 0x1d6c0ef405393d6 0x245a02cc0011256 0x9f41d6405b821a) (w 0xe42ad83a11222 0x249c000891f1496 0xfdc520805b060e 0x247c4938059034a)) (q (w 0x248a01cc91d0002 0x1acc02b804100aa 0x156c723828f03ce 0x6940e28001123e) (w 0xe5c12384490896 0x10617c89270dae 0x2acc49181950359 0x1fec0c2831f0872))) (q (q (w 0x10400780a9120a 0xbe41cb82470892 0x1b5c148802904ee 0x247c49381a507ee) (w 0x249c11f89190002 0x3e01c8059123a 0x3e0078035060d 0x249c01cc0271231)) (q (w 0x448f800f07ae 0x317c362891c8083 0x286449380770082 0x1b740314041801e) (w 0x9c48d8929061a 0x13bc0078041124e 0x15667d891a8083 0x286449386c50082)))) (q (q (q (w 0x77a007c91d001e 0x317c49580418eba 0x1b1403b811d1232 0x249c00089210a36) (w 0xd601a892880b3 0xa401881891231 0x249c000891f034a 0x1741d5806280bb)) (q (w 0x2741ce405d8586 0x16401a805d124e 0x248201ac00f1242 0x112202ec05900ba) (w 0x1865258c0f020e 0x1ad467280950381 0x448f8b4f0746 0x146c3628c5f0bf6))) (q (q (w 0x17ec0bc4063924e 0x11e449186c518be 0xc4a032c9270a36 0x12f426e81f7078e) (w 0x11244f1844b096a 0x2e4c2d180250ab6 0x12c40c685b10e76 0x21bc4568137120a)) (q (w 0x247c03287d3108a 0x317c2fd85b70002 0x248c031819d0d8a 0xdc492851b08f2) (w 0x1122012c32f124e 0x945ae81bd02ba 0x27448c851b122e 0x1740308929124e))))) (q (q (q (q (w 0x146c02c80350dae 0x96493800f1242 0x9c48c803b1255 0x249a01dc927006b) (w 0x9401d403f807e 0x248428d86c500aa 0x24744938025001e 0x133408e81f2801f)) (q (w 0x24ac29084791246 0x133c4938037124a 0x8ec2a685970832 0x3c000891f0852) (w 0x7400f85d0804b 0x3f409586470026 0x16140528121171a 0x24ac48789110dae))) (q (q (w 0xb0c114833b01f2 0x1dc20c84b7099e 0x249c01b80251242 0x3c11d8a41065e) (w 0x249c02d8001123e 0x27d401e812e8027 0xbcc0b0808513d2 0x11245c68125020a)) (q (w 0x2b9c70081210706 0x9cc0f085850dae 0x3e4112892b0162 0x1dc00b8229002a) (w 0x35411d8a41065e 0x247c0098923017e 0x40128921124a 0x16c0078927006e)))) (q (q (q (w 0x28bc0054013924e 0x10642b6865b13c6 0x1d04144400b8c0e 0xde43f180490ff6) (w 0x2c79b802106ea 0x79c0e2823b006e 0xfdc00680db0ef6 0xd3c49381a50c0e)) (q (w 0x3c25b829104ce 0x2e0098001123e 0x24ac36b85850939 0xa448c890f0016) (w 0xa442958927034a 0x2484009891f0476 0x8fc0078001004a 0x19c009400b924e))) (q (q (w 0x1d74005400d8016 0x448f800f0476 0x306403d87e6802b 0x233c01688af0cbe) (w 0x5ac2f281030ef6 0xf3434d82951ce2 0x2e6c1598f05036a 0x2c19784b70ffa)) (q (w 0x247c1fb800f0476 0xdc49286070002 0x6200ec013124e 0x15bc06c82ab0206) (w 0x278c6f680df0ab6 0x106425b884510de 0x39200cc60707ee 0x7e30380df13da))))))) (q (q (q (q (q (q (w 0x1a6c5bb81e30561 0x107c210831308de 0x278c43988471162 0x134400f80c10ade) (w 0x1ff400e80b5017a 0xac00489110032 0x12dc26785530a8a 0x2c19780251242)) (q (w 0x3448b800f0476 0x181c000891f07ee 0x4c4938037124a 0xae4782817e8033) (w 0x21ac45687870566 0x2c1978a070156 0x247c1fb800f0476 0xdc49286070002))) (q (q (w 0x319200ec013124e 0x17340ff88b10b5e 0x278c31c863f10e6 0x230c37f856b0e5a) (w 0xcbc11c81031172 0x181c1fb823b0016 0x18940098037124a 0x2d449389230d86)) (q (w 0x740f080091222 0x94490800d122e 0x134c1e483c711da 0x448f84b7146a) (w 0x3c00a892b0032 0x16bc10e82b0803f 0xbcc22440218d36 0x196421188e503f2)))) (q (q (q (w 0x211c45885e118de 0x11a42b789e310e6 0xf1c010816b003e 0x12dc3fe8a3509a6) (w 0x8ec005832f0832 0x2494303891f07ee 0x1b0c3128013006e 0x2448889271246)) (q (w 0x3c00c801d03c2 0x54495800d122e 0x7e00080251242 0x10c1da86471c25) (w 0x15ac0a68145022a 0x278c6f6855b0ade 0x7c412884510de 0x2d40f080091222))) (q (q (w 0x544958019003a 0x248425b89230c4a 0x8ec005832f004a 0xfdc0068917001e) (w 0x24943038001123e 0x260098927006e 0x13343ae80191255 0x249c01b89250012)) (q (w 0x448f800f0476 0xec2004c00b0026 0x8ec4938009004e 0x2e000891f001e) (w 0x2c495832919f5 0x448f800f0476 0x2448d80271232 0x2e49389230d86))))) (q (q (q (q (w 0x3649380090069 0x2401382411231 0x448f800f124e 0x213a00ac9210027) (w 0xc6451a8f371d7e 0x28c42b5856f1012 0x50448883410436 0xa4419d81cb121e)) (q (w 0x3400a810d122e 0x246c01b8925096e 0x240138919065e 0x247c007823b124e) (w 0x14a006c00b0002 0x249c31780370002 0x105a00ac601033a 0xd840288437009a))) (q (q (w 0x20943e983b503de 0x634482826f002a 0xe6457385ad02ce 0x12b436e86f90d52) (w 0x4c4908a1b007e 0x674300814703c2 0xcbc00585b9001a 0x249448d89190c5e)) (q (w 0x3c11d8017006e 0x240138001123e 0x1b40184001924e 0xe5c67240099222) (w 0x600280008017 0x113c4ee400d80e6 0x13c0a9400f800a 0x4600889c88027)))) (q (q (q (w 0x440008013001d 0xca008c00f000a 0x4600780110a22 0x4400780010305) (w 0x1d74007c92902b2 0x4e00289268023 0x5618a83df05a1 0x24aa00bc51b06c5)) (q (w 0x17a00cc01308f2 0x71413b869b0d3a 0x4400c401d87ee 0x4400b800e8023) (w 0x6c210400f8026 0x210c3e8805703d6 0x4c19689188023 0x3e00780178002))) (q (q (w 0x247200cc0010a85 0xcb4023401b801e 0x8ec48f8929009e 0x7e00980010036) (w 0x7c009832d03e5 0x4196401f8002 0x9611d891e8043 0x87a013c0010429)) (q (w 0x411340298002 0xb600082348057 0xa4a019c001152d 0x414b40358002) (w 0xf600089c28077 0x20201fc001029d 0x416f40438002 0x12600080c2808f)))))) (q (q (q (q (q (w 0x6fa026c00102b5 0x4017404f8002 0x60008022805f 0x148c011c4810025) (w 0x24a400f800f1242 0xb468e8012801f 0x14607f801f1242 0x247c001800d124d)) (q (w 0x6c00f892100a2 0x7c011892080a3 0x14e010839c8047 0x249c312802d18be) (w 0x1fc76a402d8006 0x13b474584d30efa 0x2cc19088490022 0x2ec41b088b31512))) (q (q (w 0xf1c35985af0ea2 0x4845c6804d008e 0x12dc0e286d70b0a 0x36c07183f70c4a) (w 0x8940298607003a 0xb450d8607003a 0x8c48f8003124e 0x6c00f80511242)) (q (w 0xdc0094003801e 0x6448b8003124a 0x8456840038026 0x248a007c9210026) (w 0x6a422440118006 0x6e02481190076 0x19643a488f901a5 0x64c37d827b0d1a)))) (q (q (q (w 0x12a432485ad0e62 0x6a4021855b0892 0x12408c80270112 0x145400c8917001a) (w 0x3c00d8037124a 0x7e413781ec8037 0x15fc09a8187120a 0x9c68e85fb0092)) (q (w 0x245c01b8925038a 0x7628a800d0032 0xdac00e801b0401 0x247c4938019122e) (w 0x4400783ab000a 0x34009401b802e 0x6c2748040801b 0x7e20c8038803b))) (q (q (w 0x246c04180091231 0x6c0088597003e 0x4c0d281c5001e 0xf40d54009801a) (w 0x22b42ab819f146a 0xc2405f84cd02d2 0x8ec00f891b001f 0x18040e28009123a)) (q (w 0x4400e81a5122e 0x6400680130036 0xfc28340098026 0x1e4027874b0892) (w 0x1b840148001005e 0x244954001806a 0x1bb450c80548037 0x6c48e802b0026))))) (q (q (q (q (w 0x247c0008306803b 0x16dc49281c501c2 0x245c4888927006e 0x341d589231242) (w 0xd8c494401f8006 0x1400f81750047 0x249a00fc01b003a 0x7c00cc0050032)) (q (w 0x23200bc91d002e 0x7e002891f1c2a 0x61c48281f90995 0x203c58989110062) (w 0x71418483f7116a 0x245c4938037124a 0x247400f80051246 0x5c00e84190036))) (q (q (w 0x7e00c8003001a 0x1d4c35983610029 0x5633386df16de 0x247c0028007124d) (w 0x52002c9190036 0xd84112826b0ab6 0x2494333804b0016 0x235c4078a890612)) (q (w 0x183437686ef11c2 0x844934007801a 0x245c48c8005000e 0xc00d89230832) (w 0x7400f891d0032 0x40114005802e 0x6c00980370b6e 0x6c02289190006)))) (q (q (w 0xd8c01240018026 0xe48c80050002 0x24aa003c001123d 0x4c013851f19f6) (w 0x3a001c0090006 0x340028601038a 0x24001891a8013 0x401280070022)) (q (w 0x4c01b8925000a 0x401980128003 0x401080128003 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h59 h64 h76 h81 h92 h110 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2754677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R Z1788 u33 33),Z2651⟩,⟨⟨Z333,Z3746,Z333,Z333⟩,Z1222,(R u101 Z1995 101),(R u120 Z2891 120)⟩,⟨⟨(R Z644 u5 5),Z3888,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1452 21),Z2217,(R u57 Z3112 57)⟩,⟨⟨Z806,Z4054,Z806,Z806⟩,Z1576,Z2416,Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1086 21),(R Z1842 u44 44),Z2682⟩,⟨⟨Z429,Z3775,Z429,Z429⟩,(R u121 Z1271 121),(R u120 Z2045 120),(R u121 Z2930 121)⟩,⟨⟨Z688,(R (R Z3931 u12 12) u76 76),Z688,Z688⟩,Z1501,(R Z2271 u76 76),Z3167⟩,⟨⟨Z901,Z4078,Z901,Z901⟩,Z1597,Z2468,Z3427⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R Z481 u12 12),Z3820,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1339,(R u121 Z2093 121),(R u121 Z2973 121)⟩,⟨⟨Z724,Z3964,Z724,Z724⟩,Z1527,(R Z2325 u110 110),(R u64 Z3220 64)⟩,⟨⟨Z943,Z4130,Z943,Z943⟩,Z1646,Z2560,Z3491⟩⟩,⟨⟨⟨Z177,Z3707,Z177,Z177⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z531,Z3864,Z531,Z531⟩,(R u92 Z1422 92),(R Z2166 u110 110),(R u121 Z3037 121)⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1553,Z2387,(R u64 Z3271 64)⟩,⟨⟨Z990,Z4167,Z990,Z990⟩,Z1754,(R Z2615 u59 59),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z1799,Z2661⟩,⟨⟨Z370,Z3754,Z370,Z370⟩,(R u120 Z1227 120),(R u101 Z2000 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z654,Z3906,Z654,Z654⟩,(R u21 Z1464 21),Z2221,(R Z3129 u53 53)⟩,⟨⟨Z813,Z4058,Z813,Z813⟩,Z1582,Z2424,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),Z1849,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z441 65),Z3783,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u120 Z2051 120),(R u121 Z2934 121)⟩,⟨⟨Z694,(R (R Z3938 u12 12) u76 76),Z694,Z694⟩,Z1510,Z2276,(R u64 Z3174 64)⟩,⟨⟨Z922,Z4111,Z922,Z922⟩,Z1603,(R (R Z2485 u110 110) u128 128),Z3449⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2793 120)⟩,⟨⟨Z504,Z3825,Z504,Z504⟩,Z1358,(R u121 Z2106 121),(R u121 Z2977 121)⟩,⟨⟨Z736,Z3970,Z736,Z736⟩,Z1536,Z2339,(R Z3237 u59 59)⟩,⟨⟨Z954,Z4138,Z954,Z954⟩,Z1723,(R Z2567 u58 58),Z3500⟩⟩,⟨⟨⟨Z261,Z3713,Z261,Z261⟩,Z1188,Z1958,(R u120 Z2838 120)⟩,⟨⟨Z554,Z3871,Z554,Z554⟩,(R u92 Z1429 92),Z2170,(R u121 Z3041 121)⟩,⟨⟨Z779,Z4033,Z779,Z779⟩,Z1559,Z2394,(R u64 Z3280 64)⟩,⟨(R Z1011 u28 28),(R Z1759 u97 97),Z2626,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R Z1813 u97 97),(R u120 Z2674 120)⟩,⟨⟨Z377,Z3762,Z377,Z377⟩,(R u57 Z1239 57),Z2022,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z670 u69 69),(R (R Z3919 u12 12) u76 76),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1478 85),Z2252,(R u121 Z3143 121)⟩,⟨⟨Z823,Z4067,Z823,Z823⟩,Z1586,Z2430,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),Z1866,(R u120 Z2691 120)⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2057 120),(R u121 Z2938 121)⟩,⟨⟨Z709,Z3949,Z709,Z709⟩,Z1514,(R u37 Z2287 37),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z928,Z4115,Z928,Z928⟩,(R u64 Z1622 64),(R u57 Z2490 57),Z3465⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,(R u85 Z1156 85),(R u37 Z1908 37),Z2797⟩,⟨⟨(R Z509 u76 76),Z3840,(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z1366 u28 28) u59 59),Z2135,(R u121 Z2981 121)⟩,⟨⟨Z745,Z3974,Z745,Z745⟩,Z1540,Z2345,(R Z3260 u128 128)⟩,⟨⟨Z969,Z4145,Z969,Z969⟩,Z1729,Z2590,Z3508⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3719,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1206 u56 56),(R u37 Z1969 37),(R u120 Z2842 120)⟩,⟨⟨Z558,Z3876,Z558,Z558⟩,(R u92 Z1438 92),(R (R Z2194 u44 44) u59 59),(R u92 Z3088 92)⟩,⟨⟨Z786,Z4041,Z786,Z786⟩,Z1563,Z2401,Z3318⟩,⟨Z1016,Z1765,Z2642,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3604,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1082 21),Z1818,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z408 1),Z3767,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨⟨Z681,(R (R Z3925 u12 12) u76 76),Z681,Z681⟩,(R u85 Z1490 85),Z2260,(R u64 Z3160 64)⟩,⟨⟨Z896,Z4071,Z896,Z896⟩,Z1591,(R u64 Z2438 64),Z3408⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z1870,Z2753⟩,⟨⟨Z477,Z3813,Z477,Z477⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨(R Z720 u110 110),Z3954,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1520,(R u101 Z2316 101),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z932 u81 81),Z4122,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u92 Z1637 92),Z2541,Z3471⟩⟩,⟨⟨⟨Z160,Z3690,Z160,Z160⟩,(R u85 Z1167 85),(R u37 Z1913 37),Z2806⟩,⟨⟨Z525,Z3859,Z525,Z525⟩,(R u92 Z1375 92),(R Z2142 u58 58),(R u121 Z3027 121)⟩,⟨⟨Z751,Z4017,Z751,Z751⟩,Z1545,Z2353,(R u64 Z3265 64)⟩,⟨⟨(R Z983 u81 81),Z4152,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1749,Z2594,Z3515⟩⟩,⟨⟨⟨Z317,Z3733,Z317,Z317⟩,(R u120 Z1217 120),(R u37 Z1973 37),(R Z2858 u117 117)⟩,⟨⟨Z622,Z3883,Z622,Z622⟩,(R u92 (R Z1445 u76 76) 92),Z2205,(R Z3099 u128 128)⟩,⟨⟨(R Z798 u12 12),Z4048,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1571,Z2412,Z3323⟩,⟨(R u92 Z1030 92),Z1774,Z2646,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),Z1796,Z2655⟩,⟨⟨Z334,Z3747,Z334,Z334⟩,(R u120 Z1223 120),(R u101 Z1996 101),(R u120 Z2897 120)⟩,⟨⟨Z647,Z3892,Z647,Z647⟩,(R u21 Z1456 21),Z2218,(R u57 Z3117 57)⟩,⟨⟨Z807,Z4055,Z807,Z807⟩,Z1577,Z2417,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1102,(R Z1843 u44 44),Z2683⟩,⟨⟨(R u65 Z434 65),Z3776,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2046,(R u121 Z2931 121)⟩,⟨⟨Z689,(R (R Z3932 u12 12) u76 76),Z689,Z689⟩,Z1503,(R Z2272 u76 76),Z3168⟩,⟨⟨Z903,Z4105,Z903,Z903⟩,Z1598,(R (R Z2482 u110 110) u128 128),Z3441⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u101 Z1889 101),(R u120 Z2790 120)⟩,⟨⟨Z492,Z3821,Z492,Z492⟩,Z1341,(R u121 Z2096 121),(R u121 Z2974 121)⟩,⟨⟨Z730,Z3965,Z730,Z730⟩,Z1529,Z2330,(R u64 Z3221 64)⟩,⟨⟨Z944,Z4132,Z944,Z944⟩,(R u92 Z1649 92),(R Z2562 u58 58),Z3495⟩⟩,⟨⟨⟨Z186,Z3708,Z186,Z186⟩,Z1180,(R u101 Z1938 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z532,Z3866,Z532,Z532⟩,(R u92 Z1424 92),Z2167,(R u121 Z3038 121)⟩,⟨⟨Z773,Z4027,Z773,Z773⟩,Z1554,Z2388,(R u64 Z3274 64)⟩,⟨Z992,Z1755,(R Z2616 u59 59),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),Z1800,Z2662⟩,⟨⟨Z372,Z3756,Z372,Z372⟩,(R u120 Z1228 120),Z2009,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z660,Z3910,Z660,Z660⟩,(R u21 Z1467 21),Z2222,(R u121 Z3132 121)⟩,⟨⟨Z817,Z4062,Z817,Z817⟩,Z1583,Z2425,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),Z1855,Z2687⟩,⟨⟨(R u65 Z443 65),Z3784,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1294,Z2052,(R u121 Z2935 121)⟩,⟨⟨Z695,(R (R Z3939 u12 12) u76 76),Z695,Z695⟩,Z1511,(R u37 Z2278 37),Z3178⟩,⟨⟨Z924,Z4112,Z924,Z924⟩,Z1606,(R Z2486 u128 128),Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),Z1905,(R u120 Z2794 120)⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2109 121),(R u121 Z2978 121)⟩,⟨⟨Z741,Z3971,Z741,Z741⟩,Z1537,Z2340,Z3257⟩,⟨⟨Z956,Z4139,Z956,Z956⟩,Z1726,Z2586,Z3501⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3715,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,(R u37 Z1959 37),(R u120 Z2839 120)⟩,⟨⟨Z555,Z3872,Z555,Z555⟩,(R u92 Z1431 92),Z2188,Z3050⟩,⟨⟨Z780,Z4034,Z780,Z780⟩,Z1560,Z2395,(R u64 Z3283 64)⟩,⟨(R Z1013 u28 28),(R Z1760 u97 97),Z2630,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R Z1814 u97 97),Z2675⟩,⟨⟨Z400,Z3763,Z400,Z400⟩,(R u57 Z1242 57),Z2024,(R u57 Z2923 57)⟩,⟨⟨Z671,(R (R Z3922 u12 12) u76 76),Z671,Z671⟩,(R u85 Z1481 85),Z2254,(R u121 Z3144 121)⟩,⟨⟨(R Z824 u76 76),Z4068,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1587,Z2432,Z3384⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),Z1867,(R u120 Z2692 120)⟩,⟨⟨Z466,Z3791,Z466,Z466⟩,(R (R Z1311 u28 28) u58 58),Z2059,(R u121 Z2939 121)⟩,⟨⟨Z714,Z3950,Z714,Z714⟩,Z1517,(R u37 Z2290 37),(R Z3206 u128 128)⟩,⟨⟨Z929,Z4116,Z929,Z929⟩,(R u64 Z1626 64),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3467⟩⟩,⟨⟨⟨Z151,Z3668,Z151,Z151⟩,(R u85 Z1157 85),(R u37 Z1910 37),Z2798⟩,⟨⟨(R Z511 u76 76),Z3841,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1367 u59 59),(R (R Z2138 u44 44) u58 58),(R u121 Z2982 121)⟩,⟨⟨Z747,Z3978,Z747,Z747⟩,Z1541,Z2346,(R Z3261 u128 128)⟩,⟨⟨Z971,Z4146,Z971,Z971⟩,Z1732,Z2591,Z3509⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3721,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,(R u37 Z1970 37),Z2849⟩,⟨⟨(R Z559 u76 76),Z3879,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 (R Z1441 u76 76) 92),(R (R Z2195 u44 44) u59 59),(R u92 Z3093 92)⟩,⟨⟨Z791,Z4042,Z791,Z791⟩,Z1565,Z2406,Z3319⟩,⟨(R u92 Z1020 92),Z1770,Z2643,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3609,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),Z1819,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z414 1),Z3769,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1256 u17 17),(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨⟨Z683,(R (R Z3928 u12 12) u76 76),Z683,Z683⟩,(R u85 Z1493 85),Z2261,(R u64 Z3161 64)⟩,⟨⟨Z897,Z4072,Z897,Z897⟩,Z1592,(R u64 Z2451 64),Z3412⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u37 Z1873 37),Z2770⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,(R u92 Z1317 92),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨(R Z721 u110 110),Z3959,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1523,(R u101 Z2317 101),Z3211⟩,⟨⟨Z936,Z4123,Z936,Z936⟩,(R u92 Z1638 92),Z2547,Z3475⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3691,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1168 85),(R u37 Z1914 37),Z2823⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,(R u92 Z1376 92),(R (R Z2143 u44 44) u58 58),(R u121 Z3028 121)⟩,⟨⟨Z752,Z4019,Z752,Z752⟩,Z1546,Z2382,(R u64 Z3267 64)⟩,⟨⟨(R Z985 u81 81),Z4153,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1750,Z2604,Z3517⟩⟩,⟨⟨⟨Z320,Z3735,Z320,Z320⟩,(R u120 Z1218 120),(R u101 Z1985 101),(R u120 Z2886 120)⟩,⟨⟨(R Z640 u5 5),Z3885,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 (R Z1446 u76 76) 92),Z2207,Z3105⟩,⟨⟨(R Z800 u12 12),Z4049,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1572,Z2413,Z3325⟩,⟨(R u92 Z1032 92),Z1775,Z2647,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1797,Z2656⟩,⟨⟨(R Z349 u69 69),Z3749,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1224 120),(R u101 Z1998 101),(R u120 Z2898 120)⟩,⟨⟨Z648,(R (R Z3895 u12 12) u76 76),Z648,Z648⟩,(R u21 Z1461 21),Z2219,(R u57 Z3118 57)⟩,⟨⟨Z811,Z4056,Z811,Z811⟩,Z1578,Z2418,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R Z1844 u44 44),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z437 65),Z3780,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),Z2048,(R u121 Z2932 121)⟩,⟨⟨Z690,(R (R Z3933 u12 12) u76 76),Z690,Z690⟩,Z1506,(R Z2273 u76 76),(R u64 Z3172 64)⟩,⟨⟨(R Z906 u17 17),Z4106,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1599,(R Z2483 u110 110),Z3445⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨Z495,Z3822,Z495,Z495⟩,Z1353,(R u121 Z2100 121),(R u121 Z2975 121)⟩,⟨⟨Z731,Z3966,Z731,Z731⟩,Z1530,Z2335,Z3227⟩,⟨⟨Z945,Z4133,Z945,Z945⟩,(R Z1656 u128 128),(R Z2563 u58 58),Z3496⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3710,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1182,(R u101 Z1941 101),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R Z533 u12 12),Z3868,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u92 Z1425 92),(R Z2168 u110 110),(R u121 Z3039 121)⟩,⟨⟨Z775,Z4031,Z775,Z775⟩,Z1556,Z2389,(R u64 Z3276 64)⟩,⟨Z995,Z1757,(R Z2618 u59 59),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1801,Z2663⟩,⟨⟨Z375,Z3757,Z375,Z375⟩,Z1229,Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z663,Z3911,Z663,Z663⟩,Z1470,Z2250,(R u121 Z3137 121)⟩,⟨⟨Z818,Z4063,Z818,Z818⟩,Z1584,Z2427,Z3352⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,(R u85 Z1108 85),Z1858,Z2688⟩,⟨⟨(R u65 Z449 65),Z3786,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1296,(R u120 Z2054 120),(R u121 Z2936 121)⟩,⟨⟨Z697,Z3945,Z697,Z697⟩,Z1512,(R u37 Z2284 37),(R Z3183 u58 58)⟩,⟨⟨Z925,Z4113,Z925,Z925⟩,(R u64 Z1615 64),(R (R Z2487 u110 110) u128 128),Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1145 21),(R u37 Z1906 37),(R u120 Z2795 120)⟩,⟨⟨(R Z506 u76 76),Z3833,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1364 u28 28) u59 59),(R Z2112 u97 97),(R u121 Z2979 121)⟩,⟨⟨Z743,Z3972,Z743,Z743⟩,Z1538,Z2341,(R Z3258 u128 128)⟩,⟨⟨(R Z959 u17 17),Z4140,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1727,Z2588,Z3505⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3716,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1194,(R u37 Z1960 37),(R u120 Z2840 120)⟩,⟨⟨Z556,Z3874,Z556,Z556⟩,(R u92 Z1433 92),(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨Z781,Z4035,Z781,Z781⟩,Z1561,Z2399,(R u64 (R Z3288 u56 56) 64)⟩,⟨(R Z1014 u28 28),(R Z1761 u97 97),Z2639,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3601,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R Z1815 u97 97),Z2676⟩,⟨⟨Z402,Z3764,Z402,Z402⟩,(R u57 Z1245 57),Z2029,(R u57 Z2924 57)⟩,⟨⟨Z677,(R (R Z3923 u12 12) u76 76),Z677,Z677⟩,(R u85 Z1484 85),Z2255,(R Z3155 u117 117)⟩,⟨⟨Z883,Z4069,Z883,Z883⟩,Z1588,Z2434,Z3385⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1112 85),Z1868,Z2693⟩,⟨⟨Z469,Z3792,Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2064,(R u121 Z2940 121)⟩,⟨⟨Z718,Z3952,Z718,Z718⟩,Z1518,(R u37 Z2296 37),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z930 u81 81),Z4117,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1627 u28 28),(R u121 Z2516 121),Z3469⟩⟩,⟨⟨⟨Z153,Z3670,Z153,Z153⟩,(R u85 Z1159 85),(R u37 Z1911 37),Z2799⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,(R u92 Z1372 92),(R (R Z2140 u44 44) u58 58),Z2998⟩,⟨⟨Z748,Z3979,Z748,Z748⟩,Z1542,Z2347,(R Z3262 u128 128)⟩,⟨⟨Z979,Z4147,Z979,Z979⟩,(R Z1734 u33 33),Z2592,Z3510⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1215 120),(R u37 Z1971 37),Z2850⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,(R u92 Z1442 92),(R Z2196 u59 59),(R u92 Z3094 92)⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1566,Z2409,Z3321⟩,⟨(R u92 Z1026 92),Z1771,Z2644,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1084 21),Z1822,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z417 1),Z3773,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1265 121),Z2042,(R u57 Z2928 57)⟩,⟨⟨Z684,(R (R Z3929 u12 12) u76 76),Z684,Z684⟩,Z1496,Z2263,(R u64 Z3162 64)⟩,⟨⟨Z898,Z4076,Z898,Z898⟩,Z1595,(R Z2457 u44 44),Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R u37 Z1875 37),Z2771⟩,⟨⟨Z479,Z3817,Z479,Z479⟩,(R u92 Z1325 92),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨(R Z722 u110 110),Z3960,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1524,(R u101 Z2320 101),(R u64 Z3214 64)⟩,⟨⟨Z941,Z4125,Z941,Z941⟩,(R u92 Z1643 92),Z2551,Z3488⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3694,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1169 85),(R u101 Z1932 101),Z2824⟩,⟨⟨Z529,Z3862,Z529,Z529⟩,Z1393,(R Z2164 u110 110),(R u121 Z3029 121)⟩,⟨⟨Z753,Z4022,Z753,Z753⟩,Z1547,Z2383,(R u64 Z3268 64)⟩,⟨⟨(R Z988 u81 81),Z4165,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1752,Z2607,Z3519⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3742,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1219,(R u101 Z1986 101),(R u120 Z2888 120)⟩,⟨⟨(R Z642 u5 5),Z3886,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1447,Z2214,(R u57 Z3106 57)⟩,⟨⟨(R Z802 u12 12),Z4050,(R Z802 u12 12),(R Z802 u12 12)⟩,Z1573,Z2414,Z3327⟩,⟨Z1038,Z1782,Z2649,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3572,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1060 85),Z1798,Z2657⟩,⟨⟨(R Z352 u69 69),Z3752,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1226 120),(R u101 Z1999 101),(R u120 Z2901 120)⟩,⟨⟨Z651,Z3903,Z651,Z651⟩,(R u21 Z1462 21),Z2220,(R u57 Z3124 57)⟩,⟨⟨Z812,Z4057,Z812,Z812⟩,Z1580,Z2420,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),Z1847,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z440 65),Z3782,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1282 u81 81),(R u120 Z2049 120),(R u121 Z2933 121)⟩,⟨⟨Z691,(R (R Z3937 u12 12) u76 76),Z691,Z691⟩,Z1507,(R Z2274 u76 76),(R u64 Z3173 64)⟩,⟨⟨(R Z908 u17 17),Z4107,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1600,(R (R Z2484 u110 110) u128 128),Z3446⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,Z1355,(R u121 Z2102 121),(R u121 Z2976 121)⟩,⟨⟨Z734,Z3969,Z734,Z734⟩,Z1533,Z2336,Z3231⟩,⟨⟨Z946,Z4134,Z946,Z946⟩,Z1712,(R Z2565 u58 58),Z3498⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3712,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1187,(R Z1957 u110 110),(R u120 Z2837 120)⟩,⟨⟨(R Z534 u12 12),Z3870,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u92 Z1427 92),(R Z2169 u110 110),(R u121 Z3040 121)⟩,⟨⟨Z777,Z4032,Z777,Z777⟩,Z1558,Z2392,(R u64 Z3277 64)⟩,⟨Z1001,Z1758,(R Z2619 u59 59),Z3528⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3579,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1076,Z1808,Z2667⟩,⟨⟨Z376,Z3759,Z376,Z376⟩,Z1235,Z2016,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z665 u69 69),(R (R Z3918 u12 12) u76 76),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1475 85),Z2251,(R u121 Z3138 121)⟩,⟨⟨Z819,Z4064,Z819,Z819⟩,Z1585,Z2428,Z3372⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),Z1865,(R u120 Z2690 120)⟩,⟨⟨(R u65 Z450 65),Z3787,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1305,Z2055,(R u121 Z2937 121)⟩,⟨⟨Z700,Z3946,Z700,Z700⟩,Z1513,(R u37 Z2285 37),Z3193⟩,⟨⟨Z927,Z4114,Z927,Z927⟩,(R u64 Z1621 64),Z2488,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1154,(R u37 Z1907 37),Z2796⟩,⟨⟨(R Z508 u76 76),Z3835,(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R Z1365 u28 28) u59 59),Z2117,(R u121 Z2980 121)⟩,⟨⟨Z744,Z3973,Z744,Z744⟩,Z1539,Z2342,(R Z3259 u128 128)⟩,⟨⟨(R Z962 u17 17),Z4141,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1728,Z2589,Z3506⟩⟩,⟨⟨⟨Z287,Z3718,Z287,Z287⟩,Z1199,(R u37 Z1961 37),(R u120 Z2841 120)⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,(R u92 Z1435 92),(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z785,Z4038,Z785,Z785⟩,Z1562,Z2400,Z3317⟩,⟨(R Z1015 u28 28),(R Z1763 u97 97),Z2641,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1081 21),(R Z1817 u97 97),Z2677⟩,⟨⟨Z404,Z3765,Z404,Z404⟩,(R u57 Z1248 57),(R Z2032 u56 56),(R u57 Z2925 57)⟩,⟨⟨Z678,(R (R Z3924 u12 12) u76 76),Z678,Z678⟩,(R u85 Z1487 85),Z2257,Z3158⟩,⟨⟨Z894,Z4070,Z894,Z894⟩,Z1589,Z2435,Z3399⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,Z1869,Z2697⟩,⟨⟨Z476,Z3810,Z476,Z476⟩,(R Z1313 u58 58),(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨(R Z719 u110 110),Z3953,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1519,Z2299,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z931 u81 81),Z4121,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u92 Z1633 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3470⟩⟩,⟨⟨⟨Z157,Z3689,Z157,Z157⟩,(R u85 Z1166 85),(R u37 Z1912 37),(R Z2804 u117 117)⟩,⟨⟨Z524,Z3858,Z524,Z524⟩,(R u92 Z1373 92),(R (R Z2141 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨⟨Z749,Z3980,Z749,Z749⟩,Z1544,Z2348,Z3263⟩,⟨⟨Z980,Z4151,Z980,Z980⟩,(R Z1735 u33 33),Z2593,Z3512⟩⟩,⟨⟨⟨Z308,Z3724,Z308,Z308⟩,Z1216,(R u37 Z1972 37),Z2851⟩,⟨⟨Z621,Z3881,Z621,Z621⟩,(R u92 (R Z1444 u76 76) 92),Z2201,(R u92 Z3098 92)⟩,⟨⟨Z793,Z4047,Z793,Z793⟩,Z1570,Z2411,Z3322⟩,⟨(R u92 Z1029 92),Z1773,Z2645,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3612,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R Z1839 u44 44),Z2681⟩,⟨⟨(R u1 Z420 1),Z3774,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1268 121),(R u120 Z2043 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z687,(R (R Z3930 u12 12) u76 76),Z687,Z687⟩,Z1500,Z2266,Z3166⟩,⟨⟨Z899,Z4077,Z899,Z899⟩,Z1596,Z2466,Z3424⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1132 21),(R u37 Z1879 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z480 u12 12),Z3818,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1326 92),(R u57 Z2083 57),(R u121 Z2945 121)⟩,⟨⟨(R Z723 u110 110),Z3963,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1526,(R u101 Z2322 101),(R u64 Z3215 64)⟩,⟨⟨Z942,Z4126,Z942,Z942⟩,(R u92 Z1644 92),Z2557,Z3489⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3696,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1170 85),(R u101 Z1934 101),Z2825⟩,⟨⟨Z530,Z3863,Z530,Z530⟩,(R u92 Z1421 92),(R Z2165 u110 110),(R u121 Z3036 121)⟩,⟨⟨Z754,Z4025,Z754,Z754⟩,Z1551,Z2386,(R u64 Z3270 64)⟩,⟨⟨Z989,Z4166,Z989,Z989⟩,Z1753,Z2610,Z3521⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3745,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1221 120),(R u101 Z1987 101),(R u120 Z2889 120)⟩,⟨⟨(R Z643 u5 5),Z3887,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1449 21),Z2215,(R u57 Z3111 57)⟩,⟨⟨(R Z803 u12 12),Z4053,(R Z803 u12 12),(R Z803 u12 12)⟩,Z1575,Z2415,Z3328⟩,⟨(R u21 Z1044 21),Z1785,Z2650,Z3566⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
