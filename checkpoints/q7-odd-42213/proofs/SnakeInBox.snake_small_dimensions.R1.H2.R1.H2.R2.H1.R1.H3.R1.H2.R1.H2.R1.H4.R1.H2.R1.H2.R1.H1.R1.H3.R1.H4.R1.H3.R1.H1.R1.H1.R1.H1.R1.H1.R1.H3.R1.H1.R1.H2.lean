import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2692074 : Store4 := (node (node (node (node (node (lf 155653) (lf 1531270608053633044) (lf 3539315) (lf 155653)) (node (lf 188435) (lf 130307766132901) (lf 188435) (lf 188435)) (node (lf 10920940888539839889416) (lf 8389615675) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8389107757) (lf 3473719) (lf 8389107757) (lf 8389107757))) (node (node (lf 4765048839) (lf 6376087635) (lf 3539327) (lf 4765048839)) (node (lf 1270064576834273307) (lf 7584161833) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 15906349229) (lf 210014909087838) (lf 15906349229) (lf 15906349229)) (node (lf 21475229728) (lf 3244363) (lf 21475229728) (lf 21475229728))) (node (node (lf 84672462880915) (lf 139103322218709) (lf 1376296) (lf 84672462880915)) (node (lf 15100813469) (lf 139104127590605) (lf 15100813469) (lf 15100813469)) (node (lf 483379) (lf 3383707) (lf 483379) (lf 483379)) (node (lf 6241787981) (lf 3490135) (lf 6241787981) (lf 6241787981))) (node (node (lf 99516071190675) (lf 1585320401457348688) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517145063557) (lf 13577312605488242360368) (lf 99517145063557) (lf 99517145063557)) (node (lf 20804157478) (lf 3457321) (lf 20804157478) (lf 20804157478)) (node (lf 12396644407632502292496) (lf 3359079) (lf 12396644407632502292496) (lf 12396644407632502292496)))) (node (node (node (lf 4630585349) (lf 118761551593620) (lf 3219847) (lf 4630585349)) (node (lf 1253401) (lf 129757943210148) (lf 1253401) (lf 1253401)) (node (lf 8560081976655523119240) (lf 2072701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 103916399665309) (lf 3350935) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 22541666230281) (lf 68725718605853) (lf 85772107743256) (lf 22541666230281)) (node (lf 103914654638229) (lf 16175145129) (lf 103914654638229) (lf 103914654638229)) (node (lf 7583703087) (lf 3162371) (lf 7583703087) (lf 7583703087)) (node (lf 1459221259950268420) (lf 3211601) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 46731190509587) (lf 139103053652125) (lf 123157382692916) (lf 46731190509587)) (node (lf 123705863938201) (lf 1957999) (lf 123705863938201) (lf 123705863938201)) (node (lf 33538661834773) (lf 3375385) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432133) (lf 3375457) (lf 14027432133) (lf 14027432133))) (node (node (lf 99516339658901) (lf 9445746397716005126304) (lf 99516339658901) (lf 99516339658901)) (node (lf 810742502202318980) (lf 1007715) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 101716973658265) (lf 3244331) (lf 101716973658265) (lf 101716973658265)) (node (lf 132506252353741) (lf 3539303) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 11074084997) (lf 188021991850006) (lf 3441021) (lf 11074084997)) (node (lf 1261025489527668744) (lf 7047012391) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1433773) (lf 140754468831452) (lf 1433773) (lf 1433773)) (node (lf 139100905971869) (lf 3506497) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 92919001325703) (lf 68725987057693) (lf 131951596797976) (lf 92919001325703)) (node (lf 2214830105) (lf 62129722662989) (lf 2214830105) (lf 2214830105)) (node (lf 7583703057) (lf 3252619) (lf 7583703057) (lf 7583703057)) (node (lf 647239) (lf 3424597) (lf 647239) (lf 647239))) (node (node (lf 46730922074117) (lf 794719) (lf 1966192) (lf 46730922074117)) (node (lf 29139809902597) (lf 909391) (lf 29139809902597) (lf 29139809902597)) (node (lf 1387141674136010772) (lf 3162395) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 15906480325) (lf 3514795) (lf 15906480325) (lf 15906480325))) (node (node (lf 117108525670533) (lf 1876069) (lf 117108525670533) (lf 117108525670533)) (node (lf 335911) (lf 811059) (lf 335911) (lf 335911)) (node (lf 101716906541208) (lf 3375413) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107603027) (lf 3408241) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 13221798021) (lf 14564368537) (lf 3408255) (lf 13221798021)) (node (lf 7969822190145161576596) (lf 1612345847780524070) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7315234853) (lf 210014909087838) (lf 7315234853) (lf 7315234853)) (node (lf 175925887369248) (lf 3227973) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 92919001391241) (lf 123709890978005) (lf 116558702215196) (lf 92919001391241)) (node (lf 2214797329) (lf 68726792429613) (lf 2214797329) (lf 2214797329)) (node (lf 132503030833321) (lf 3416479) (lf 132503030833321) (lf 132503030833321)) (node (lf 745551) (lf 3359063) (lf 745551) (lf 745551))) (node (node (lf 46732801122309) (lf 15101321423) (lf 46732801122309) (lf 46732801122309)) (node (lf 55528894275589) (lf 62129856946225) (lf 55528894275589) (lf 55528894275589)) (node (lf 101167217803412) (lf 3326245) (lf 101167217803412) (lf 101167217803412)) (node (lf 7449731143) (lf 3424613) (lf 7449731143) (lf 7449731143))) (node (node (lf 1677910035) (lf 13134568226422340206660) (lf 1677910035) (lf 1677910035)) (node (lf 11678310534) (lf 1777849) (lf 11678310534) (lf 11678310534)) (node (lf 8389107771) (lf 3522869) (lf 8389107771) (lf 8389107771)) (node (lf 1744981) (lf 3359091) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 141838207991812) (lf 1531274456545656852) (lf 3252619) (lf 141838207991812)) (node (lf 188423) (lf 128108474179749) (lf 188423) (lf 188423)) (node (lf 10920940892388331929608) (lf 1007707) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8389107741) (lf 3506487) (lf 8389107741) (lf 8389107741))) (node (node (lf 10134560903) (lf 1810525) (lf 85771570872336) (lf 10134560903)) (node (lf 10537361555) (lf 16175145189) (lf 10537361555) (lf 10537361555)) (node (lf 3288719399) (lf 17249050865) (lf 3288719399) (lf 3288719399)) (node (lf 55531042086981) (lf 3260747) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1220629) (lf 123709890928797) (lf 138549740404776) (lf 1220629)) (node (lf 10805780625) (lf 1080994217999302828) (lf 10805780625) (lf 10805780625)) (node (lf 417811) (lf 3326217) (lf 417811) (lf 417811)) (node (lf 6241755205) (lf 3539287) (lf 6241755205) (lf 6241755205))) (node (node (lf 99516339626131) (lf 1585320401457348640) (lf 99516339626131) (lf 99516339626131)) (node (lf 125906229469349) (lf 141303419347121) (lf 125906229469349) (lf 125906229469349)) (node (lf 20804157462) (lf 3522857) (lf 20804157462) (lf 20804157462)) (node (lf 12396716465226540220432) (lf 3408231) (lf 12396716465226540220432) (lf 12396716465226540220432)))) (node (node (node (lf 2483200005) (lf 6375923735) (lf 3375485) (lf 2483200005)) (node (lf 1261025489527685140) (lf 127558718357668) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8560118005452542083208) (lf 1711436586065690716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 139100906021045) (lf 3375425) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 9740061023700435124228) (lf 53332555767885) (lf 1245208) (lf 9740061023700435124228)) (node (lf 121508719730837) (lf 131957033566376) (lf 121508719730837) (lf 121508719730837)) (node (lf 7583703085) (lf 3187075) (lf 7583703085) (lf 7583703085)) (node (lf 125908377247941) (lf 3342673) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 46732801122323) (lf 1826911) (lf 1736788) (lf 46732801122323)) (node (lf 123705863938193) (lf 925807) (lf 123705863938193) (lf 123705863938193)) (node (lf 1387141674136125476) (lf 3408153) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 14832771277) (lf 3408225) (lf 14832771277) (lf 14832771277))) (node (node (lf 117108525703317) (lf 9445746397715736690848) (lf 117108525703317) (lf 117108525703317)) (node (lf 1026915284316102788) (lf 1007699) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12416622761) (lf 3309867) (lf 12416622761) (lf 12416622761)) (node (lf 132506252353681) (lf 3178861) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 11074117765) (lf 188022797156374) (lf 3539325) (lf 11074117765)) (node (lf 101715631349909) (lf 7449665575) (lf 101715631349909) (lf 101715631349909)) (node (lf 1532079) (lf 140754468831420) (lf 1532079) (lf 1532079)) (node (lf 139100905906333) (lf 3522881) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 84122371432581) (lf 68725718556749) (lf 138548666662936) (lf 84122371432581)) (node (lf 53328528777241) (lf 62129722662957) (lf 53328528777241) (lf 53328528777241)) (node (lf 91882494582086001678942224) (lf 3293443) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639))) (node (node (lf 46732801155093) (lf 778331) (lf 2064508) (lf 46732801155093)) (node (lf 55528894308389) (lf 909359) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916265447573) (lf 3195163) (lf 103916265447573) (lf 103916265447573)) (node (lf 15906611405) (lf 3539297) (lf 15906611405) (lf 15906611405))) (node (node (lf 117110136348821) (lf 55531981545509) (lf 117110136348821) (lf 117110136348821)) (node (lf 385063) (lf 679987) (lf 385063) (lf 385063)) (node (lf 11585104750433446281242) (lf 3391797) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 5704933395) (lf 3457393) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 4764803079) (lf 15101272217) (lf 3441023) (lf 4764803079)) (node (lf 7969822190145161576584) (lf 1908841) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12684992677) (lf 25636585582) (lf 12684992677) (lf 12684992677)) (node (lf 21475328048) (lf 3260741) (lf 21475328048) (lf 21475328048))) (node (node (lf 918828891648401540) (lf 139103322218715) (lf 123155772080156) (lf 918828891648401540)) (node (lf 6509830169) (lf 13429788193594314162220) (lf 6509830169) (lf 6509830169)) (node (lf 434227) (lf 3449251) (lf 434227) (lf 434227)) (node (lf 181425459019852) (lf 3408215) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 83417800140907063963435012) (lf 1843297) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 10773132750418941878276) (lf 62129856716849) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 103366241058964) (lf 3375401) (lf 103366241058964) (lf 103366241058964)) (node (lf 14966989007) (lf 3457381) (lf 14966989007) (lf 14966989007))) (node (node (lf 1677910035) (lf 13134568226422340206628) (lf 1677910035) (lf 1677910035)) (node (lf 1384489) (lf 140753059381432) (lf 1384489) (lf 1384489)) (node (lf 4094074925) (lf 3359031) (lf 4094074925) (lf 4094074925)) (node (lf 51132995510293) (lf 3391859) (lf 51132995510293) (lf 51132995510293))))) (node (node (node (node (lf 9798992004) (lf 120960776315076) (lf 3449251) (lf 9798992004)) (node (lf 10268893331) (lf 130307497435301) (lf 10268893331) (lf 10268893331)) (node (lf 128104447385737) (lf 1007675) (lf 128104447385737) (lf 128104447385737)) (node (lf 68723570810925) (lf 3522871) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 11208302727) (lf 53332555817045) (lf 1179664) (lf 11208302727)) (node (lf 1286173) (lf 132506789388457) (lf 1286173) (lf 1286173)) (node (lf 7449485359) (lf 17249050849) (lf 7449485359) (lf 7449485359)) (node (lf 55531042021381) (lf 3293515) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 29138736029715) (lf 139103322218653) (lf 1474612) (lf 29138736029715)) (node (lf 15100813465) (lf 1135039063399170220) (lf 15100813465) (lf 15100813465)) (node (lf 1482805) (lf 3391763) (lf 1482805) (lf 1482805)) (node (lf 7315497029) (lf 3277149) (lf 7315497029) (lf 7315497029))) (node (node (lf 117108525670547) (lf 1585320401457250336) (lf 117108525670547) (lf 117108525670547)) (node (lf 125906229502117) (lf 9445818464107210014896) (lf 125906229502117) (lf 125906229502117)) (node (lf 170427658059798) (lf 3162411) (lf 170427658059798) (lf 170427658059798)) (node (lf 132506252353743) (lf 3424615) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 4630683653) (lf 188022797254726) (lf 3391869) (lf 4630683653)) (node (lf 1261021641035644936) (lf 7449944135) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8560118009301034107016) (lf 1711436586065690684) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 139100906021021) (lf 3408193) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 84122371432583) (lf 68725987057749) (lf 123155503644696) (lf 84122371432583)) (node (lf 8117414157133615890572) (lf 1941613) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3288670225) (lf 3195139) (lf 3288670225) (lf 3288670225)) (node (lf 116561924366468) (lf 3375445) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 29139004497941) (lf 6510338139) (lf 1835104) (lf 29139004497941)) (node (lf 1351717) (lf 7584210991) (lf 1351717) (lf 1351717)) (node (lf 1387141674136125460) (lf 3424537) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 15906513101) (lf 3473761) (lf 15906513101) (lf 15906513101))) (node (node (lf 99516071190661) (lf 9445746396616225063072) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154452519) (lf 1007667) (lf 3154452519) (lf 3154452519)) (node (lf 12416622745) (lf 3211569) (lf 12416622745) (lf 12416622745)) (node (lf 1080978823360118928) (lf 3285391) (lf 1080978823360118928) (lf 1080978823360118928)))) (node (node (node (lf 11074183301) (lf 15101272277) (lf 3359103) (lf 11074183301)) (node (lf 119307280490633) (lf 1612349146718289990) (lf 119307280490633) (lf 119307280490633)) (node (lf 12483674284) (lf 140754468700348) (lf 12483674284) (lf 12483674284)) (node (lf 1135011022429847708) (lf 3547567) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 92918464454789) (lf 68725718556701) (lf 98966515908636) (lf 92918464454789)) (node (lf 2214830097) (lf 68727060930605) (lf 2214830097) (lf 2214830097)) (node (lf 97318524493969) (lf 3326211) (lf 97318524493969) (lf 97318524493969)) (node (lf 647245) (lf 3490133) (lf 647245) (lf 647245))) (node (node (lf 46731190509573) (lf 778319) (lf 131956697071716) (lf 46731190509573)) (node (lf 55528088969221) (lf 132507191861423) (lf 55528088969221) (lf 55528088969221)) (node (lf 103366442524836) (lf 3178789) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436465223) (lf 3375461) (lf 5436465223) (lf 5436465223))) (node (node (lf 117110136283269) (lf 59930430971973) (lf 117110136283269) (lf 117110136283269)) (node (lf 319495) (lf 1666398938913718322) (lf 319495) (lf 319495)) (node (lf 1548349) (lf 3424565) (lf 1548349) (lf 1548349)) (node (lf 679955) (lf 3482023) (lf 679955) (lf 679955)))) (node (node (node (lf 2617434119) (lf 123159866671256) (lf 3473791) (lf 2617434119)) (node (lf 7969822190145161560200) (lf 7584161893) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11611185293) (lf 25636585566) (lf 11611185293) (lf 11611185293)) (node (lf 21475328032) (lf 3293509) (lf 21475328032) (lf 21475328032))) (node (node (lf 1543675923) (lf 139103053766813) (lf 125354795368476) (lf 1543675923)) (node (lf 6509830161) (lf 139104396091621) (lf 6509830161) (lf 6509830161)) (node (lf 3959857203) (lf 3514795) (lf 3959857203) (lf 3959857203)) (node (lf 14631420108) (lf 3424599) (lf 14631420108) (lf 14631420108))) (node (node (lf 83418980732527781374738436) (lf 53332690051105) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 10773348923201055662084) (lf 13577312605488510992464) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 846777897163456660) (lf 3408169) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1712209) (lf 3506533) (lf 1712209) (lf 1712209))) (node (node (lf 1677910023) (lf 13134550210374361710628) (lf 1677910023) (lf 1677910023)) (node (lf 26940786663461) (lf 1024123) (lf 26940786663461) (lf 26940786663461)) (node (lf 4094074909) (lf 3408183) (lf 4094074909) (lf 4094074909)) (node (lf 1531274456545771588) (lf 3424627) (lf 1531274456545771588) (lf 1531274456545771588))))) (node (node (node (node (lf 1409359877) (lf 120960776315028) (lf 3187075) (lf 1409359877)) (node (lf 10268893319) (lf 129757943210180) (lf 10268893319) (lf 10268893319)) (node (lf 8560118009301034123428) (lf 8255135803) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 68723570810909) (lf 3391803) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1122313) (lf 68725718605909) (lf 131951059927056) (lf 1122313)) (node (lf 33537319477269) (lf 15638241449) (lf 33537319477269) (lf 33537319477269)) (node (lf 11879702695) (lf 17248952545) (lf 11879702695) (lf 11879702695)) (node (lf 1459212463857246212) (lf 3342667) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 46730922074131) (lf 139103053717661) (lf 116560312827956) (lf 46730922074131)) (node (lf 88521223381137) (lf 1135037413527748780) (lf 88521223381137) (lf 88521223381137)) (node (lf 33538661834789) (lf 3178773) (lf 33538661834789) (lf 33538661834789)) (node (lf 7315628109) (lf 3318163) (lf 7315628109) (lf 7315628109))) (node (node (lf 86321931657349) (lf 9445746397716005191840) (lf 86321931657349) (lf 86321931657349)) (node (lf 125906229436549) (lf 9445818464106941382832) (lf 125906229436549) (lf 125906229436549)) (node (lf 20804059158) (lf 3195179) (lf 20804059158) (lf 20804059158)) (node (lf 123709085573265) (lf 3457383) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 4630814725) (lf 188022797254678) (lf 3416479) (lf 4630814725)) (node (lf 1261025489527685128) (lf 7449944103) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 163831125229612) (lf 1711436586065559612) (lf 163831125229612) (lf 163831125229612)) (node (lf 139100905971885) (lf 3440961) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 92918464454791) (lf 53332555767837) (lf 125354526933016) (lf 92918464454791)) (node (lf 1318945) (lf 68727060930661) (lf 1318945) (lf 1318945)) (node (lf 7583703081) (lf 3227907) (lf 7583703081) (lf 7583703081)) (node (lf 125358017388676) (lf 3391829) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 46731190542357) (lf 6510338127) (lf 1867876) (lf 46731190542357)) (node (lf 29140078370853) (lf 7584210991) (lf 29140078370853) (lf 29140078370853)) (node (lf 1387137825643986964) (lf 3490073) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738501) (lf 3490145) (lf 14832738501) (lf 14832738501))) (node (node (lf 117110136316053) (lf 827491) (lf 117110136316053) (lf 117110136316053)) (node (lf 2751782919) (lf 811091) (lf 2751782919) (lf 2751782919)) (node (lf 12416524441) (lf 3309873) (lf 12416524441) (lf 12416524441)) (node (lf 696403) (lf 3375473) (lf 696403) (lf 696403)))) (node (node (node (lf 13221666949) (lf 123709622493337) (lf 3383707) (lf 13221666949)) (node (lf 6789122479188201341064) (lf 1612349146718289958) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7315267629) (lf 1153060608667254972) (lf 7315267629) (lf 7315267629)) (node (lf 4094042145) (lf 3178821) (lf 4094042145) (lf 4094042145))) (node (node (lf 92919001325701) (lf 105181121531399715726917660) (lf 1277980) (lf 92919001325701)) (node (lf 6509830173) (lf 68726792429645) (lf 6509830173) (lf 6509830173)) (node (lf 132503030849705) (lf 3350935) (lf 132503030849705) (lf 132503030849705)) (node (lf 745549) (lf 3539285) (lf 745549) (lf 745549))) (node (node (lf 46732801187861) (lf 15101321435) (lf 46732801187861) (lf 46732801187861)) (node (lf 55528894341157) (lf 1974385) (lf 55528894341157) (lf 55528894341157)) (node (lf 103366442524820) (lf 3309861) (lf 103366442524820) (lf 103366442524820)) (node (lf 6375989319) (lf 3391845) (lf 6375989319) (lf 6375989319))) (node (node (lf 1237015) (lf 57731139018789) (lf 1237015) (lf 1237015)) (node (lf 96218610196615) (lf 2105529) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094124085) (lf 3506485) (lf 4094124085) (lf 4094124085)) (node (lf 6107586579) (lf 3539313) (lf 6107586579) (lf 6107586579)))) (node (node (node (lf 4764917767) (lf 6376104027) (lf 3506559) (lf 4764917767)) (node (lf 1270064574820999186) (lf 7047258153) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 15906218149) (lf 25636487262) (lf 15906218149) (lf 15906218149)) (node (lf 175925887369248) (lf 3162443) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 82814444134824463330082835) (lf 123709890928845) (lf 131951865233436) (lf 82814444134824463330082835)) (node (lf 10805813401) (lf 139104396091565) (lf 10805813401) (lf 10805813401)) (node (lf 3557187603) (lf 3547567) (lf 3557187603) (lf 3557187603)) (node (lf 5436448837) (lf 3473751) (lf 5436448837) (lf 5436448837))) (node (node (lf 86321931657363) (lf 53332555735073) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517413531813) (lf 13577312605488510992432) (lf 99517413531813) (lf 99517413531813)) (node (lf 3422871575) (lf 3424553) (lf 3422871575) (lf 3422871575)) (node (lf 62128917192721) (lf 3539301) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 204823) (lf 130307766132933) (lf 204823) (lf 204823)) (node (lf 10920940892388331929636) (lf 8389615707) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8389107765) (lf 3424567) (lf 8389107765) (lf 8389107765)) (node (lf 1531274456545771540) (lf 3506547) (lf 1531274456545771540) (lf 1531274456545771540))))))
set_option maxRecDepth 65536 in
private def p2692074 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93e0d8824f0419 0x83a22bc2fd0639 0xbac18e445983de 0xf5e20783d688b7) (w 0x117609d80530299 0xdea22fc4170771 0x103c2064461882e 0x582232c3cb08c7)) (q (w 0xda406e810f01da 0xcbc195833106aa 0x22a233c0030652 0xb2c18d446980fe) (w 0x11b622f834888d7 0x11be18e82ed02c5 0xcec19e841b0706 0x6f2238c3bd0782))) (q (q (w 0x83a239c25904ae 0x194002447585e6 0x11e60f781fe88ef 0x102c23dc4170829) (w 0x214043800488fb 0x1206062809a88ff 0x10ac241c2190895 0x121e10d844c890b)) (q (w 0x105c1d644898856 0xe32246c3b90917 0x105c1e4448f881e 0xbd2249c4150923) (w 0xefa1fcc34107f2 0xdc224ac3e707ea 0x103c1d7449788c2 0xee224dc3cb0933)))) (q (q (q (w 0x124610683b98922 0xe441e7c3d1079d 0xdca24ec2650723 0x10141d8449f891e) (w 0x128e17583188943 0xd4a252c4170715 0x11841c543538812 0x10d40378438894f)) (q (w 0xdee1bd8160886b 0x111221cc13b029d 0x105c1f744a980de 0xdac1e383a487df) (w 0x832255c10f0376 0x64418a44ad88b6 0x1a40358446895f 0x91c1034435886a))) (q (q (w 0xdce2078372888f 0xdda258c16f0881 0x53c259c3b507a2 0x12de09d8201096b) (w 0x8041ed83f50765 0x129420a43b384fa 0x12961e883b487b7 0xf82156c2ad062d)) (q (w 0xc0c18e43e1882e 0x12e611e81bc882f 0x43a25dc2f30401 0xfbc20a436b86d6) (w 0x12ba25ec31b07df 0x116c10744bf848a 0x1306253819c88b7 0xc72261c4050821))))) (q (q (q (q (w 0x102a23ec2fd08fa 0xbf4187816108c2 0x19c02f8004898b 0x13062608160898f) (w 0x10360ce848f0819 0xe3a247c0670139 0x12b21afc35f080a 0xcec19e841b0782)) (q (w 0x9440b0837f0706 0x132620283bc895b 0xc74265c20d0836 0x94425682ed05e6) (w 0x106c202837e895b 0x133618e816106ff 0xda4267c403065d 0x63c08a44d18006))) (q (q (w 0x133c1d0418b8316 0xc3a267c1bb0006 0x4ec0a5446588ca 0x135620183a089a7) (w 0xdea26bc2510419 0xbc40b043418682 0x136609d816086f7 0x64e0c681930229)) (q (w 0xcd225cc2490971 0xf3c1304335866e 0xf061e883c0866f 0x18c0ab44db8706) (w 0xcec20d845680c7 0x15c0ff43bd877a 0xe440ce44dd845e 0x1244131439184c6)))) (q (q (q (w 0x137e1c181668923 0x832270c17f0299 0x103418744e383de 0x53424f819c881b) (w 0x11962328262893f 0xc32272c4db02c9 0x77c13242b5856a 0x1286250841089cf)) (q (w 0xed418782eb03fd 0xddc19d833d0822 0xcbc001433d86ea 0xec40ff432f8662) (w 0x53420882f30676 0x135a198c33d061e 0xcee0f781ff091a 0xb9417381cd058d))) (q (q (w 0x113c1578450858f 0x3a600c80e885cf 0xc2a1bac16b0889 0x14c22243b1838a) (w 0xd8e19f8362876b 0x10e21c2c33f0709 0xcfc1bc441180a6 0xde6268810e867f)) (q (w 0x53221cc1d10359 0xda4087433d867a 0x134625081fe86d3 0xe840dd44e98616) (w 0xf341fa83f28743 0x6b600c81ac879b 0x55a1f9c04f086d 0x125c0b044eb8236)))))) (q (q (q (q (q (w 0x13be191845089db 0x682278c1df0849 0xbb418e44f3871e 0xd2e24c834a89eb) (w 0xca619583290005 0xcae19c83af03fd 0x84219cc3f506c1 0x7bc03f846908da)) (q (w 0xebe117826286c3 0x22a27bc4e50421 0xd3227cc1ff0696 0x13ee1c7834d880a) (w 0x135a27ec2510921 0x88c10344ff83de 0xb6c13245018086 0xb6e179821084cb))) (q (q (w 0x11021a8c40706a1 0x28c0204503821a 0x28e0b684448083 0xcf60c380570679) (w 0x115a26dc4db0421 0x125c0a6450584a2 0xcf611a833c8a0f 0xcc60c382350661)) (q (w 0xc8225ec4bd05bd 0x552190c29505d2 0xa0617d83130502 0x7fa284c2cb0631) (w 0xfbc170450b846a 0x143e202841a8a1b 0x7fa1ecc4c307b1 0xc3a246c459091a)))) (q (q (q (w 0x12aa261c23509a2 0xa62268c2d105a6 0x440ac451185de 0xa52289c06d013a) (w 0x143c1f2451585d2 0x105624584148a1f 0x9aa1f3c3f507cd 0xabc18643f583ca)) (q (w 0x145e034815c8917 0xc4a288c5110421 0x1bc1044519857a 0xcd619a80028a37) (w 0x562089c1130329 0xf6c18f419581ce 0x67e165819f0a3b 0x56228fc26f052d))) (q (q (w 0xe541c944eb89d6 0xe5617e830e8727 0xf92290c50f063d 0x90410343e5880a) (w 0x149612582668a47 0x1492246c1ef0919 0xbf418d45258446 0x114c0c184368a4f)) (q (w 0x6ec26a83988a53 0x47407544d58352 0x15c19840138026 0xcc61998002823b) (w 0xfa001c32d0005 0xd94087403f868a 0x43e1b3810e865b 0x6ea0b9c38702e5))))) (q (q (q (q (w 0xe8c0dd4333873e 0xd961d281ba868b 0xbd20ddc3a70375 0xff417a436787f6) (w 0xe7e20082f4870f 0xfa17ac3ff05e9 0x103c0b9403f881e 0xd9e207836682e7)) (q (w 0xd3a1c3c405070d 0x101c196434f87a2 0xcce2038332865b 0x43a001c4090005) (w 0x100c1cc410f8812 0xe6e1f6839a8733 0xe721a2c3ed0689 0xf1c198439d878e))) (q (q (w 0xd961e383648663 0xd0a1acc38906b1 0x4f41bc43438712 0x44075413d827e) (w 0x58a1bcc15909d6 0xe8e2108389870a 0xe9616181210629 0x9f408b81c50955)) (q (w 0x3840ac43a784f6 0xe961d28310878f 0x5521e8c47108b1 0xe5c0d34015802a) (w 0x7cc0f884ce87db 0x74c08f82c287f7 0x47e189831502aa 0xdcc24c84bb0299)))) (q (q (q (w 0xb0e126841683a7 0x98a1fec0f10a3d 0x89412682c30926 0xffe0a18162849b) (w 0x8940fe407980f2 0x100e03982068803 0x101613782cb0529 0xe14203c47b08dd)) (q (w 0x122a1e9c3d30792 0x49418d440985fa 0xccc1f582ba881f 0xaee08b82ba8667) (w 0x147a20bc01f0531 0x105a091c1250246 0x9bc13c401d803a 0x6e40db81e2882f))) (q (q (w 0x6e60e38278836f 0x4020e3c2bf01d5 0xc1418d41e38016 0xd341c7819c857f) (w 0x24627d8090871f 0x101a237c51d0341 0x101e0d0838b08c2 0x6fc18583d904f1)) (q (w 0x76414c41bf856e 0x3c4137829f07fa 0x8240e781ae84f3 0x9d418543d9840e) (w 0x2440d0427583fa 0x124e1c283e88123 0x103611881830819 0xd6a200c1f10801))))))) (q (q (q (q (q (q (w 0xd7c0cc43418682 0x8b413141038206 0xe2c23081628333 0xd361a684f286bf) (w 0x55a24dc49b03fd 0x71c0aa4015802a 0x45200ac313002a 0x6ba08ac139026e)) (q (w 0x12940fe413983a2 0x14410141c787ba 0x8e40de4203834a 0xebe05b83ae8627) (w 0x12f21eec3670831 0xc4225dc2af05fa 0xbac10744bd857a 0x98c1dc820e85d7))) (q (q (w 0xee6019809c84c7 0x30c279c0870135 0xb2c18f402d805a 0x5600a811e89f7) (w 0x47e00c828301d5 0x8e04c80230139 0xe5e19483970351 0x14760ac84eb01d5)) (q (w 0xa5610984950529 0xb7224ac4950531 0x13ac08f42dd87de 0xfbe287831a823f) (w 0x13ae137829d04f5 0x88610f822103fd 0x532295c07f0421 0x5c103452d8276)))) (q (q (q (w 0xdc247452f840a 0x14c6026808a891f 0xeba299c25108e1 0x12cc0a643af84a2) (w 0x14de22f84d68a6b 0x53229cc1830729 0xe241e1453b80ae 0xf0e19284be8713)) (q (w 0x25a29ec04f06c1 0x148a29fc0c30072 0x73c1044541842a 0xd7c0ce4543840e) (w 0x4b40d0454582fe 0x152606082668a8f 0x5822a5c13b02c5 0xfa61f4854d870a))) (q (q (w 0x672256c0f10959 0x14d4100454f8162 0x15461b3837c8a6b 0xad20e4c1c90409) (w 0x1fc2a542b58302 0x48609082c48aa7 0xb92162c12f05c1 0x2dc0ce42d585aa)) (q (w 0x1556037815885cb 0x155e071806102b1 0x1304262825d0999 0x38c0aa425d85fa) (w 0xa1c08d80e88ab3 0x16419a40e98512 0x4f40a6411b8096 0x156e128845a827b))))) (q (q (q (q (w 0x15761c3841b0639 0x2421c7c38f0115 0x146a048c029025a 0x1d41e3455f8432) (w 0x128e251820e878f 0xc6a290c521052d 0x8b423c456186fe 0x158e10d82fa88f3)) (q (w 0xc52156c1750559 0x76c1364565848a 0xbf4209830e83b7 0x142628785088827) (w 0x12f20e4c1cb0391 0x5a42ab41cb8646 0x143e0b6855482d3 0x1032202c29d0809))) (q (q (w 0x7040df440d816e 0x24605c8090837f 0x6ea0e0c29f07f9 0x13621fec2250456) (w 0x3fa2abc0f1070a 0x3c414f81230682 0x7401e83308247 0x53c13e8165001a)) (q (w 0xd6c1b983d708c2 0x34c137813b06ba 0xe7a00ec0f1053e 0xcc40d382ff03e6) (w 0x240e282d90576 0xf7c13e827b074e 0x40407f801b0aae 0xcb41ce83eb003a)))) (q (q (q (w 0xa7c14c827906d6 0x4ec091826f01e2 0xe7a00ec1c101a6 0xe7a091c30703ee) (w 0xe6418081a707f6 0x69e0e283a10666 0xe7c19481f107d9 0x740d383070246)) (q (w 0x9ec0e282d9022e 0x9e42ab83df04fa 0x40400d80ff0382 0x9bc078829f0532) (w 0x45e06c814e8203 0x4e00980c10159 0x1552091c23d095d 0x5b4037851b023e))) (q (q (w 0x73c0d6411f8432 0xaf40e582870512 0x22c2368458834f 0xc3c250850a835b) (w 0xa5a0e0c2ed05e6 0xa0c0d741cb86f6 0x6c426740198032 0x6ec11381fc839f)) (q (w 0x5920f8c335072e 0x7f20f9c0810286 0x118c24c82330762 0xca41a3805a83ef) (w 0x8f603683b880b7 0x114213cc0850009 0x5fc12e428383be 0x76c133425d8276)))))) (q (q (q (q (q (w 0x204041805a83b7 0xd7c0cd428780fe 0x143418f42bb8276 0x71415984aa85b3) (w 0x12aa0e2c27d04f6 0x6f2159c25304aa 0xcc41ab42ff83ce 0x1fc0d6432d81ba)) (q (w 0x7c0ea84ce835b 0x98400681a3007a 0x7fc0fe820d08b2 0x107c24c84c9079e) (w 0x9440f784190836 0x986069814e83ab 0x52c0a6800b0659 0xcce0be853a865b))) (q (q (w 0x11aa1a0c0f109b1 0xb2c25d435785fa 0xd7e230834086bb 0x25a07fc0ff06b6) (w 0x34143406780ce 0x1fc203400d83fa 0x84a143c2510176 0x36a109c2510a66)) (q (w 0xd7206dc27b034a 0x34c07f435b853a 0x144207fc29f01e2 0xc7a1aec1b30106) (w 0x1fc29984750746 0xf4196437b84a2 0x4ec1a0814d02c6 0x136415a848b01ea)))) (q (q (q (w 0xcfc1c282fd02fe 0xd5c20c84630842 0x11d414984cc856b 0xdec12885330426) (w 0x1074235421380fe 0xe8a196c2fd07ce 0x1fc22b847108ea 0xd0424b814a8733)) (q (w 0xf6c0cd439d8276 0x69413e439f86ae 0x8cc18540d581aa 0x1ec03e83348617) (w 0xb2c28a846a80f7 0x7de0f781f680fb 0x19a1d1c2e9052d 0x3f426c4067806e))) (q (q (w 0x3d41ae40fd8336 0xe9e05e854686bb 0x1ec19a81b30421 0x68c0dc81fc80f7) (w 0xec612c81bc8373 0x8da015c0b90055 0xc321a2c345078a 0x70c1cb43b98572)) (q (w 0x75c00484d487b7 0x11641108211011a 0x7bc0ff82010386 0x846149831e8013) (w 0x95417e81f70375 0x35c0a8422184a6 0x6c01543eb82f6 0xae0c083b88037))))) (q (q (q (q (w 0x6ea003c00703c5 0xc7c18e81d90606 0x4ec067846683b3 0xe6c0d440cf81a6) (w 0x6a60e18237078a 0x78e11982270741 0x8de2268245086d 0xc1e1b4830707f1)) (q (w 0xe6e0ff83db0401 0xffa0a3c14707f1 0x9e404c43b98102 0xf6e137827a878b) (w 0xe604b80390849 0xfb60bb817b06d5 0xffe21680530891 0x101e2228057086d))) (q (q (w 0x107605f80c50875 0x108e05f80c30845 0x52a216c0bd09cd 0x133a224c17b01ae) (w 0x21c04b4467834a 0x14419a446b8062 0x9bc0dc446d808e 0x25a238c3d70932)) (q (w 0x25e0218057083a 0x66a08cc1190295 0xb3c16f414b881e 0x103e018800485bf) (w 0x70c0078273072d 0x2620e1c201029e 0xb82139c0c90436 0x8bc24d42e1879a)))) (q (q (q (w 0x130a1cbc1ef075e 0x8021e6c2fd0306 0x36e24c83d701b6 0x11d60f783cd086d) (w 0x116224dc3250ac9 0x11a21dec251077a 0xd2e0f782010696 0x14aa09bc1370219)) (q (w 0x68c1a24495892a 0xf2c23881d88943 0x93412881d509fa 0x2dc11781ef075e) (w 0xf5c0dc81d88957 0xf2c17483350932 0x75427e831d00aa 0xe5c1d7824d04a2))) (q (q (w 0xba605b822f03de 0xc76128853308b1 0x12641a783c10011 0x145a1e5c37d0706) (w 0x62c2ac44c38322 0x42e085810d024e 0x1202086c06902b1 0xbea093c031010e)) (q (w 0x135615484cf864e 0x8d4274804302b1 0x7bc21b82e705fa 0x139e10d84d504e2) (w 0x1b4093c1270009 0x139c22944e980c2 0x8c13c410d821a 0xf12285c09909cf)))))))) (q (q (q (q (q (q (q (w 0x38427480c508d6 0x4da086c21b021a 0x11f418741378552 0x5d4226822d04a2) (w 0xf1617e806902ba 0x5d421280bd08c9 0x1dc00280630a7e 0x8b412883bd08d6)) (q (w 0xf14070844d017e 0xf16034810d05fa 0xef4040808305d1 0xcd2274c437089a) (w 0x93e12781bb06ba 0x43608683c509d1 0x114a1e2c037081d 0x38c0ac410d821a))) (q (q (w 0x1a4274c44f081f 0x10c23a450d821a 0x114c086850d09d2 0x9340ea84fa821b) (w 0x10dc228822f016e 0x49a23ac44d04a2 0x4dc0c541278436 0xaa419182fb012a)) (q (w 0x49c261815508ea 0x1b60ac806100da 0x113a04ac39307ed 0x71c13e406d80da) (w 0x62e062809c826f 0x121c19282fb020a 0x6cc19a4105889a 0x12ac24880550092)))) (q (q (q (w 0x94411780b7072e 0x55c0c88437020a 0x156086806d03de 0x49c21b83970899) (w 0x154021806900c2 0x113c086806d01c2 0xf14071810a80ab 0x43402a82a702d2)) (q (w 0x8841ac80da80ab 0x12ec1cc84190256 0xb9c17e82cb0636 0x9bc215845308a2) (w 0x1fc1de406d83de 0x7ac21240db889a 0x2e412580ab04d2 0xe3c1cc8437015e))) (q (q (w 0x10c0ba81ef079a 0xc9c215845300fe 0x3ec036815902aa 0x1b60ac804300aa) (w 0x2ae21580db08a5 0x1b602a844f00da 0xf5406dc47b0635 0x58a082c2cb09d6)) (q (w 0x6c295410b86fa 0xd3c1e0808b011a 0xbf4082401b80fe 0x78c0d181368117) (w 0x144236832f0376 0xb9c045408d808e 0x1b4066845308a2 0x13241f2835c8117))))) (q (q (q (q (w 0x954129841b011a 0xb1c16483990636 0x55c21b8189022a 0xbf40f78043009e) (w 0xbd2046c26f08a6 0xd0c03d81430036 0x11640d882530376 0x1fc07d81ef0a56)) (q (w 0x134418d407b85fa 0x9ec0a082270572 0xf5c1b3841f03fe 0x1ec1dd83c10932) (w 0x2341d981a3034a 0x10ac22982fd04de 0x7bc04582a9064e 0x1b406f80cd00aa))) (q (q (w 0x1b602a80ab089e 0xbea03dc19102ad 0x236154808b8646 0x2ae02780b10695) (w 0x13e02783c3086d 0x6ec23083b90669 0x87c12a83490366 0x6b4234836109f2)) (q (w 0x69403f81ef0162 0xf0c21b80ab0346 0x107c27d40cd809e 0x114412884590782) (w 0x33410e844d011a 0x1540fc842b00fe 0x10e202ac44f00da 0x5641458289002e)))) (q (q (q (w 0xa9c036c0e3002f 0x1560fc8055019b 0xc140a083dd057d 0xba4041826281bf) (w 0x7bc1178049016e 0xe0c03c404984a2 0xc7203cc3350036 0x3cc14b410580fe)) (q (w 0x154222410d859a 0x79c01d405582d6 0x1e401084de8077 0xd0c058853d0036) (w 0x6940fd81bb068a 0x6e03f81ef0346 0x1522010c34d011d 0x1542224079848a))) (q (q (w 0xf9c20f832080ab 0xb4410683bf0782 0x1352047c1b104aa 0x1a403d41278436) (w 0x6e129801a80f7 0x12da066c16b0199 0x52c09e412b81b2 0xcfc0a883eb01b2)) (q (w 0x74c1c68419076e 0x9bc1fc40d98402 0x4ec0f7848b0816 0x86c2738272826f) (w 0x1401884f2827b 0x10fc247813d00be 0x86c12d811d083a 0x5fc09b805480bf)))))) (q (q (q (q (q (w 0x4a416f411d80aa 0x15408e805e8253 0x125c2a9405f85fa 0xbf409b411d88ba) (w 0xeb209bc05502fe 0x4f610083b3028e 0x51e12a81b10529 0xf040a6835d0235)) (q (w 0xe0c1b9822107ce 0x58c1e8837d0702 0x220a5c13b02fe 0xddc22f834f094a) (w 0x1142004c45d06e2 0x220a8c055056a 0x542004c05300fe 0xe520a8c453064e))) (q (q (w 0x5fc0abc25108fa 0x5a6226822d00aa 0xfbc28f415182a2 0x71e02b83968313) (w 0xcca0a8c15108a5 0x74e09d84dd0966 0x49a0f3c1e904d9 0x1fc0a5412782de)) (q (w 0x114c09380550856 0x17c15a8454824f 0x5bc10d82fb054e 0x10c202fc15100aa) (w 0x49c02f8055056a 0x4dc228405f88a6 0x49c02a817f0012 0x114c0b4845300be)))) (q (q (q (w 0x17e0d981ce8013 0x4341b580d70389 0xd9c1f38365060a 0xefc115822507ae) (w 0x116424681470776 0x9bc09d825103de 0xc0c12740d78596 0xd9c26483e5022e)) (q (w 0x106420d833f08e2 0x9440f784fb0842 0x35c040826f0276 0xe6c007820081af) (w 0x4361b98499029e 0x49e05e81310341 0x894050835106a9 0xfc0bd817701ba))) (q (q (w 0x53c0ff80010102 0xdcc24c810d029a 0x60f781d30276 0xccc10084a103fd) (w 0x119a01fc3730932 0x3c0d440a18346 0xccc0a7820103fe 0x58c1be83730932)) (q (w 0x4aa06ec13b03de 0xa4c29b412b834a 0x7540fe831f075a 0x23c1fe413783de) (w 0x46c0f784d9026e 0x4de02a831d0106 0x7f427f822b03b1 0xe1424c83c10842))))) (q (q (q (q (w 0x51e0f7837d0706 0x4dc16184150801 0xc74041811b028e 0x23c0dd413780aa) (w 0xe2422c414783de 0x2f424e81268297 0x9bc0798306824f 0xe1419f81610892)) (q (w 0x54609d83b7075a 0x13fa093c1df024d 0x136422f847b0422 0x8041db83ad070a) (w 0x5440ff416983de 0xbb409e80d882a3 0x36609f80a105e2 0x6ec1b482b10251))) (q (q (w 0xcfc08b8335065e 0x14d41db817b02ee 0xfc1f880a10402 0x70c2ae40a181b2) (w 0xfc08540d983fe 0x4ec0f7825504a6 0x3d40d984f68217 0x107c0db833681eb)) (q (w 0x51c12682c3017a 0xeac09b81a303f6 0x37208bc0550236 0x4c40cf40dd84a6) (w 0x64c08a82d48253 0xa9415e8519031a 0x4de09d814a822b 0xc94226413d80fe)))) (q (q (q (w 0x3720a3c009027f 0x63603f810b8216 0x220cfc251028d 0xb8421641a189de) (w 0x4da0d4c1df0262 0xe20dbc055033e 0x108c0b780770086 0x71c0cf81a1024e)) (q (w 0x49e0db8055028e 0x13ec06b810d0831 0x49c06bc13b03de 0x204041819f0342) (w 0x10ac02a8147036e 0x49e02a819f027a 0x51e1ff80790851 0x9aa046c08d08a1))) (q (q (w 0x8dc133419f8436 0x12240a3841d089a 0x240a2824b04a2 0x15402b8053024e) (w 0x14020843a828f 0x26401b80310436 0x10c0b7841d012e 0x52c03b842b00ae)) (q (w 0x51c02a80530276 0x2f40ba8390812f 0xff422784250a32 0x20c08d81170a7e) (w 0x114418e808f00ee 0x49c00481ef02de 0x25c0a380550086 0x45425c84bc817b))))))) (q (q (q (q (q (q (w 0xc740418117089e 0x2405e84310852 0x1540298057024e 0x4da05ec097028e) (w 0x1094063803900ee 0x5bc21b82cb0352 0x51c02a80570086 0x14c21580bd012e)) (q (w 0x1224046403980aa 0x10ac004808902de 0x2340c6813c811b 0x2401c830900aa) (w 0xff40a881ba811b 0x5a419a832f0346 0x20c12881ef0256 0x138a04bc31d0102))) (q (q (w 0xeec20c84d90422 0x23c04b800106fa 0x94401c80fb03de 0x154046831d0106) (w 0xf8c20c807c811b 0x20410580a1021a 0x954129810b0106 0xe4004830903de)) (q (w 0x1f602a813b011a 0x43406c8303007d 0x108420c833f0932 0x20c04084fb011e) (w 0xc240f7807d0296 0x4ec04680390012 0x20406b400980aa 0x24128831d0106)))) (q (q (q (w 0x2602a8039011a 0x40201cc16f0855 0x344067403f87c2 0x236272820e80fb) (w 0x7fa047c08301e9 0xd8c01f40a1896a 0x34c13d83df07aa 0x104201fc13b04de)) (q (w 0xdf41e5837301a6 0x2f6029807f0aa6 0x23604180ef0119 0xce41f380d50201) (w 0x9bc1be838107ae 0x135a063c13b01a6 0xdc422f847b03b2 0x7bc095814f066a))) (q (q (w 0x9441e880810276 0xa7c0638340819f 0x34622280c7889e 0x146206ac29f07b5) (w 0xa8c19182bd01d2 0x13d2068c44101a2 0x7fc1d6847b04a2 0x2860f780a103de)) (q (w 0x35e2ab842109f5 0x66a063c0c70881 0x92418840d9871a 0xe1403e40e98582) (w 0xcec24683b7003e 0xc5411181ff0142 0x9440f7817502ee 0x204086838d0336))))) (q (q (q (q (w 0x7bc09d831d0106 0x9c42208451025e 0x5f424d8436803f 0x4341c6819b02ea) (w 0x7bc1e8808d0102 0x5f406c407d8276 0x2040418437021a 0x1f412580dd00f2)) (q (w 0x1144226812f0276 0xc240f780bd0912 0x344063801f04e2 0xd7c1c5401f8882) (w 0xdfc26c40798336 0xfb416780ed063e 0x7bc0a4808d0662 0x1e4128804b00b2))) (q (q (w 0x1e62208451025e 0x99c0ee824b05b1 0x32413682a10596 0x10ac21b8237025e) (w 0x12242208451089a 0x7c029805700f2 0x97c195401f81a2 0x13ec16c846f0832)) (q (w 0x14e09782a10596 0x94422080d708a1 0x34400f8325089a 0x1084178854c803f) (w 0x7c22240798a42 0x1f60c98314803f 0x1f2046c0950335 0x5ac2074095848a)))) (q (q (q (w 0x2f611a81c08143 0xfa063c2a3034d 0xfec0f8403f853e 0x9fc29781ae81a3) (w 0x85410281d105f6 0x35e19282410622 0x88c11784af086d 0x3761cb843681b3)) (q (w 0x92c13481cd05fd 0xc5c04883d1084a 0x8dc0c881230182 0xc742268325086e) (w 0x3c40b3409180fe 0x2c4234834908c2 0x14a048c07f0122 0x13ea029c1ef04a2))) (q (q (w 0x37203cc2cb00f2 0x3b60b680dd80f6 0x9c05a812d0205 0x21c0168481084a) (w 0x3ac0ac8061000a 0x5d40c780c50a26 0x113425f8015086e 0x3c414f80ed0912)) (q (w 0x7e419180c7089e 0x7c048842b02da 0xb140ba808c802b 0x9ac15581dd0502) (w 0x113412582fb018a 0xb2c02980790912 0x10ac0b680f10542 0x54228812f0122)))))) (q (q (q (q (q (w 0x14c2264027803e 0x542288027064a 0xa6c00440158882 0xc74085813c804f) (w 0xb6184844500fe 0x5a413b81b5019d 0xc740418251012e 0x136414884d680a7)) (q (w 0x14c000837d0776 0x20c07d81ef0012 0x4fc17d4001863a 0x424480390013) (w 0x111400a802d004e 0x13e40eb801a8003 0x2c4055853d035a 0x33422783c3086e))) (q (q (w 0xc2403f831d089a 0x6e07d81ef03f2 0xb6215816b01b9 0x6c01684890011) (w 0x54013800102d6 0x260b785628003 0x13da00ac4930531 0x6e03f849505e2)) (q (w 0x8601480b90041 0xa622681050855 0x122016c16d00f5 0xb421b844f053e) (w 0xb622081f9018e 0x114407882a100f1 0xb4220803984a2 0x4014801f089a)))) (q (q (q (w 0x1261f9842a805b 0x9140c8801302b5 0x86c1bc818a8027 0x10c009804902da) (w 0x4e00f802d0002 0x964056803b04d1 0x39c16081bd0182 0x48c0ad831701ca)) (q (w 0x12419282450322 0x7c01680010086 0x314285403b8026 0xec0b681950436) (w 0xb400080430026 0xed42154013803e 0x104002401f8002 0x2fc03b806708d6))) (q (q (w 0x10c2268407063a 0x4c00f800102de 0xc940138008805b 0x7e009801f005a) (w 0x13f423d828d063d 0x10dc1d780b70792 0x7bc191807b01b2 0xa74228402d84a2)) (q (w 0x33402a844f005a 0x5ac0a281f9089a 0xa6014801f0026 0x9c02780090855) (w 0xa4192801f0002 0x95c13340018026 0x7241d240138476 0x6f200fc24104da))))) (q (q (q (q (w 0x9b40ed81c90026 0x9e03284468027 0x156a014c0010895 0xdfc22d402d80fe) (w 0xee128854b0a66 0x106194834700b9 0x812024c11f05f5 0x13e188852f0272)) (q (w 0xd8c19f800704c1 0x34c01f80d507be 0x1e078813b053e 0x5201fc2f9009d) (w 0x5627b816505de 0x12610c816d0091 0x1fc00d82f30029 0x141c2a9401581e2))) (q (q (w 0x13e12083148037 0x102029c2a108a1 0x1fc298400b8016 0x84c29982ea80bb) (w 0x9e2030c25100fe 0x32c13440338066 0x8c40c3846480cb 0x78c114804080cf)) (q (w 0x622020c32f0742 0x5e4159407781e6 0xcc21240798302 0xce04e80990046) (w 0xe7200dc13b0035 0x150c0d7407b81a6 0x21e11c82668107 0x812046c13b0a89)))) (q (q (q (w 0x6410440918486 0x20c2af40198a86 0x8fc0f340838432 0xc9c15182fa812f) (w 0x2b612182068157 0x88c1188435040d 0x79418940b583f2 0x25c239819f04ce)) (q (w 0x31e19380c50436 0x1012004c2a70011 0x7d42a840cb865a 0x72a066c14303e6) (w 0x105a067c38507ca 0x106a069c2af053a 0x33e18d8421019e 0x11da06ac2510731))) (q (q (w 0xbf4033407180e2 0x10dc034842a80cf 0x5bc2194069888a 0x57c1c340d98886) (w 0xbf424281ef08b2 0x9bc20d84c904a2 0x694053805a81bb 0x7f4187803d0292)) (q (w 0x8b40d981ff070e 0xa640f7819908b2 0x10642318499090a 0xf3c20d83e50992) (w 0x9d201ec26f083e 0xf424281ef045a 0x126412882fd01ba 0x2f201ec41908c6))))))))) (q (q (q (q (q (q (q (w 0xca02bc33d00ae 0x7ac0324033890a 0x136c0b3405b8446 0x13a032c1ef00fe) (w 0x85404840a7864a 0x15e0c380568123 0x20a01fc2f7007d 0x4b4010408380de)) (q (w 0xce04480328043 0x44a05ec00108a5 0x149426640dd8222 0x86c09d80f1098a) (w 0x31419382fd0882 0xf3403440e582fe 0x7bc289851d0086 0x5b402480ab0896))) (q (q (w 0x22406280e5088a 0x422983270436 0x135419380490896 0x20a062c16d0436) (w 0x154004844b078e 0x5b410d82fb0536 0x1b42274009888a 0x112c02a829b053a)) (q (w 0x1114193845102da 0x102406d840a80ab 0x2b40508529089e 0x86c165805500de) (w 0x114c17e832708a2 0x1202ac445064a 0x574011809d0022 0x14a403180690192)))) (q (q (q (w 0x86c04481750306 0xc94229844502da 0x154220812f073e 0xc94193845308a2) (w 0xb2c17e80ce8023 0x314000845108a6 0x1104024844b01e2 0x4417d80090536)) (q (w 0x26222821b02da 0x3f2008c257010d 0x11fa011c3850726 0x58a024c099047a) (w 0x156230845f05b6 0x18e2108393074d 0x1412034c0bf0139 0x9407c406380c6))) (q (q (w 0xcfc01184d2804b 0x1b60a281708047 0x1382037c0090855 0x3423c40878276) (w 0x10640bf8499063a 0x8b40f7850502ae 0x1260618048801b 0x992014c02908a5)) (q (w 0xa0c21340a187a6 0x31617e840c815b 0x11e023805101a1 0x14617e85610a95) (w 0x3260c281190619 0x59a068c13b093d 0x1cc22240db81e6 0x3960ac844480e7))))) (q (q (q (q (w 0x1112073c1530889 0x384222407580ea 0x38e071844481c3 0x1112075c50f0889) (w 0x5c22240ed82aa 0x20e0418444802f 0x1112024c0490889 0xfc17d40ef8806)) (q (w 0x3ce078825c807f 0xe8a07ac0a301c9 0xe8a07cc2ed07d2 0xb2c1c080cf07ce) (w 0x3c406740fd89b2 0x6600c80f4819f 0xb2c22f847b0945 0x5f406840f584a2))) (q (q (w 0x3600680bc81a3 0x12080c5090809 0xbe2208035005e 0xfa01ac501061d) (w 0xb7418d403f897a 0x38e07184408207 0x1102056c4f10159 0xd429640318062)) (q (w 0x2f201ac37308c6 0xb4c03b410583ee 0x42e25882fa80ef 0x1102086c2a90881) (w 0xa942204111854e 0x45609a84408227 0x110201bc0370881 0x3dc22040e181c2)))) (q (q (q (w 0x45e1ba844081ef 0x1102083c1070881 0x3ec03641098212 0x43410d84ce80db) (w 0x60c0ab40fb8962 0x2e40ce4119801a 0x12a400c82fa8237 0x43408540198146)) (q (w 0x38c075410b8646 0x26c01884c681d7 0x3c407e40998132 0x441d8409b8542) (w 0xc401b800481fb 0xc040a08172800b 0xdb41a9810f013e 0x21400240318266))) (q (q (w 0x5fc0114037813a 0x21601a84188047 0x1e00382ad00f5 0x104a04ec2cb0205) (w 0xb92011c17f0046 0x94281409f82fa 0x7421e4025820e 0x5ec0bb817d07ce)) (q (w 0x3c41a084c10702 0x954080401d8276 0xc2080c2fd0362 0xdcc23180450192) (w 0x1441be801b024a 0x4ec03f85530576 0xc6200dc2fd02fe 0x127404f40318996)))))) (q (q (q (q (q (w 0x1fc2154045816e 0x134068405181ea 0x2bc21b842b009b 0x9440338436815f) (w 0x2b4022406788a6 0x113421b82510186 0xd2402e4045815e 0x114421580b300a2)) (q (w 0xca028c44d086e 0x26c02181290962 0x94405b817d01a2 0x19c21b800108a2) (w 0x1442268437016e 0x2c40264001808a 0x1b404980128087 0x85412080d70a82))) (q (q (w 0x112c06b84b1064a 0x10ac15a8453017a 0x10dc22880430002 0x1600280688003) (w 0x422009c0610899 0x10e088807d022a 0x9c258806b0009 0x405e84850856)) (q (w 0xdc04c40058026 0x3640358219017e 0x400980050866 0x1622880290136) (w 0x7e02780a9003d 0x7b4142802f0085 0x76c13680e90122 0x25405480f70622)))) (q (q (q (w 0xc94122801f014e 0x15040388215004e 0x7c035806c803f 0x112c22980d70a82) (w 0xad400080bd000a 0x2e400d400188a2 0x1fc1cc808d04a6 0x3c42768086800b)) (q (w 0xb4226401b8276 0xe0c1c283c10842 0xd41be401f8aa6 0x9e0bf855305fa) (w 0x43410a8241007d 0x7c22584530002 0x9e10a8026805b 0x7e00f802d0896))) (q (q (w 0xb605e817f0239 0x1fc046401f803e 0x400f832308a6 0xbc0588004805f) (w 0x7c19182d708a6 0xfd40de40058002 0x85404b801101fa 0x112c06b844c8023)) (q (w 0x113200fc0bd08a6 0x1b4030801f004e 0x112a002c089000a 0x42002c005005a) (w 0x6c401840118182 0x42013c25505a2 0x2c2694011864e 0x212005c13b029a))))) (q (q (q (q (w 0xb622b817f05fa 0x14215810b08a5 0x14215402f8002 0x944016802e8063) (w 0xb62258005090a 0x146418a82470879 0xe2c04f800b02ea 0x2041be846106e6)) (q (w 0x12b401d81610366 0xb407880050276 0x72005c0010646 0x1c03d8197048e) (w 0xc8c005827101fe 0x3cc229802d0002 0xc2003c44b005a 0x1c2268001018e))) (q (q (w 0x15c00640078896 0x2e2268007017a 0x12c02c82330081 0x4ec00d8023011e) (w 0x2c000803101f6 0x2f417e81ef004e 0x3ac000c005000e 0x120c1918018800b)) (q (w 0xe4003c00103f2 0x85c291400b800a 0x4254800b089a 0x29a005c42b08a6) (w 0x42a080d701ce 0x34009800a801b 0xb2c067400b88a6 0x9200dc431001b)))) (q (q (q (w 0x6ac06e812105c6 0x394145828900e6 0x45c08880ed05f6 0x4005830901c6) (w 0x4c002842a803b 0xca002c01d042a 0x421580a30846 0x18c0fc80a500e6)) (q (w 0x31421b401d8002 0x90c077401d803a 0x6421540238002 0x400e844d064e) (w 0x6401180128033 0x153a011c00b000a 0x10dc2948167094e 0x8c012c07f01e2))) (q (q (w 0x2c00283090032 0x85400984848033 0x2a00cc1f90032 0x2400d4023803a) (w 0x14011844d00a6 0x400c800b05fa 0x10841ab84508013 0x1fc0788167070a)) (q (w 0x1400c80090016 0x26000806e800b 0x32005c0050895 0xa8407c400d8542) (w 0x36165800d01e2 0x6605e822d0231 0x2f4005401b8016 0x45c08880168017))))))) (q (q (q (q (q (w 0x8e000800501c6 0x1ca016c00101c9 0x4073402f8002 0xce00080748063) (w 0x20a00bc001002d 0x405a40358002 0xe600080a2806f 0x12a201dc0010091)) (q (w 0x408b403f8002 0x10e00080e28083 0x5a000c00101c1 0x6c22640178082) (w 0x121c01c80aa808b 0x114421580450036 0x126408280468037 0x59c0d9837d0796))) (q (q (w 0x5a01cc07f00ca 0x5e0898043000a 0x7bc01380f10071 0x6c00282710896) (w 0x1144005801705fa 0x140068022800b 0xb2005c44f000b 0xf62000c0330002)) (q (w 0x4340454017805e 0x114c22884850082 0x5a00dc013017a 0x10a200bc0050002) (w 0x10a2011c231006e 0x106423180350a72 0x8c000825108ae 0x60028041002e)))) (q (q (q (w 0x410c803d085d 0x6c002825108ae 0x112a000c01b01aa 0x600080058032) (w 0x114c22880070855 0x7400040078026 0x1400380d5000e 0xa1c050837a8003)) (q (w 0x412880bb00fe 0xfc01d8424800f 0x12140d4842b0082 0x7e4128829d0596) (w 0x1e003800b0002 0x14003800d0001 0x43417d4001889a 0x2400040058082))) (q (q (w 0x2615b830a800f 0x1540b382930a4d 0x4ca009c46108f6 0xd940cd836f0236) (w 0xf5401581b900f2 0x4c1c5840b075a 0x1fc005826f00ee 0x94c12a81ef05fa)) (q (w 0xa3403240178732 0xe1406d4019851e 0xc6c06f84210566 0x102c01580090032) (w 0xbf403f826f0026 0x5c1cc81ef0016 0x11c4101805e8013 0x3340b3837d0932))))) (q (q (q (w 0x9bc14f801501e2 0x7a009c1ef00fe 0x112a00ac04104b6 0xc9c00282150012) (w 0x160008015000e 0x9040278031040d 0x2610a832701ae 0x400480110049)) (q (w 0x4a004c007000a 0x92c129842500b6 0x112c01283990042 0xc240028001064e) (w 0x1c03f800b05fa 0x1622880090052 0x10406b4007801a 0x3c00140098002))) (q (q (w 0xee4069827b0752 0x6fc1c283d703c2 0x27421084190262 0x412d831b06b6) (w 0xb2c08082af05fa 0x1406581b304de 0x142298001853a 0xe003800b0012)) (w 0xa400580010009 0x6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2692074 : (runProg 5 (evenMask 217) (s2692074,get4 s2692074 0) p2692074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  intro h28 h32 h36 h44 h58 h59 h64 h79 h100 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4053 u36 36) u91 91) u100 100)
  have u43 := (R (R (R Z4104 u36 36) u100 100) u107 107)
  have u51 := (R (R (R Z4107 u36 36) u100 100) u115 115)
  have u63 := (R (R (R Z4113 u36 36) u100 100) u127 127)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have good : Claims4 f s2692074 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2141 u44 44) u58 58),Z3841,(R u1 Z5 1)⟩,⟨(R u43 (R u27 Z528 27) 43),Z2580,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1013 u28 28),(R u57 Z3112 57),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u32 Z1515 32),Z3577,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z2287 37),Z3886,(R u1 Z104 1)⟩,⟨(R (R Z642 u5 5) u15 15),(R u51 Z2654 51),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,⟨(R u85 Z1111 85),(R u63 (R (R Z3237 u31 31) u59 59) 63),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z3665,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2367,(R (R Z4022 u36 36) u100 100),(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 Z807 79),Z2796,(R u79 Z807 79),(R u79 Z807 79)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3341,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u37 Z1907 37),Z3722,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z488,(R (R Z2456 u44 44) u64 64),Z488,Z488⟩,⟨Z923,(R Z2884 u64 64),Z923,Z923⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z3512,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨(R Z2033 u36 36),Z3784,(R Z2033 u36 36),(R Z2033 u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2167 u105 105) u122 122),Z3868,(R u1 Z39 1)⟩,⟨Z565,(R (R Z2589 u113 113) u122 122),Z565,Z565⟩,⟨Z1038,Z3158,Z1038,Z1038⟩,⟨Z1532,Z3613,Z1532,Z1532⟩⟩,⟨⟨Z158,Z2339,Z3918,Z158⟩,⟨Z709,(R u124 Z2691 124),Z709,Z709⟩,⟨(R u32 Z1191 32),Z3317,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3690,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨Z466,Z2375,Z4041,Z466⟩,⟨Z816,Z2806,Z816,Z816⟩,⟨Z1294,Z3432,Z1294,Z1294⟩,⟨(R u101 Z1932 101),Z3758,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z497,Z2485,Z497,Z497⟩,⟨(R Z930 u81 81),(R u57 Z2923 57),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1434,Z3521,Z1434,Z1434⟩,⟨Z2051,Z3792,Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3876,(R u65 Z64 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R u51 Z2604 51),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R (R Z3205 u122 122) u125 125),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1545,Z3618,Z1545,Z1545⟩⟩,⟨⟨Z175,Z2345,Z3936,Z175⟩,⟨(R u32 Z789 32),Z2765,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u32 Z1202 32),Z3322,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u51 (R u43 Z1782 43) 51),Z3710,(R u51 (R u43 Z1782 43) 51),(R u51 (R u43 Z1782 43) 51)⟩⟩,⟨⟨Z474,(R u63 (R u43 Z2388 43) 63),(R (R Z4110 u36 36) u100 100),Z474⟩,⟨Z897,(R u63 (R u51 Z2823 51) 63),Z897,Z897⟩,⟨(R (R Z1314 u28 28) u58 58),Z3441,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 Z1937 101),Z3763,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z503,Z2541,Z503,Z503⟩,⟨(R u51 (R u27 Z945 27) 51),(R u57 Z2927 57),(R u51 (R u27 Z945 27) 51),(R u51 (R u27 Z945 27) 51)⟩,⟨(R (R Z1441 u91 91) u96 96),Z3563,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u57 Z2070 57),Z3827,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z2265 124),Z3882,(R u65 Z71 65)⟩,⟨Z614,(R (R u51 Z2618 51) u59 59),Z614,Z614⟩,⟨(R u21 Z1083 21),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z3635,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩⟩,⟨⟨Z184,Z2356,Z3950,Z184⟩,⟨(R u32 Z794 32),Z2771,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1221,Z3331,Z1221,Z1221⟩,⟨(R u37 Z1879 37),Z3716,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨Z479,(R u79 Z2417 79),Z479,Z479⟩,⟨Z903,Z2863,Z903,Z903⟩,⟨(R (R Z1338 u89 89) u122 122),Z3496,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u37 Z1970 37),Z3778,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u27 Z515 27),(R Z2562 u58 58),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u124 (R u123 Z3088 123) 124),(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R u32 Z1504 32),Z3570,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2117,Z3833,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z2143 u44 44) u58 58),Z3854,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u43 (R u27 Z532 27) 43),Z2583,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1014 u28 28),(R u63 (R u57 Z3117 57) 63),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u32 Z1516 32),Z3578,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u65 Z116 65),Z2329,Z3896,(R u65 Z116 65)⟩,⟨(R u79 Z645 79),(R u124 Z2684 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u21 Z1130 21),(R u124 Z3301 124),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1729,Z3666,Z1729,Z1729⟩⟩,⟨⟨Z459,Z2368,Z4032,Z459⟩,⟨(R u79 Z808 79),(R Z2802 u117 117),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3359,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u37 Z1910 37),Z3724,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z491,(R (R Z2458 u44 44) u64 64),Z491,Z491⟩,⟨Z924,Z2900,Z924,Z924⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z3515,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R Z2034 u36 36),Z3786,(R Z2034 u36 36),(R Z2034 u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u43 Z2188 43),Z3873,(R u1 Z43 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2591 u113 113) u122 122),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1039,(R (R Z3179 u58 58) u64 64),Z1039,Z1039⟩,⟨Z1533,Z3614,Z1533,Z1533⟩⟩,⟨⟨(R Z164 u36 36),Z2340,(R (R Z3928 u36 36) u100 100),(R Z164 u36 36)⟩,⟨Z716,(R (R Z2696 u100 100) u115 115),Z716,Z716⟩,⟨(R u32 Z1197 32),Z3318,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1755,Z3696,Z1755,Z1755⟩⟩,⟨⟨Z469,Z2382,(R (R Z4103 u36 36) u100 100),Z469⟩,⟨Z818,(R u63 (R u51 Z2811 51) 63),Z818,Z818⟩,⟨(R (R Z1310 u28 28) u58 58),Z3433,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1933 101),Z3759,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z498,Z2486,Z498,Z498⟩,⟨(R Z932 u81 81),(R u57 Z2924 57),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u124 Z1435 124),Z3524,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2057,Z3810,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3879,(R u65 Z67 65)⟩,⟨Z603,(R u51 Z2613 51),Z603,Z603⟩,⟨(R u85 Z1066 85),(R (R Z3206 u122 122) u125 125),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1546,Z3619,Z1546,Z1546⟩⟩,⟨⟨Z178,Z2346,Z3938,Z178⟩,⟨Z790,Z2766,Z790,Z790⟩,⟨Z1205,Z3325,Z1205,Z1205⟩,⟨(R u51 (R u43 Z1785 43) 51),Z3712,(R u51 (R u43 Z1785 43) 51),(R u51 (R u43 Z1785 43) 51)⟩⟩,⟨⟨Z475,(R u63 (R u43 Z2394 43) 63),(R (R Z4112 u36 36) u100 100),Z475⟩,⟨Z898,(R u63 (R u51 Z2824 51) 63),Z898,Z898⟩,⟨Z1326,Z3443,Z1326,Z1326⟩,⟨(R u101 Z1939 101),Z3764,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z504,Z2551,Z504,Z504⟩,⟨(R u51 (R u27 Z954 27) 51),(R u57 Z2928 57),(R u51 (R u27 Z954 27) 51),(R u51 (R u27 Z954 27) 51)⟩,⟨(R Z1470 u31 31),Z3564,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u57 Z2074 57),Z3829,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z2268 124),Z3883,(R u1 Z92 1)⟩,⟨Z616,Z2647,Z616,Z616⟩,⟨(R u85 Z1107 85),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z3637,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),Z2358,Z3952,(R Z296 u69 69)⟩,⟨(R u32 Z796 32),(R Z2777 u53 53),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3333,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3718,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z480,Z2435,Z480,Z480⟩,⟨(R Z904 u17 17),Z2869,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3508,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u101 Z1986 101),Z3780,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u43 Z516 43),(R Z2563 u58 58),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z989,(R u124 (R Z3104 u122 122) 124),Z989,Z989⟩,⟨(R u32 Z1511 32),Z3572,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2135,Z3835,Z2135,Z2135⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z2164 u105 105) u122 122),Z3861,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z539 79),Z2586,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1031,(R u63 (R u57 Z3118 57) 63),Z1031,Z1031⟩,⟨Z1518,Z3579,Z1518,Z1518⟩⟩,⟨⟨(R u65 Z117 65),Z2330,(R (R Z3906 u36 36) u100 100),(R u65 Z117 65)⟩,⟨Z671,Z2686,Z671,Z671⟩,⟨(R u21 Z1133 21),(R u124 Z3302 124),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1732,Z3668,Z1732,Z1732⟩⟩,⟨⟨Z462,Z2371,(R (R Z4038 u36 36) u100 100),Z462⟩,⟨(R u79 Z810 79),(R Z2803 u117 117),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1288,Z3403,Z1288,Z1288⟩,⟨(R u37 Z1911 37),Z3746,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z492,(R (R Z2460 u44 44) u64 64),Z492,Z492⟩,⟨Z927,Z2907,Z927,Z927⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3517,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2045,Z3787,Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3874,(R u1 Z44 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u51 Z2600 51),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1041,(R (R Z3180 u58 58) u64 64),Z1041,Z1041⟩,⟨Z1536,Z3615,Z1536,Z1536⟩⟩,⟨⟨Z172,Z2341,Z3931,Z172⟩,⟨Z723,Z2753,Z723,Z723⟩,⟨(R u32 Z1199 32),Z3319,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z1760 u97 97) u100 100),Z3707,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨Z471,(R u63 Z2385 63),(R (R Z4105 u36 36) u100 100),Z471⟩,⟨Z883,(R u51 Z2813 51),Z883,Z883⟩,⟨(R (R Z1311 u28 28) u58 58),Z3434,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1934 101),Z3761,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z499,Z2487,Z499,Z499⟩,⟨(R u27 Z941 27),(R u57 Z2925 57),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u124 Z1436 124),Z3546,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2060 u100 100),Z3823,(R Z2060 u100 100),(R Z2060 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2261 124),Z3880,(R u65 Z69 65)⟩,⟨Z606,(R (R u51 Z2615 51) u59 59),Z606,Z606⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z3207 u122 122) u125 125),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1550 u96 96),Z3620,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨Z179,Z2348,Z3944,Z179⟩,⟨(R u32 Z791 32),Z2768,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1214,Z3327,Z1214,Z1214⟩,⟨(R u37 Z1873 37),Z3713,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z477,(R u63 (R u43 Z2399 43) 63),Z4144,Z477⟩,⟨Z899,Z2842,Z899,Z899⟩,⟨(R (R Z1336 u89 89) u122 122),Z3488,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u37 Z1959 37),Z3775,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z505,Z2553,Z505,Z505⟩,⟨(R u51 (R u27 Z956 27) 51),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u51 (R u27 Z956 27) 51),(R u51 (R u27 Z956 27) 51)⟩,⟨Z1500,Z3566,Z1500,Z1500⟩,⟨(R u57 (R u43 Z2080 43) 57),Z3830,(R u57 (R u43 Z2080 43) 57),(R u57 (R u43 Z2080 43) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2271 u100 100) u107 107),Z3884,(R u1 Z102 1)⟩,⟨Z617,(R u51 Z2648 51),Z617,Z617⟩,⟨(R u85 Z1108 85),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z3639,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z2365,Z3953,(R u1 Z408 1)⟩,⟨(R u32 Z797 32),Z2790,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u57 Z1242 57),Z3337,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3719,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z481,Z2439,Z481,Z481⟩,⟨(R Z906 u17 17),(R Z2880 u64 64),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1340 u122 122),Z3509,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2011,Z3782,Z2011,Z2011⟩⟩,⟨⟨(R u43 Z521 43),(R Z2565 u58 58),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z990,(R u63 (R u57 Z3106 57) 63),Z990,Z990⟩,⟨(R u32 Z1512 32),Z3574,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3837,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z2166 u105 105) u122 122),Z3866,(R u1 Z37 1)⟩,⟨(R u79 Z543 79),(R (R Z2588 u113 113) u122 122),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1037,(R u57 Z3124 57),Z1037,Z1037⟩,⟨Z1519,Z3591,Z1519,Z1519⟩⟩,⟨⟨Z141,Z2335,Z3914,Z141⟩,⟨Z683,(R u124 Z2688 124),Z683,Z683⟩,⟨(R u85 Z1156 85),(R u124 Z3307 124),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3670,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨Z463,Z2374,Z4039,Z463⟩,⟨Z814,(R Z2804 u117 117),Z814,Z814⟩,⟨Z1293,Z3412,Z1293,Z1293⟩,⟨(R u37 Z1913 37),Z3756,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z496,Z2484,Z496,Z496⟩,⟨Z929,Z2910,Z929,Z929⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z3519,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨Z2046,Z3789,Z2046,Z2046⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3875,(R u1 Z45 1)⟩,⟨(R (R Z590 u28 28) u44 44),(R u51 Z2601 51),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3181 u58 58) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1544,Z3616,Z1544,Z1544⟩⟩,⟨⟨Z173,Z2342,Z3932,Z173⟩,⟨Z777,Z2764,Z777,Z777⟩,⟨(R u32 Z1200 32),Z3321,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z1761 u97 97) u100 100),Z3708,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨Z472,(R u43 Z2387 43),(R (R Z4106 u36 36) u100 100),Z472⟩,⟨Z894,(R u63 Z2815 63),Z894,Z894⟩,⟨(R (R Z1312 u28 28) u58 58),Z3437,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1936 101),Z3762,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z501,(R u57 (R u51 Z2490 51) 57),Z501,Z501⟩,⟨(R u27 Z944 27),(R u57 Z2926 57),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u124 Z1440 124),Z3550,(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨(R u57 (R u43 Z2067 43) 57),Z3826,(R u57 (R u43 Z2067 43) 57),(R u57 (R u43 Z2067 43) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2262,Z3881,(R u65 Z70 65)⟩,⟨Z612,(R (R u51 Z2616 51) u59 59),Z612,Z612⟩,⟨(R u21 Z1080 21),(R Z3210 u122 122),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u32 Z1620 32),Z3632,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨Z181,Z2353,(R (R Z3949 u36 36) u100 100),Z181⟩,⟨(R u32 Z793 32),Z2770,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z1215,Z3328,Z1215,Z1215⟩,⟨(R u37 Z1875 37),Z3715,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨Z478,(R u79 Z2412 79),Z478,Z478⟩,⟨Z901,Z2859,Z901,Z901⟩,⟨(R (R Z1337 u89 89) u122 122),Z3495,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u37 Z1969 37),Z3776,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z512,Z2557,Z512,Z512⟩,⟨Z968,(R u124 (R u123 Z3085 123) 124),Z968,Z968⟩,⟨(R u32 Z1501 32),Z3569,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 Z2083 57),Z3832,(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u37 Z2278 37),Z3885,(R u1 Z103 1)⟩,⟨(R (R Z640 u5 5) u15 15),(R u51 Z2651 51),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,⟨(R u85 Z1109 85),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3661,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩,⟨⟨Z429,Z2366,Z3957,Z429⟩,⟨(R u79 Z804 79),Z2794,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u57 Z1245 57),Z3339,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u37 Z1906 37),Z3721,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z486,Z2450,Z486,Z486⟩,⟨Z920,(R Z2881 u64 64),Z920,Z920⟩,⟨(R u27 Z1355 27),Z3510,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2031,Z3783,Z2031,Z2031⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z2579,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1011 u28 28),(R u57 Z3111 57),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u32 Z1513 32),Z3575,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2140 u44 44) u58 58),Z3840,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2692074 ok2692074)
