import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2696278 : Store4 := (node (node (node (node (node (lf 1106053) (lf 140202833862871) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 1859763) (lf 15100813457) (lf 15100813457)) (node (lf 1107989974220161174) (lf 123155906297886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 127557309087880) (lf 17047715966) (lf 127557309087880) (lf 127557309087880))) (node (node (lf 13355901063) (lf 130307766132933) (lf 13355901063) (lf 13355901063)) (node (lf 127005338443943) (lf 1139548160517701820) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956087) (lf 15302197288) (lf 69823350956087) (lf 69823350956087)) (lf 16040730831)) (node (node (lf 10671546503) (lf 1080992019110461608) (lf 10671546503) (lf 10671546503)) (node (lf 1925295) (lf 141304224686305) (lf 1925295) (lf 1925295)) (node (lf 11806208975238779502624) (lf 15772155968) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 14430134419)) (node (node (lf 1310856) (lf 140203907735759) (lf 1310856) (lf 1310856)) (node (lf 106114751766697) (lf 3359103) (lf 106114751766697) (lf 106114751766697)) (node (lf 125907840311429) (lf 126458870415456) (lf 125907840311429) (lf 125907840311429)) (lf 1810525))) (node (node (node (lf 1597575) (lf 140202699579599) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 17114783927) (lf 1466531) (lf 1466531)) (node (lf 16845873339) (lf 139648580960286) (lf 16845873339) (lf 16845873339)) (lf 1794243)) (node (node (lf 11342520455) (lf 1044961022799544484) (lf 11342520455) (lf 11342520455)) (node (lf 1333091880732508196) (lf 210015244501054) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 140200686117039) (lf 15033860192) (lf 140200686117039) (lf 140200686117039)) (lf 14966972559)) (node (node (lf 14429642887) (lf 139104396091621) (lf 14429642887) (lf 14429642887)) (node (lf 15906218149) (lf 3424553) (lf 15906218149) (lf 15906218149)) (node (lf 141300197728417) (lf 1867971) (lf 141300197728417) (lf 141300197728417)) (lf 14765670596)) (node (node (lf 1302559) (lf 132507192107241) (lf 1302559) (lf 1302559)) (node (lf 12550840499) (lf 3539327) (lf 12550840499) (lf 12550840499)) (node (lf 15503843527) (lf 139653010145376) (lf 15503843527) (lf 15503843527)) (lf 15101305037))) (node (node (node (lf 11074084997) (lf 9371950412022486253726) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 16980598971) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557138605) (lf 14362632278) (lf 106115557138605) (lf 106115557138605)) (lf 14832771277)) (node (node (lf 1384585) (lf 9076870067985174806694) (lf 1384585) (lf 1384585)) (node (lf 128104447402149) (lf 9445881521099733975230) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551768223) (lf 117659958689846) (lf 140200551768223) (lf 140200551768223)) (lf 15101206733)) (node (node (lf 100615985488007) (lf 139104127590605) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226791) (lf 3375425) (lf 12819226791) (lf 12819226791)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (lf 999917328870719638)) (node (node (lf 35736342749201) (lf 9445818464107209818288) (lf 35736342749201) (lf 35736342749201)) (node (lf 12617949362) (lf 16912613392) (lf 12617949362) (lf 12617949362)) (node (lf 15503777927) (lf 2064612) (lf 15503777927) (lf 15503777927)) (lf 14832738461))) (node (node (node (lf 10134560903) (lf 1153045214564942032) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 139104127525053) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971885) (lf 2064547) (lf 139100905971885) (lf 139100905971885)) (lf 15906611405)) (node (node (lf 47832447049751) (lf 16175145189) (lf 47832447049751) (lf 47832447049751)) (node (lf 1044931881915957384) (lf 141304359002337) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9371810785588483047582) (lf 16912924726) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1761491)) (node (node (lf 10738647176) (lf 9298226494919463764140) (lf 10738647176) (lf 10738647176)) (node (lf 62126769446953) (lf 3490145) (lf 62126769446953) (lf 62126769446953)) (node (lf 1876165) (lf 131955757547606) (lf 1876165) (lf 1876165)) (lf 794711)) (node (node (lf 15100813471) (lf 2023603) (lf 15100813471) (lf 15100813471)) (node (lf 1499191) (lf 10940039198) (lf 1499191) (lf 1499191)) (node (lf 8486466157489704943750) (lf 16108052592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 53332690001951)))) (node (node (node (node (lf 1204357) (lf 140202833862863) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1728691) (lf 15101075617) (lf 15101075617)) (node (lf 1107986125593821334) (lf 15302115358) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 127557309071496)) (node (node (lf 1122313) (lf 130307497435301) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 1153060608667254972) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823350956063) (lf 15771959336) (lf 69823350956063) (lf 69823350956063)) (lf 14966972615)) (node (node (lf 12282224791) (lf 1941739) (lf 12282224791) (lf 12282224791)) (node (lf 1053944579064430754) (lf 141304224686273) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1441187619047604256) (lf 16913006656) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 14765670596)) (node (node (lf 87421711769747) (lf 140203907735727) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607913) (lf 3383707) (lf 132504104607913) (lf 132504104607913)) (node (lf 15369543813) (lf 15772418144) (lf 15369543813) (lf 15369543813)) (lf 15101305051))) (node (node (node (lf 1335443) (lf 122609976598687) (lf 1335443) (lf 1335443)) (node (lf 1859747) (lf 16577781975) (lf 1859747) (lf 1859747)) (node (lf 1548349) (lf 1474723) (lf 1548349) (lf 1548349)) (lf 1925339)) (node (node (lf 11342520453) (lf 1062975421309026468) (lf 11342520453) (lf 11342520453)) (node (lf 1333091880732491784) (lf 1720444884026638398) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 105015911309471) (lf 1867956) (lf 105015911309471) (lf 105015911309471)) (lf 62128917192721)) (node (node (lf 14429905047) (lf 132507057823917) (lf 14429905047) (lf 14429905047)) (node (lf 15906349229) (lf 3359031) (lf 15906349229) (lf 15906349229)) (node (lf 141300197630113) (lf 1925315) (lf 141300197630113) (lf 141300197630113)) (lf 1802436)) (node (node (lf 1318945) (lf 132507057856689) (lf 1318945) (lf 1318945)) (node (lf 12148170899) (lf 117657408552976) (lf 12148170899) (lf 12148170899)) (node (lf 13893165191) (lf 15436906598) (lf 13893165191) (lf 13893165191)) (lf 16980386013))) (node (node (node (lf 13221568645) (lf 12986944728738600452128) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 17114816699) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138589) (lf 15033720928) (lf 106115557138589) (lf 106115557138589)) (lf 15906513101)) (node (node (lf 918828892453732493) (lf 15638257893) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121808009) (lf 9445881521099197104318) (lf 97318121808009) (lf 97318121808009)) (node (lf 7084410014100092207262) (lf 123157516910646) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16175079633)) (node (node (lf 118209782210711) (lf 139104127590573) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 3440961) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 15302574166) (lf 1728707) (lf 1728707)) (lf 1108007568553951382)) (node (node (lf 53330676293649) (lf 9445818464106941382832) (lf 53330676293649) (lf 53330676293649)) (node (lf 12148162724) (lf 117658213859356) (lf 12148162724) (lf 12148162724)) (node (lf 127008023109831) (lf 17047519358) (lf 127008023109831) (lf 127008023109831)) (lf 16980353181))) (node (node (node (lf 11208302727) (lf 1153045214564843680) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 1153060609606910172) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 17046986878) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15906480269)) (node (node (lf 10671546515) (lf 132506789388457) (lf 10671546515) (lf 10671546515)) (node (lf 1433773) (lf 141304359002305) (lf 1433773) (lf 1433773)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (lf 1794259)) (node (node (lf 1310870) (lf 69826572574823) (lf 1310870) (lf 1310870)) (node (lf 62126769446929) (lf 3514795) (lf 62126769446929) (lf 62126769446929)) (node (lf 1613957) (lf 16913186902) (lf 1613957) (lf 1613957)) (lf 14967087323)) (node (node (lf 12953329821) (lf 2056403) (lf 12953329821) (lf 12953329821)) (node (lf 170428463505446) (lf 12080889886) (lf 170428463505446) (lf 170428463505446)) (node (lf 127557309087940) (lf 2064619) (lf 127557309087940) (lf 127557309087940)) (lf 69825498701855)))) (node (node (node (node (lf 1597573) (lf 140202699612375) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 1126035161941164210) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9076653868811560468630) (lf 15771877406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1679555)) (node (node (lf 11342520455) (lf 1062977070778040516) (lf 11342520455) (lf 11342520455)) (node (lf 127005338427527) (lf 2089087) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823216672799) (lf 16912810024) (lf 69823216672799) (lf 69823216672799)) (lf 16040714439)) (node (node (lf 14429708439) (lf 1925347) (lf 14429708439) (lf 14429708439)) (node (lf 11879686309) (lf 141304224555201) (lf 11879686309) (lf 11879686309)) (node (lf 1441187618913386528) (lf 14362894422) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1802450)) (node (node (lf 981886983952629915) (lf 131407143362735) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7084346957107568115856) (lf 3441023) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (lf 16980353243))) (node (node (node (lf 1597587) (lf 140202699514015) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 16577650871) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 12886237248) (lf 106115557187765) (lf 106115557187765)) (lf 1053962173398220994)) (node (node (lf 1122437) (lf 196819494158374) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 9445881521099734106334) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866551) (lf 1925300) (lf 140200551866551) (lf 140200551866551)) (lf 15101206735)) (node (node (lf 100615985488019) (lf 139104396091597) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218125) (lf 3424567) (lf 15906218125) (lf 15906218125)) (node (lf 1153027620096835744) (lf 2064579) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1761367)) (node (node (lf 18144022470673) (lf 9445818464107210014928) (lf 18144022470673) (lf 18144022470673)) (node (lf 12282388627) (lf 15302000656) (lf 12282388627) (lf 12282388627)) (node (lf 15503909063) (lf 1925348) (lf 15503909063) (lf 15503909063)) (lf 15101304989))) (node (node (node (lf 13221798021) (lf 123710025212065) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 141304224653533) (lf 125905424130181) (lf 125905424130181)) (node (lf 139101174472885) (lf 1867939) (lf 139101174472885) (lf 139101174472885)) (lf 14832738501)) (node (node (lf 945853788618670227) (lf 16175145191) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 128104447385737) (lf 9445881518900173848766) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588751548574) (lf 15302311990) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 132506252353681)) (node (node (lf 118209782145159) (lf 8855504637150434525356) (lf 118209782145159) (lf 118209782145159)) (node (lf 8781505959783715618958) (lf 3522881) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679557) (lf 126458199326806) (lf 1679557) (lf 1679557)) (lf 1108003719927611542)) (node (node (lf 10805829777) (lf 2056439) (lf 10805829777) (lf 10805829777)) (node (lf 103366241173668) (lf 123155772080156) (lf 103366241173668) (lf 103366241173668)) (node (lf 118211393151111) (lf 15772467302) (lf 118211393151111) (lf 118211393151111)) (lf 9298167940976811278492))) (node (node (node (lf 13355786375) (lf 1153045214430625952) (lf 13355786375) (lf 13355786375)) (node (lf 56628540153895) (lf 1153060609606910140) (lf 56628540153895) (lf 56628540153895)) (node (lf 1564735) (lf 117659019165736) (lf 1564735) (lf 1564735)) (lf 14027448519)) (node (node (lf 12282159251) (lf 15638241449) (lf 12282159251) (lf 12282159251)) (node (lf 1532077) (lf 141304358904033) (lf 1532077) (lf 1532077)) (node (lf 1441187619047702576) (lf 123158187999296) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1728659)) (node (node (lf 1228936) (lf 140203907735783) (lf 1228936) (lf 1228936)) (node (lf 106114751783081) (lf 3539303) (lf 106114751783081) (lf 106114751783081)) (node (lf 15369543813) (lf 139652339056726) (lf 15369543813) (lf 15369543813)) (lf 14832853203)) (node (node (lf 15100813469) (lf 2056371) (lf 15100813469) (lf 15100813469)) (node (lf 170428463505430) (lf 13087522846) (lf 170428463505430) (lf 170428463505430)) (node (lf 114362498449544) (lf 17047576702) (lf 114362498449544) (lf 114362498449544)) (lf 69825364418591)))) (node (node (node (node (lf 1335431) (lf 122610245099679) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 17114783959) (lf 1351843) (lf 1351843)) (node (lf 12819341499) (lf 16912728094) (lf 12819341499) (lf 12819341499)) (lf 1794255)) (node (node (lf 1122439) (lf 1062977070778040484) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 210015244632126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117051) (lf 14362771542) (lf 140200686117051) (lf 140200686117051)) (lf 16040845519)) (node (node (lf 12282159239) (lf 2056427) (lf 12282159239) (lf 12282159239)) (node (lf 12684992677) (lf 3547567) (lf 12684992677) (lf 12684992677)) (node (lf 106115557105825) (lf 15033983072) (lf 106115557105825) (lf 106115557105825)) (lf 1720516)) (node (node (lf 121508719763613) (lf 140203773255855) (lf 121508719763613) (lf 121508719763613)) (node (lf 12282405043) (lf 3506559) (lf 12282405043) (lf 12282405043)) (node (lf 14430101703) (lf 16913268832) (lf 14430101703) (lf 14430101703)) (lf 14832853149))) (node (node (node (lf 873787397950718084) (lf 9371954918371161129118) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 17114833147) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 1597603) (lf 139100906021045) (lf 139100906021045)) (lf 14027432133)) (node (node (lf 11342585993) (lf 9076870068535266394310) (lf 11342585993) (lf 11342585993)) (node (lf 92919941079177) (lf 9445881521099734106302) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833775) (lf 2064564) (lf 140200551833775) (lf 140200551833775)) (lf 132506252353743)) (node (node (lf 118209782145171) (lf 139104396091565) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 3522871) (lf 12819243183) (lf 12819243183)) (node (lf 1614019) (lf 17047249022) (lf 1614019) (lf 1614019)) (lf 1108007568553951430)) (node (node (lf 35736342749213) (lf 9445818464107210014896) (lf 35736342749213) (lf 35736342749213)) (node (lf 103915996995749) (lf 15771762704) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430036103) (lf 16107995248) (lf 14430036103) (lf 14430036103)) (lf 16980353229))) (node (node (node (lf 882795696314450053) (lf 141302345474209) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 125906229436549) (lf 141304224522429) (lf 125906229436549) (lf 125906229436549)) (node (lf 139101174472877) (lf 1925283) (lf 139101174472877) (lf 139101174472877)) (lf 15906480325)) (node (node (lf 1237015) (lf 15638257833) (lf 1237015) (lf 1237015)) (node (lf 792726454291169416) (lf 9408965512754617893054) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9371810785588751483038) (lf 15772074038) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8855446076609906966672)) (node (node (lf 7896026205551422750854) (lf 9298240007368015970476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416572945) (lf 3547567) (lf 35737416572945) (lf 35737416572945)) (node (lf 15369609413) (lf 15772336214) (lf 15369609413) (lf 15369609413)) (lf 1108007568553853078)) (node (node (lf 12953329823) (lf 2023635) (lf 12953329823) (lf 12953329823)) (node (lf 12617949348) (lf 16912711708) (lf 12617949348) (lf 12617949348)) (node (lf 127007486173319) (lf 16913317990) (lf 127007486173319) (lf 127007486173319)) (lf 69825498701911))) (node (node (node (lf 11208417415) (lf 15504023779) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 1153060609606779068) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356211743) (lf 123156577386536) (lf 35738356211743) (lf 35738356211743)) (lf 14966989007)) (node (node (lf 14429642899) (lf 16175145129) (lf 14429642899) (lf 14429642899)) (node (lf 1532079) (lf 141304358772929) (lf 1532079) (lf 1532079)) (node (lf 1441187619047702560) (lf 15302393920) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 14698602707)) (node (node (lf 10738647176) (lf 132507192058063) (lf 10738647176) (lf 10738647176)) (node (lf 132503030849705) (lf 3449251) (lf 132503030849705) (lf 132503030849705)) (node (lf 15369609413) (lf 15302656096) (lf 15369609413) (lf 15369609413)) (lf 14832853147)) (node (node (lf 12953329809) (lf 1859795) (lf 12953329809) (lf 12953329809)) (node (lf 1107989974220161190) (lf 117658348077086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 127556637982856) (lf 16913399920) (lf 127556637982856) (lf 127556637982856)) (lf 123710025162959)))))
set_option maxRecDepth 65536 in
private def p2696278 : Prog := (q (q (q (q (q (q (q (q (w 0xe0e037811f027d 0xe1619881d90665 0x30a1c3c0e70201 0x73a093c1270252) (w 0xb2a094c2870412 0x96c15342cb85c6 0x9dc13d82ac854f 0xa6c13d81c48713)) (q (w 0xe36147829a8717 0xb821c7c28703a5 0x104007439185c6 0x9dc0eb43938076) (w 0x56c0e341d183a2 0x17e03c805e83af 0xb621cac1b30431 0x84e173821305b6))) (q (q (w 0xa7216cc1550385 0xb8c16842db851e 0xb9e16582d085c7 0x3c21cbc08f0185) (w 0x384061439984f2 0xe6e0aa81ca81c3 0x71210ec1b30439 0xa24080439d8372)) (q (w 0x5fc0c781808203 0x4b609680c2831f 0x2e2170c2e305c1 0x182051c2370146) (w 0xbf4007423780f6 0x114024803f05f2 0xd141c982fe85c7 0x2e2171c2e30622)))) (q (q (q (w 0x4fa071c23f01c6 0x6e40e942e785ce 0x48417380fa85fb 0xe4e0ac822885cf) (w 0x3ec17282df0599 0x46406142cd8552 0xb2616f82c885cb 0x3ca087c10f05c9)) (q (w 0x39c07942df872e 0xe5e128822485cb 0x3c409580c70185 0x4ae073838701e6) (w 0x9bc139819304b1 0x9be16382ce8327 0xb7a163c10d0185 0x426123827d0212))) (q (q (w 0xaba167c0c701e1 0x58c11442df851e 0x18e0318034873f 0x5121d0c03100c1) (w 0x44416343a381ae 0x31e063811a858f 0xaa21d2c1b9038d 0x73a154c1fd0246)) (q (w 0x39c07843a783fe 0xeae0dc81d48753 0x3160a680c501ed 0x53608a837b058d) (w 0xb1e030801101e5 0x71a1d6c02d00c1 0x41c06343af8026 0x3ca063c0f301e2))))) (q (q (q (q (w 0x41c09b42818502 0x98c12e80a6820f 0x29e14482af01fe 0x46a07fc12f0259) (w 0x25c079412d817e 0xe1c0688102825f 0xb8415540d181ce 0x41a09bc25b0282)) (q (w 0x3ca083c38701a2 0x8041c74141859e 0xc00080568403 0xe10b80608003) (w 0xe1a12ec2d705a9 0x4ac083426381fe 0x34607380f101a2 0x262083c28904c5))) (q (q (w 0x4ae07981c702b2 0x98e043808901e5 0x16a167c1eb0389 0x90c1c540438086) (w 0xacc13a82b485ab 0x39c075805684eb 0x5e60a8817880af 0x95a12ac24304a9)) (q (w 0x90c12c42578486 0x266043809884b3 0x3a014c0290145 0x54c00740a38696) (w 0x53e0a7800e82a7 0x3a0a8c151001d 0x6240074185830a 0xace1a4800e8313)))) (q (q (q (w 0x3a15ac34d001d 0xd1400742d7869e 0x3e1a3800e85c3 0x632006c00d0319) (w 0x140c6430f861e 0x26004818c800b 0x28a0c6c317061d 0xc5415940a3862e)) (q (w 0xad618c82b48567 0xb8216bc31b05ad 0xc4c00742e18622 0x240028152801f) (w 0x6f41c48261061f 0xc5c101830e862f 0x6f40dd8243049a 0x9360f581c50716))) (q (q (w 0x72c0de815b02a5 0x262187c1eb038a 0xc5e07981410022 0x47c18dc03901f9) (w 0x3a4125811a868b 0xa0407b80f3044e 0xa7a074c23b0126 0x9ec113c2550196)) (q (w 0xe2c0e281cb032e 0x46c078424b83d6 0x46e13e82930282 0xa4e04980eb01e5) (w 0x602080c0ff0201 0x3ca1a3c1b3047e 0xd2607380918122 0x862113c2270535)))))) (q (q (q (q (q (w 0x53a10cc203035e 0x72c0e2829b837a 0x32606482548697 0x512158c28f0561) (w 0xa4414f434d81b2 0xb660f782d88523 0xdf4002800905ad 0xd3e10581d085af)) (q (w 0x53a16dc2bb05b5 0x241594387802a 0x532159c005001a 0xe1a0a6c1150632) (w 0x6540fa4387810e 0x340a8438f838e 0x3ac0a0812a8763 0x1540ea412b83ae))) (q (q (w 0x3f202ac28d02de 0x5540e343b38596 0xb7613782dc876b 0xb5e1be800d05ad) (w 0x5be0b3816f0761 0x7421d8c1b903ad 0x82c0e7416d82da 0x63c0db420b82ce)) (q (w 0x56404c418f8302 0x4d405f81388133 0x49c08880c4817f 0xa2416f40c5857e) (w 0x4e60f581ca826b 0x4c0dbc283038d 0x84c15542c7858e 0x40c00d805c8427)))) (q (q (q (w 0x40e02581d28037 0x182155c02702a5 0x26216fc05b0032 0xa04114409982b6) (w 0x3cc04c81ca8453 0x3c40758386876f 0x56c0e5438781ee 0x5a60b4822e82b7)) (q (w 0x71a117c09301ed 0x1ec02d43b982b2 0xef6018805c8777 0x94c14781170539) (w 0x94e0b381d4822f 0x7121dfc1ef0739 0x35c0a1438f871e 0x73c01081d28783))) (q (q (w 0x5d60ba81d0839f 0x3c21e1c1590449 0x71c0e58283052e 0xf1e0ac83a4878b) (w 0x16214fc27b053d 0x4841534059804e 0xf2e04180608793 0xd21e6c1590395)) (q (w 0xd601f80eb0382 0x5d21a3c031068d 0x6f41dc41758092 0xf46090813c879f) (w 0x67e0cf81a104e9 0x5e20d0c1bb0389 0x1e410843d3804e 0x78e0f181a087ab))))) (q (q (q (q (w 0x74a18bc031062d 0x12c17e41bf837e 0x9fc112404b851a 0xf660d9818287af) (w 0x6a0f4c1e90735 0x6e4100401b808e 0x7ac15c838c8403 0xc5e18b805c8737)) (q (w 0xf4a06ec0dd01c1 0x3860bd8183034a 0x5ee0d681b10011 0x18207fc0ff0269) (w 0x7ac1ce413580f2 0x6c614180f2835b 0x4aa1e9c0830741 0xa7c167412b837a))) (q (q (w 0x48c09f429f83d6 0x2040da821a827f 0x45e15d8116836b 0x46a10cc2bd0431) (w 0x2c095411b851e 0x4ae15e824c8017 0xaca126c141076d 0x46415142b386da)) (q (w 0xfc02d424f849e 0x24414181d68547 0x53c0fa81c88123 0xd720c2c1850312) (w 0xc220c4c1fb03f2 0x6260c482ff03ee 0xd9a05bc09f016d 0x8bc1af41f7822a)))) (q (q (q (w 0x2cc03041f783ee 0xc405c40b3828e 0x5e40c740b38166 0x37405b80c2828f) (w 0xe3c0c2818b004a 0x44c044828301d6 0x3cc0888115021a 0x61205bc09101ee)) (q (w 0x64c0a340dd82a6 0x61c06180d30142 0x6f401f838f0316 0x454086814901ba) (w 0x23c04980870122 0x1fc11b80b1015a 0x2bc02e801f00c2 0xe9402b40a1816e))) (q (q (w 0x7c05080f1070e 0x2bc030805d00ee 0x7641ad401f816e 0x2dc049837080af) (w 0x96c09282128143 0xd541ae82eb0356 0x7641c2835905fe 0xa740c4814b0052)) (q (w 0x95402480a105b6 0x1ac03f807700ba 0x78416f802501c6 0xed40e381c5029e) (w 0xea413e828301d6 0x21c0fb809101e2 0x7c05b808f0126 0x23e0ec83528053))))))) (q (q (q (q (q (q (w 0x17404981f70092 0x7c01480b3016a 0xfc04740a1816e 0x2d402e80a101ba) (w 0xa408a81130166 0x2dc0438093003e 0x74200fc09103ee 0x83a00cc019003a)) (q (w 0xa60ea81a303b6 0x3a047c3c706d5 0xd8c00680050012 0xa3402781d28143) (w 0x6440be40ad8382 0x2c60668032815f 0x2ce12182470539 0x91412182330785))) (q (q (w 0x11c05140b586da 0x53405940a3807a 0x7a059c0c106f6 0x58c115401f87a6) (w 0x30604083a0816f 0x18a066c1eb05a9 0x18e0de80ed009a 0xe6a069c1eb0541)) (q (w 0x2d41ba40dd8486 0x56c0518316816b 0x28e07381eb079a 0x2ce1bd82c50165) (w 0x91c09e810b01a5 0xbc02f40d38486 0x17c01b80fc80bf 0x36406d832305de)))) (q (q (q (w 0xdec12e826f01a6 0x2d202fc0b30682 0xc1205ac2e90792 0x2d4137805f0636) (w 0xdec05183370242 0x33202fc0b30682 0xdec02f83790582 0x17c0d6835680bf)) (q (w 0x17e1b1832d06f6 0xdf41b180dd06f5 0xdb202fc1d900be 0x17c1ab83a502b2) (w 0x28e01382b480bf 0xcf2059c2990455 0xad205ac2c10586 0x41c01e80cd808e))) (q (q (w 0xb940978141010e 0xdc419c838101ce 0x49a069c05f065e 0x17c06140dd80be) (w 0x38e02f810e8187 0x402068c05f01a1 0x17c00240eb80be 0x2602f8008800b)) (q (w 0x312006c05f0019 0x17c0b740c580be 0x3fe02f80fe81db 0xad202fc05f02f5) (w 0x3415a403b8076 0xc411f83d88203 0x24c11d8228820f 0x140048100821f))))) (q (q (q (q (w 0x49609882748203 0xce2093c1a50559 0x14400740cd819a 0x27c05c400f809a) (w 0x9bc07e404d81be 0x27e13382b680a3 0x4da01dc0410075 0x45c06e404181b6)) (q (w 0xabc0d382b08173 0x55c1cb40db851e 0x37e12f816881bb 0x4ba058c19b0161) (w 0x8d406f40fd81ce 0x34613180d081bf 0x602070c0e104d9 0xb741164027804e))) (q (q (w 0x4c404f40fb81f6 0x5c40a8409f841a 0x38c14880c2822f 0x4be0ac81388187) (w 0x4c610f82330725 0x25610f8095073d 0x4de16081eb0439 0x56411c83d70771)) (q (w 0x6ec0e141478492 0x6ec142414983ca 0x22e044808b031a 0x2f605d80bd0265) (w 0xe3411381970395 0x20c09b4133851e 0x4ac10c808a8297 0x65c1b9808b83d6)))) (q (q (q (w 0x4e41c5827704f6 0x9320a6c1eb038a 0x5460f582cf0506 0x55e0f281ef0141) (w 0x55409581a105ad 0x842083c1eb020e 0xd1a0b4c0790342 0x5be0f583950346)) (q (w 0x94405081590291 0x2861b48157071a 0x28406d82770771 0xcf41b483130172) (w 0x2940bb82308143 0x93c06140a584ca 0x30e0ec835e8173 0x3c0824171828e))) (q (q (w 0x3e08e81210666 0x22082c1b701e1 0x99c09240a5814a 0xc6c199412581c6) (w 0x27c07f811d0602 0x55c13b826701b6 0x38c0ac83cd038e 0xb4416583290232)) (q (w 0xa3c0858313028a 0x36e1e680c2813f 0xc0410681250651 0x7cc0ab82f500de) (w 0x28406c809f01b6 0xc7c18983690186 0x27e0b881d906ca 0x2860ec81150651)))))) (q (q (q (q (q (w 0xc0207fc1d90651 0xccc091806b0086 0x10e1e8813d028a 0xd8404d800f054d) (w 0x23404b82330152 0xa0c13f80b3044a 0xaa40e3830104ee 0xb4c1c882c902b2)) (q (w 0xd7c07f804305a2 0xcf406c80db0532 0xc7c085809f0142 0x3e0b881d906ca) (w 0xa0c14e8223038d 0xca407880f704fa 0x3e0ec800f0186 0x8fc0ad804d0695))) (q (q (w 0xbec17c80b90062 0xd2c023805c8087 0x60a026c03102b6 0x27e0ac8031047a) (w 0x5fa050c27f01b9 0xc41e78159022e 0x2560988087012a 0x5e400480a105b1)) (q (w 0x27c0a4817f033a 0x842018c1590062 0x4ac0dd802702d6 0x6cc0e28079061e) (w 0xb040f58395043a 0x27e18a81cd0186 0x286061814b067d 0xcd416082e70299)))) (q (q (q (w 0x8440d480d50136 0x2fc085826904d6 0xa7c1c5812b0376 0x1ac0e681c500f2) (w 0x7ac16080b90276 0xcac0f58395043a 0x30c160809f0142 0x26204dc147062a)) (q (w 0x39c07983c50282 0x26e04d800f01fe 0x9240ac823901c1 0x27c0a8832a813f) (w 0x73404d82c10366 0x7ac15c81328137 0x7640828328813f 0x30c0ac83cd052e))) (q (q (w 0xb1419f40a1801e 0x5ac15940a98496 0x6ec02f8155004e 0x56c0e2834b0272) (w 0x90405081eb062a 0x4bc05040278136 0x4ac0b44027804e 0xc341ca83470346)) (q (w 0x7ac0e6814b026e 0x30c01381d9016a 0x17c05480c280bf 0xb040b7810680bf) (w 0x5bc17c81068137 0x2861608121023e 0xd1c0bc80070135 0xb0401381cd02de))))) (q (q (q (q (w 0xaa402882e8800f 0x28400380430072 0x9c160813700f2 0x7f4020400783d6) (w 0x3c418182ed0216 0xa0c03580790102 0xcac1b781c50742 0x1c04f83730242)) (q (w 0x30c0f5805f004e 0xcd418a804c800f 0x30c013800703d6 0xc611e8030800f) (w 0xdac0138007039a 0x1e0e680270062 0xe5406f808b07a9 0x5540f582c1026e))) (q (q (w 0x32407a40278272 0x29407140318542 0x9c0188315061e 0xa0c13f81bb02aa) (w 0x71409c827704f6 0xcac0f58007039a 0x25c05b40278186 0xf3414a800e8063)) (q (w 0x87c0ac8225025e 0x9c0038233012a 0x71c0ee81f4800f 0xecc168400f8396) (w 0xe60038326804f 0x21c04480f30615 0x10e0f681ca8083 0x1040a9814f038d)))) (q (q (q (w 0x9401582e0809b 0x146002804c804b 0x72a02fc0730745 0x81c0df4015802a) (w 0x44001801480d7 0x7c40f380048007 0xa2c0b983a6802b 0x714009829a80e7)) (q (w 0x7b402182df00c2 0x1c41e0401380fa 0x3b40b380048087 0xefc17e820703aa) (w 0x86a002c0530372 0xa340814071833e 0xcac1e3803880fb 0x21e01682aa8073))) (q (q (w 0x16201cc039065d 0xaa406940598092 0xb441658391068a 0x47c1d483388113) (w 0x2241a681430216 0x1c1bf832501b2 0x25c0b0822a8117 0x50407580d0812b)) (q (w 0x4b204dc26301ce 0x1c1aa409f8176 0x29600383248143 0x2a61b881630749) (w 0x2ce0ec83b106b5 0x332051c02d0145 0xce41a4803d807a 0x42c1178370816b)))))))) (q (q (q (q (q (q (w 0xec18380890706 0xef41a180b50122 0xea00fc2f7003e 0xf419c403b858e) (w 0xeb416f82b4807b 0xfc15a40918016 0x7c04c40b58092 0xc6400980f30282)) (q (w 0xd6c0e282830396 0x392009c367073a 0x88412c4099819e 0x71c04c827104e6) (w 0x6d413a8389017a 0x6bc15e820304c2 0x2de04e80fa8133 0x5940e880a90169))) (q (q (w 0xdc01340a9816e 0x3641ad81430402 0x47c04c837f0116 0x78c0f4810101f2) (w 0x2660348343064a 0x3cc0458003014d 0xd6c01e8047018e 0xa24025809b01ce)) (q (w 0xc6403780990672 0x7a4080820305ee 0x7b408d834303c6 0x16a001c3670026) (w 0xd9c03c81350076 0xafc06280708077 0xc6410180030106 0xd9c0f181e90202)))) (q (q (q (w 0xdda001c03b060e 0x6e403983390152 0x10c044835b0096 0x8541a182f10246) (w 0xe0404880830102 0x7a408083250006 0xc1c009836703c6 0x3a41b840038076)) (q (w 0xb441c883c906fe 0xf61a18377027e 0xe0414381270251 0x85c04f8109007a) (w 0x1b403983190106 0xce417b80c105e2 0x7c1ad81ff00fa 0x5d41c383a10216))) (q (q (w 0xd6c1d281b903fe 0xec1838003003e 0x7a4080801303da 0x28a001c36703c6) (w 0x2e02e83bd0016 0x15c00180b30169 0x6c2001c0030016 0xe2005c3af0022)) (q (w 0x1640264011822a 0x4e03b83ad0546 0xd4a002c28d0009 0x1141a7401f800e) (w 0x3400480508077 0x3608980388013 0xe200ac01502b5 0x59c01d403d81e2))))) (q (q (q (q (w 0xc741e383208087 0x6e41da4047814a 0x14607980388097 0xe202bc10d0071) (w 0x3dc01c40598222 0x1be077803880db 0xe2038c0930071 0xa0401c4073812e)) (q (w 0x1f6117803880ef 0xe2040c3870071 0xc5c01c4035806a 0x22e14980388113) (w 0xe2048c0fd0071 0xe6401c4093821e 0xc60188038812f 0xe204ac0950071))) (q (q (w 0x6c401c40038006 0x2e00580388133 0x19201cc2df05c1 0x664115406583be) (w 0x57c141806f0392 0x7ac1e383708137 0x254019409f873a 0x1ec03f80590162)) (q (w 0x574036801700ee 0x5e03983ad005a 0xb601e82830771 0xf2c01080af001d) (w 0xee4170808700ba 0x5641e683cf002e 0xc44016800d0022 0x402d400f8676)))) (q (q (q (w 0x5e04c83b88003 0x2010c3cf0071 0x603480210122 0x35c16982c90155) (w 0x8c1a882eb00be 0x16c02e807900ea 0xb8c016810b001e 0x5c17f808d00e6)) (q (w 0x32c14c82568043 0x58c01881c90126 0x1dc028809b0132 0xb8c02e402380e2) (w 0x1f404580250046 0xe0a010c021063a 0x6c198811f004e 0xb8200dc05d006e))) (q (q (w 0x21c179801b00e6 0xf341dc806704ee 0x42c00b806f079e 0x84000800f0622) (w 0x1c0014001805a 0xee40dc8001001f 0xd200bc3530003 0x53c006805700ca)) (q (w 0xe941ce80410102 0x440fa400d8026 0x641d581db012e 0x1741dd8083003a) (w 0xe940ca804905be 0x2c0064011873a 0x5a005c0170022 0x5c024800d0762)))))) (q (q (q (q (w 0xc003800b00ba 0x2e000835e800f 0x11a006c0010669 0xac0234011805e) (w 0x16c00880848027 0x4c030401180ba 0x660f280088027 0x74c01f81d70099)) (q (w 0x6e14381b9039e 0x824102804b0011 0x79c004401b8036 0x54026401d83e2) (w 0xa3403180550416 0x1ac00440158372 0x1602080048013 0x62010c0a106ed))) (q (q (w 0x23c010401983de 0x11402180088043 0xfc1d8804c8013 0x9600083028047) (w 0xec01281fb0599 0x48404e80b702ca 0xe7400c800d0042 0x9e404440038006)) (q (w 0x402580450012 0x13c01480ac8013 0xec402a804d038a 0x360dc82a5051a) (w 0x1ac0028015071d 0x340dc8053051a 0x360248022800b 0x25a008c0090022)))) (q (q (w 0x5602d825300ce 0x20402680670025 0x7400a8049007e 0x441d2839d0372) (w 0xa2c014816c8023 0xa94001839d0372 0x5c004800d0022 0x419f40038016)) (q (w 0x1c00b80050006 0x7c1b8400383b2 0xc00540058002 0x3c0008353013e) (w 0xdcc00d80048007 0x30002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2696278 : (runProg 5 (evenMask 217) (s2696278,get4 s2696278 0) p2696278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h74 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u85 := Z1043
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u58 (R u44 Z3066 44) 58) 60)
  have u69 := Z3894
  have good : Claims4 f s2696278 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2414,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z821 76),(R u121 Z2943 121),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R Z1390 u92 92),Z3972,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z4167 u62 62),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),Z2579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,(R Z3209 u122 122),Z969,Z969⟩,⟨Z1560,(R Z4026 u50 50),Z1560,Z1560⟩,(R u101 Z1987 101)⟩,⟨⟨(R u76 Z543 76),(R Z2695 u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u85 Z1068 85),Z3304,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R Z1630 u64 64),Z4074,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u121 Z2106 121)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z2840,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,⟨Z1219,Z3880,Z1219,Z1219⟩,⟨Z1757,Z4134,Z1757,Z1757⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2425,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z3038 121),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1482 85),Z3980,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u101 Z1898 101)⟩,⟨⟨(R u100 Z177 100),(R Z2591 u122 122),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1588,(R Z4041 u26 26),Z1588,Z1588⟩,(R u101 Z1999 101)⟩,⟨⟨(R u76 Z547 76),Z2790,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u85 Z1109 85),Z3510,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1648,(R Z4088 u50 50),Z1648,Z1648⟩,(R (R u106 (R Z2168 u74 74) 106) u122 122)⟩,⟨⟨Z724,Z2886,Z724,Z724⟩,⟨(R u121 Z1268 121),Z3886,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z1797 100),Z4140,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u106 Z2366 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,(R u121 Z3138 121),Z923,Z923⟩,⟨Z1537,Z3998,Z1537,Z1537⟩,(R u101 Z1933 101)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z2646,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1019,Z3260,Z1019,Z1019⟩,⟨Z1599,Z4055,Z1599,Z1599⟩,(R u100 Z2048 100)⟩,⟨⟨Z555,Z2796,Z555,Z555⟩,⟨(R u85 Z1166 85),Z3614,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4124,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2218 u108 108)⟩,⟨⟨Z785,Z2909,Z785,Z785⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z3916 u62 62),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R u100 Z1801 100),(R (R Z4146 u50 50) u62 62),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u106 Z2373 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2482 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,Z3204,Z932,Z932⟩,⟨Z1544,(R Z4014 u62 62),Z1544,Z1544⟩,(R u101 Z1939 101)⟩,⟨⟨Z531,(R u100 Z2685 100),Z531,Z531⟩,⟨(R Z1040 u92 92),Z3293,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1604,(R Z4063 u62 62),Z1604,Z1604⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z2804,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1200,Z3762,Z1200,Z1200⟩,⟨(R u106 (R u100 Z1752 100) 106),Z4129,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u60 (R u44 Z2229 44) 60)⟩,⟨⟨(R u76 Z810 76),(R u121 Z2938 121),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1341,Z3962,Z1341,Z1341⟩,⟨Z1817,Z4155,Z1817,Z1817⟩,Z2389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2416,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z822 76),(R u121 Z2944 121),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1391 u92 92),(R Z3973 u50 50),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R u100 Z1870 100) u108 108)⟩,⟨⟨Z141,Z2586,Z141,Z141⟩,⟨Z972,(R Z3210 u122 122),Z972,Z972⟩,⟨Z1563,Z4029,Z1563,Z1563⟩,(R u101 Z1995 101)⟩,⟨⟨(R u76 Z544 76),(R u101 (R u85 Z2736 85) 101),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3305,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4077 u62 62),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R u106 Z2164 106) u108 108) u122 122)⟩,⟨⟨Z645,Z2841,Z645,Z645⟩,⟨Z1226,Z3881,Z1226,Z1226⟩,⟨(R u106 Z1758 106),Z4136,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u106 Z2356 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z3039 121),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1500,(R Z3984 u26 26),Z1500,Z1500⟩,(R u101 Z1901 101)⟩,⟨⟨(R u76 Z181 76),(R Z2592 u122 122),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z3236 u59 59) u64 64),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1591,(R (R Z4042 u26 26) u50 50),Z1591,Z1591⟩,Z2031⟩,⟨⟨(R u76 Z548 76),Z2792,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u85 Z1111 85),Z3572,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1652,Z4094,Z1652,Z1652⟩,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122)⟩,⟨⟨Z777,Z2898,Z777,Z777⟩,⟨(R u121 Z1271 121),Z3908,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z1798 100),(R Z4141 u50 50),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u106 Z2367 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2459 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R u121 Z3144 121),Z924,Z924⟩,⟨Z1538,Z4000,Z1538,Z1538⟩,(R u101 Z1934 101)⟩,⟨⟨(R Z297 u69 69),(R u100 Z2676 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1027,Z3261,Z1027,Z1027⟩,⟨Z1600,Z4056,Z1600,Z1600⟩,(R u100 Z2054 100)⟩,⟨⟨Z557,Z2797,Z557,Z557⟩,⟨(R u85 Z1168 85),Z3616,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4125 u50 50),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2219 u108 108)⟩,⟨⟨Z797,Z2910,Z797,Z797⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),Z3951,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨Z1808,(R Z4147 u50 50),Z1808,Z1808⟩,(R u106 Z2374 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2486 u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R Z3205 u122 122),Z936,Z936⟩,⟨Z1550,Z4016,Z1550,Z1550⟩,(R u101 Z1941 101)⟩,⟨⟨(R u76 Z539 76),Z2686,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u85 Z1060 85),Z3294,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1606,Z4069,Z1606,Z1606⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z2811,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,⟨Z1202,Z3763,Z1202,Z1202⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z4131 u62 62),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u101 Z2304 101)⟩,⟨⟨(R u76 Z815 76),(R u121 Z2940 121),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z3964 u26 26),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z4159 u62 62),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z827,(R (R u121 Z2945 121) u122 122),Z827,Z827⟩,⟨Z1393,Z3976,Z1393,Z1393⟩,(R u101 Z1890 101)⟩,⟨⟨(R u76 Z175 76),(R Z2588 u122 122),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z981,Z3211,Z981,Z981⟩,⟨Z1572,(R Z4032 u62 62),Z1572,Z1572⟩,(R u101 Z1996 101)⟩,⟨⟨(R u76 Z545 76),(R u101 (R u85 Z2745 85) 101),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u85 Z1103 85),Z3306,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1632 u28 28) u64 64),Z4084,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122)⟩,⟨⟨(R Z668 u69 69),Z2851,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1229,Z3883,Z1229,Z1229⟩,⟨Z1765,Z4137,Z1765,Z1765⟩,(R u106 Z2361 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R u121 Z3041 121),Z883,Z883⟩,⟨Z1527,Z3988,Z1527,Z1527⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z2618 u49 49) u52 52) u59 59),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1016,Z3258,Z1016,Z1016⟩,⟨Z1592,(R Z4045 u26 26),Z1592,Z1592⟩,(R u100 Z2042 100)⟩,⟨⟨Z550,Z2793,Z550,Z550⟩,⟨(R u85 Z1112 85),Z3575,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1658 u92 92),(R Z4100 u62 62),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2170⟩,⟨⟨Z779,Z2906,Z779,Z779⟩,⟨(R u121 Z1277 121),(R Z3910 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z1799 100),(R Z4143 u50 50),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u106 Z2368 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z925,Z3198,Z925,Z925⟩,⟨Z1539,(R Z4002 u50 50),Z1539,Z1539⟩,(R u101 Z1936 101)⟩,⟨⟨(R Z455 u74 74),(R u100 Z2679 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1031,Z3262,Z1031,Z1031⟩,⟨Z1602,(R Z4057 u50 50),Z1602,Z1602⟩,Z2057⟩,⟨⟨Z558,Z2802,Z558,Z558⟩,⟨Z1180,Z3619,Z1180,Z1180⟩,⟨(R u106 (R u100 Z1749 100) 106),Z4126,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,(R Z2220 u108 108)⟩,⟨⟨(R u76 Z808 76),(R u121 Z2935 121),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R (R Z1339 u74 74) u122 122),Z3952,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z1809,Z4149,Z1809,Z1809⟩,Z2379⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2487 u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z945,(R Z3206 u122 122),Z945,Z945⟩,⟨Z1553,Z4024,Z1553,Z1553⟩,(R u101 Z1985 101)⟩,⟨⟨(R u76 Z541 76),(R u100 Z2689 100),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u85 Z1062 85),Z3298,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1628 u28 28) u64 64),Z4070,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z2837,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,⟨Z1213,Z3792,Z1213,Z1213⟩,⟨(R u100 Z1754 100),Z4132,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u101 Z2307 101)⟩,⟨⟨(R u76 Z816 76),(R u121 Z2941 121),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3968,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R u100 Z1866 100) u108 108),Z4161,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2421,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z3037 121),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1475 85),(R Z3979 u62 62),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 Z1895 101)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z2589 u122 122),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z985,(R (R (R Z3233 u59 59) u61 61) u64 64),Z985,Z985⟩,⟨Z1583,(R Z4040 u26 26),Z1583,Z1583⟩,(R u101 Z1998 101)⟩,⟨⟨(R u76 Z546 76),(R u101 (R u85 Z2746 85) 101),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u85 Z1107 85),Z3339,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1646,Z4086,Z1646,Z1646⟩,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122)⟩,⟨⟨Z713,Z2852,Z713,Z713⟩,⟨(R u121 Z1265 121),Z3885,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z1796 100),(R Z4139 u62 62),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u106 Z2362 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2432,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z920,(R u121 Z3132 121),Z920,Z920⟩,⟨Z1533,Z3992,Z1533,Z1533⟩,(R u101 Z1932 101)⟩,⟨⟨(R u76 Z184 76),Z2641,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1018,Z3259,Z1018,Z1018⟩,⟨Z1597,(R (R Z4048 u26 26) u62 62),Z1597,Z1597⟩,Z2045⟩,⟨⟨Z554,Z2794,Z554,Z554⟩,⟨(R u85 Z1157 85),Z3579,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4102,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2217 u108 108)⟩,⟨⟨Z780,Z2907,Z780,Z780⟩,⟨Z1319,Z3913,Z1319,Z1319⟩,⟨(R u100 Z1800 100),(R Z4144 u50 50),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u106 Z2372 106)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z2477,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z929,Z3200,Z929,Z929⟩,⟨Z1541,Z4008,Z1541,Z1541⟩,(R u101 Z1937 101)⟩,⟨⟨Z512,(R u100 Z2683 100),Z512,Z512⟩,⟨(R Z1036 u92 92),Z3263,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1603,Z4060,Z1603,Z1603⟩,Z2061⟩,⟨⟨Z564,Z2803,Z564,Z564⟩,⟨Z1199,Z3620,Z1199,Z1199⟩,⟨(R u100 Z1750 100),Z4128,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2221 u108 108)⟩,⟨⟨(R u76 Z809 76),(R u121 Z2937 121),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z3959 u62 62),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨Z1810,(R Z4152 u62 62),Z1810,Z1810⟩,Z2388⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u121 Z2516 121),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,(R Z3207 u122 122),Z968,Z968⟩,⟨Z1559,Z4025,Z1559,Z1559⟩,(R u101 Z1986 101)⟩,⟨⟨(R u76 Z542 76),(R u100 Z2692 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u85 Z1066 85),Z3300,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z4071 u50 50),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u121 Z2102 121)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z2838,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1215,Z3861,Z1215,Z1215⟩,⟨(R u106 Z1755 106),(R Z4133 u50 50),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u101 Z2311 101)⟩,⟨⟨(R u76 Z820 76),(R u121 Z2942 121),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R Z1389 u92 92),Z3971,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z4163 u62 62),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2413⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2696278 ok2696278)
