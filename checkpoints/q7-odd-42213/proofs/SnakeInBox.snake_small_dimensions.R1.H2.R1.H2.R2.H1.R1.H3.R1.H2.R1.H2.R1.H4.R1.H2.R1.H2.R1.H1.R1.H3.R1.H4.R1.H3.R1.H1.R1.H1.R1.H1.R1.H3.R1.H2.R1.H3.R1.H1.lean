import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2601695 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772057652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 62127843385361) (lf 1157564759124410608)) (node (node (lf 112711552868493) (lf 139652339056726) (lf 112711552868493) (lf 112711552868493)) (lf 103915996995749) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 47832446984211) (lf 851282596235411612) (lf 62129454243881) (lf 3441023)) (node (lf 794649) (lf 8486430125394151096454) (lf 2056419) (lf 13087522846))) (node (node (node (lf 9463472261) (lf 138550679928886) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 132506252353737) (lf 3547567)) (node (node (lf 114910844559501) (lf 16643981419) (lf 114910844559501) (lf 114910844559501)) (lf 170427993604118) (lf 140202833862871) (lf 3391829)) (node (lf 1261021641035644936) (lf 140200551833759) (lf 68727060930605) (lf 126453501706256)) (node (lf 99517145063557) (lf 936859236700815496) (lf 17181909176) (lf 12215148598))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 16040452263) (lf 117112149942421) (lf 3309861)) (node (lf 14161207443) (lf 136901614297257) (lf 6510338129) (lf 3359079)) (node (lf 103914386186389) (lf 1613893) (lf 110620845065368920025317422) (lf 14362001432)) (node (lf 96218610196615) (lf 6241787981) (lf 141304224653501) (lf 1335403))) (node (node (node (lf 40134926016521) (lf 117661971955796) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833297) (lf 122060220809366) (lf 3359031)) (node (lf 117108525670547) (lf 4094124085) (lf 1892455) (lf 3506545)) (node (lf 999903581552459926) (lf 47834058006599) (lf 62129856913457) (lf 109961632350236)) (node (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 140204578824383) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 123709085573321) (lf 3162371)) (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 103916265447573) (lf 1826911) (lf 3457353)) (node (lf 100615985488019) (lf 4228309023) (lf 66528037642313) (lf 9663873040)) (node (lf 303139) (lf 44535120453641) (lf 1859763) (lf 123155906297886))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 8855446076609906966728) (lf 3277077)) (node (node (lf 936845489248256140) (lf 17046683755) (lf 936845489248256140) (lf 936845489248256140)) (lf 101717107957911) (lf 140202833862815) (lf 3473751)) (node (lf 102815008792731) (lf 1144019321196232862) (lf 16175177901) (lf 139647641436176)) (node (lf 12148121765) (lf 647235) (lf 17114833147) (lf 1597603))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 117112082825364) (lf 3375401)) (node (lf 1220629) (lf 136351858458792) (lf 15101313232) (lf 3506535)) (node (lf 86321998758028) (lf 117111747322053) (lf 132507192058031) (lf 1925144)) (node (lf 127004935774343) (lf 14027432133) (lf 139105000063164) (lf 16643981347))) (node (node (node (lf 110512261111943) (lf 15772319828) (lf 110512261111943) (lf 110512261111943)) (lf 1080961228892078224) (lf 6376104027) (lf 3506487)) (node (lf 117110136348821) (lf 4094074909) (lf 1612345848116068390) (lf 3424633)) (node (lf 253981) (lf 98531217785703672605851654) (lf 13577312605488242360368) (lf 126454307012636)) (node (lf 101716168335497) (lf 14027448463) (lf 1153061708313116862) (lf 131952670539816)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 123709085573265) (lf 3252619)) (node (node (lf 96217938927759) (lf 15435915366) (lf 96217938927759) (lf 96217938927759)) (lf 846777897163571348) (lf 69825364451415) (lf 3195211)) (node (lf 118208171532423) (lf 69823216705591) (lf 893035) (lf 10939924496)) (node (lf 1466531) (lf 99135754491495030974873608) (lf 991317) (lf 136350046027806))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 14295916691) (lf 3408153)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 140202699579599) (lf 3178845)) (node (lf 981871590655615122) (lf 175926021685296) (lf 16980484269) (lf 1335320)) (node (lf 30239724216359) (lf 1695949) (lf 17114816699) (lf 14228414548))) (node (node (node (lf 13356032135) (lf 117661166649416) (lf 13356032135) (lf 13356032135)) (lf 7583703081) (lf 188022797295686) (lf 3506473)) (node (lf 46731190542357) (lf 12685107355) (lf 17181712592) (lf 3211631)) (node (lf 103364630315148) (lf 117111478853765) (lf 140203773452495) (lf 17046683672)) (node (lf 127005875298439) (lf 13758931085) (lf 210015244632126) (lf 17046683683))) (node (node (node (lf 110512261177481) (lf 139652204838996) (lf 110512261177481) (lf 110512261177481)) (lf 12550856883) (lf 14967070875) (lf 3375425)) (node (lf 1237015) (lf 8389107741) (lf 131407143297191) (lf 3539321)) (node (lf 794655) (lf 127008023060679) (lf 132507192107185) (lf 138548935098396)) (node (lf 792726454291169416) (lf 16040845519) (lf 141304359002337) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 12214689846) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 114912724066449) (lf 3350935)) (node (node (lf 113810124955783) (lf 138553901154406) (lf 113810124955783) (lf 113810124955783)) (lf 1499191) (lf 123710025195735) (lf 3342667)) (node (lf 963857191810515078) (lf 140200551866551) (lf 1925347) (lf 13087408144)) (node (lf 29139809902597) (lf 114912455614661) (lf 696373) (lf 11275624488))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 8043744303020015894674) (lf 3293467)) (node (lf 10403094675) (lf 855785096552431766) (lf 9371954918371161194702) (lf 3318163)) (node (lf 4093878299) (lf 1614019) (lf 1957999) (lf 548888)) (node (lf 56628540137479) (lf 1794255) (lf 1711436585126035516) (lf 15033720928))) (node (node (node (lf 40133852209157) (lf 131954818023496) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849705) (lf 1540282755446259734) (lf 3309867)) (node (lf 83417800140907063963435012) (lf 12550824091) (lf 15839543460) (lf 3375473)) (node (lf 122606218076303) (lf 13758931077) (lf 9372026984762366017742) (lf 98966515908636)) (node (lf 1384489) (lf 6376005711) (lf 141304358985967) (lf 11274838056))) (node (node (node (lf 900812294115631236) (lf 15772336214) (lf 900812294115631236) (lf 900812294115631236)) (lf 1482805) (lf 51133398294557) (lf 3547567)) (node (lf 47830836387863) (lf 103915996946589) (lf 130857387475110) (lf 3416479)) (node (lf 237585) (lf 118211393151111) (lf 1085498367919390896) (lf 92369580261406)) (node (lf 483373) (lf 62127843434569) (lf 141304224751857) (lf 116560312827956))))) (node (node (node (node (node (lf 1106053) (lf 131953475846196) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 62128917192721) (lf 1157564759124345056)) (node (node (lf 95118293049477) (lf 126458870415456) (lf 95118293049477) (lf 95118293049477)) (lf 103915996995733) (lf 105181121531399715726917660) (lf 3375433)) (node (lf 47832447049751) (lf 1135011022429847708) (lf 66527500755017) (lf 3473791)) (node (lf 794641) (lf 8486466157489704943750) (lf 2056403) (lf 109961766567966))) (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 123709085524113) (lf 3383707)) (node (node (lf 792713258540826760) (lf 16644923512) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396149973036613654) (lf 123710025162911) (lf 3473749)) (node (lf 10404224882845128286226) (lf 140200551768223) (lf 13429788191944845393964) (lf 131951059927056)) (node (lf 12148088997) (lf 110514207752328) (lf 17181909176) (lf 548899))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 14295908548) (lf 3211559)) (node (lf 12013756563) (lf 136901614280873) (lf 1585320401457348688) (lf 3408231)) (node (lf 103914386186381) (lf 46734412161093) (lf 110621361574202983892762670) (lf 15033171992)) (node (lf 127005338443943) (lf 7315529805) (lf 140754468946156) (lf 1925283))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 132503030800529) (lf 118211594469526) (lf 3408183)) (node (lf 117110136283283) (lf 4094124061) (lf 61029808136231) (lf 3539313)) (node (lf 999903581552459918) (lf 56630687899719) (lf 62129856716849) (lf 116558702215196)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 1153061709118554334) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 132505178595529) (lf 3187075)) (node (node (lf 918828892453707908) (lf 136354475212896) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973625493) (lf 69825498701911) (lf 3490121)) (node (lf 118208171532435) (lf 8523341879) (lf 66528037642281) (lf 85771570872336)) (node (lf 319523) (lf 44535120437257) (lf 1728691) (lf 126454441230366))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 8855378520966094717072) (lf 3211543)) (node (node (lf 936845489248256136) (lf 17047576702) (lf 936845489248256136) (lf 936845489248256136)) (lf 105015777091751) (lf 140202699612375) (lf 3490135)) (node (lf 120407194837147) (lf 516157) (lf 139104396091597) (lf 10469212184)) (node (lf 12148056197) (lf 745551) (lf 16980599003) (lf 13422362659))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (lf 7583703087) (lf 14295793812) (lf 3408169)) (node (lf 29138736029715) (lf 4228358203) (lf 17181712606) (lf 3539303)) (node (lf 103364630364308) (lf 13758963909) (lf 140203907735759) (lf 16107044888)) (node (lf 100617059360903) (lf 15906513101) (lf 140754468831420) (lf 16644333688))) (node (node (node (lf 92918464454789) (lf 131955623329876) (lf 92918464454789) (lf 92918464454789)) (lf 12282405043) (lf 1558297154291458074) (lf 3522871)) (node (lf 117110136283269) (lf 8389107765) (lf 13208364209916567142438) (lf 3449251)) (node (lf 253977) (lf 118211393167559) (lf 13577312604388730732592) (lf 15771861020)) (node (lf 101716168319113) (lf 14966972615) (lf 1148555359906676926) (lf 136350717116456)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 132505178595473) (lf 3260675)) (node (node (lf 113810124972175) (lf 15772467302) (lf 113810124972175) (lf 113810124972175)) (lf 828761849185206420) (lf 69825364418639) (lf 3244363)) (node (lf 118209782210711) (lf 69823216672799) (lf 909419) (lf 92368640737296)) (node (lf 1859747) (lf 12101532526851584983048) (lf 991285) (lf 138549069316126))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 14698602707) (lf 3490073)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 855785096552530086) (lf 122609976598687) (lf 3277149)) (node (lf 981886983818403986) (lf 1597507) (lf 15906480301) (lf 11274616856)) (node (lf 30239321546759) (lf 1679555) (lf 16846119099) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 123158724870216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695639569) (lf 188022797295638) (lf 3522857)) (node (lf 29138736029701) (lf 16845873339) (lf 1892579) (lf 3244399)) (node (lf 87421577519247) (lf 13490495621) (lf 140203773452463) (lf 86871887822876)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 210015244501054) (lf 17046986878))) (node (node (node (lf 756683911430455428) (lf 123159664394326) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282388627) (lf 14698569883) (lf 3440961)) (node (lf 30238247673875) (lf 103916399665309) (lf 130857387704518) (lf 3187075)) (node (lf 1946361873) (lf 118210990497927) (lf 141303419363537) (lf 139648446742556)) (node (lf 828755251310133384) (lf 16040714383) (lf 141304358969585) (lf 12080144436)))) (node (node (node (node (lf 2483200005) (lf 15772074038) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 132506252353741) (lf 3449251)) (node (node (lf 113811198828687) (lf 139653412798566) (lf 113811198828687) (lf 113811198828687)) (lf 34638307581975) (lf 140202833862875) (lf 3359055)) (node (lf 963870385950048390) (lf 140200551866527) (lf 2056427) (lf 109960827043856)) (node (lf 10773132750418740527108) (lf 110514274869385) (lf 2039929) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 1744981) (lf 3522845)) (node (lf 12013707411) (lf 855784546461073558) (lf 9371954918371161129118) (lf 3375457)) (node (lf 6241624093) (lf 1630403) (lf 69826572574823) (lf 1597464)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 141304224768237) (lf 15435874339))) (node (node (node (lf 40134925950981) (lf 136352864600136) (lf 40134925950981) (lf 40134925950981)) (lf 132503030849681) (lf 118211661586583) (lf 3326251)) (node (lf 83418980732527781374738436) (lf 16845856923) (lf 15168209060) (lf 3441009)) (node (lf 122608365592731) (lf 14295801989) (lf 8855513644349823500462) (lf 100066027552796)) (node (lf 10920688686960707141640) (lf 7449731143) (lf 141304358985951) (lf 13087604776))) (node (node (node (lf 86321394720901) (lf 131955757547606) (lf 86321394720901) (lf 86321394720901)) (lf 33538661720085) (lf 53332555767837) (lf 3178821)) (node (lf 30238247673863) (lf 139100905971885) (lf 1071983720075411622) (lf 3359103)) (node (lf 794653) (lf 127007486173319) (lf 9445818464107209818288) (lf 98966650126366)) (node (lf 10994736881380318609442) (lf 62127843418185) (lf 141304224751841) (lf 117659824472116))))) (node (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 101553310987325458780586000) (lf 1157564758855909600)) (node (node (lf 112710479093893) (lf 15033262176) (lf 112710479093893) (lf 112710479093893)) (lf 99517816152213) (lf 105181121517887267174711324) (lf 3408201)) (node (lf 47832446984199) (lf 1564735) (lf 66527500754985) (lf 3506559)) (node (lf 10625756948515482959888) (lf 1646665) (lf 2056371) (lf 116558836432926))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 132505178546321) (lf 3490067)) (node (node (lf 936828446616682632) (lf 16912449643) (lf 936828446616682632) (lf 936828446616682632)) (lf 105015777091763) (lf 140202833862863) (lf 3359063)) (node (lf 10404369013426501156891) (lf 860289795624386718) (lf 16980517101) (lf 136349106503696)) (node (lf 11342749829) (lf 114362699792520) (lf 2039992) (lf 1597475))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 14295908500) (lf 3227943)) (node (lf 14161240211) (lf 101717040857256) (lf 141302345490641) (lf 3424615)) (node (lf 103914386137229) (lf 46734143692805) (lf 140203907735783) (lf 15435874328)) (node (lf 100616656707719) (lf 7315497029) (lf 1153060609606910140) (lf 16107044899))) (node (node (node (lf 92918464454791) (lf 126458065109076) (lf 92918464454791) (lf 92918464454791)) (lf 1080961229026328744) (lf 122060220711062) (lf 3424567)) (node (lf 99516339626117) (lf 8389107771) (lf 1612349146718330950) (lf 3252619)) (node (lf 999903581552427150) (lf 47833655336967) (lf 13577312605488510992464) (lf 117658213859356)) (node (lf 101716168335525) (lf 14966989007) (lf 1153061709118554302) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 114912858284177) (lf 3195139)) (node (node (lf 87420906365063) (lf 138553498501216) (lf 87420906365063) (lf 87420906365063)) (lf 103915996881045) (lf 53332690001951) (lf 3539273)) (node (lf 118209782145171) (lf 8523341871) (lf 62129453998121) (lf 86871082516496)) (node (lf 1351843) (lf 12101532530700077023300) (lf 137454121795762) (lf 10604077086))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 14430150867) (lf 3326231)) (node (node (lf 936845489248239752) (lf 136355548954736) (lf 936845489248239752) (lf 936845489248239752)) (lf 105015777091735) (lf 122610245099679) (lf 3539287)) (node (lf 120407060603027) (lf 516145) (lf 139104396091565) (lf 10603446296)) (node (lf 6641602578041397330052) (lf 745539) (lf 16980598971) (lf 13423108168))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 7583703085) (lf 1761367) (lf 3424553)) (node (lf 46730922074131) (lf 4094124059) (lf 140752589668560) (lf 3195245)) (node (lf 103364630364300) (lf 112713432342661) (lf 140203907735727) (lf 16643981336)) (node (lf 127005875364007) (lf 14027432077) (lf 2089087) (lf 16912449571))) (node (node (node (lf 110510650499205) (lf 136353669906516) (lf 110510650499205) (lf 110510650499205)) (lf 12550840499) (lf 14967070931) (lf 3326271)) (node (lf 810733704834072708) (lf 4094009373) (lf 1612349146650951718) (lf 3473785)) (node (lf 6509813785) (lf 127007486189767) (lf 141303419363565) (lf 131951865233436)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 141304359002361) (lf 138549740404776)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 123709085556937) (lf 3293443)) (node (node (lf 113811198713999) (lf 131956831289446) (lf 113811198713999) (lf 113811198713999)) (lf 846776247694688404) (lf 69825364418591) (lf 3260747)) (node (lf 118209782145159) (lf 96114251522628260181950494) (lf 1941739) (lf 98965710602256)) (node (lf 1351717) (lf 12101532530700077023240) (lf 1024085) (lf 139648580960286))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 14430134419) (lf 3522841)) (node (node (lf 1234000593027235859) (lf 139654620758136) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 855785096552530070) (lf 140202699579551) (lf 3293533)) (node (lf 981886983952621714) (lf 565315) (lf 139104127393965) (lf 12080021528)) (node (lf 56628540153895) (lf 1794253) (lf 9372081034554964132026) (lf 14362632278))) (node (node (node (lf 1122313) (lf 126457259802696) (lf 1122313) (lf 1122313)) (lf 7583703057) (lf 188022327394326) (lf 3195179)) (node (lf 46730922074117) (lf 12819325083) (lf 15906414757) (lf 3285391)) (node (lf 122606218076311) (lf 14295867589) (lf 131407143362735) (lf 10940022812)) (node (lf 8486322024707362447522) (lf 1062963875027648652) (lf 1720444884026638398) (lf 98967321215016))) (node (node (node (lf 900812293645844612) (lf 126458199326806) (lf 900812293645844612) (lf 900812293645844612)) (lf 12550824083) (lf 16846119067) (lf 3506497)) (node (lf 47830433718291) (lf 139100906021045) (lf 130857387704486) (lf 3219847)) (node (lf 237593) (lf 127007083520135) (lf 1153054011731837136) (lf 10603487262)) (node (lf 828759099802173576) (lf 8781650092566125265038) (lf 141304358969569) (lf 13087703092)))) (node (node (node (node (lf 4630683653) (lf 131953610063926) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 123709085556881) (lf 3482023)) (node (node (lf 927837191354310790) (lf 16107044971) (lf 927837191354310790) (lf 927837191354310790)) (lf 170428463505446) (lf 123710025195679) (lf 3211601)) (node (lf 1677910037) (lf 105015642808479) (lf 1941613) (lf 116557896908816)) (node (lf 99517413531813) (lf 114362699792580) (lf 25233924200) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 51132995510293) (lf 3244321)) (node (lf 14161191059) (lf 101717107974313) (lf 9371950412022486253726) (lf 3490145)) (node (lf 85837127663780156267462668) (lf 1728707) (lf 69826572574799) (lf 13422362648)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 141304224768189) (lf 15436374118))) (node (node (node (lf 22541666230281) (lf 138551887888456) (lf 22541666230281) (lf 22541666230281)) (lf 97318390276241) (lf 122609976533143) (lf 3391797)) (node (lf 83418980840616371454885892) (lf 9224227824150620029082) (lf 129757540286628) (lf 3457393)) (node (lf 855771350710796430) (lf 7822338331541218279556) (lf 9372026984762365821102) (lf 10469531676)) (node (lf 10920940892388331929636) (lf 5302181903) (lf 141304358985919) (lf 109962437656616))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136010772) (lf 51132995575837) (lf 3227973)) (node (lf 47830433718279) (lf 139100905971869) (lf 66528037642343) (lf 3383707)) (node (lf 204817) (lf 127008023044231) (lf 1153054011731607728) (lf 100066161770526)) (node (lf 1433773) (lf 62128917192777) (lf 141304224686305) (lf 123157382692916))))) (node (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 101553901350691461298487312) (lf 1157563659344281824)) (node (node (lf 112711552966797) (lf 15772418144) (lf 112711552966797) (lf 112711552966797)) (lf 103916265447589) (lf 105181121531399715324264476) (lf 3424585)) (node (lf 84022336846697872777953286) (lf 8523341883) (lf 57731273269289) (lf 3539327)) (node (lf 1335331) (lf 40136939708425) (lf 1859795) (lf 117658348077086))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 132506252353681) (lf 3178773)) (node (node (lf 7674638247921714299016) (lf 16913358972) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957927) (lf 123710025097375) (lf 3424599)) (node (lf 87421711769747) (lf 1144019321196298414) (lf 16175177933) (lf 138548129792016)) (node (lf 99517413499013) (lf 114362699776136) (lf 17181909176) (lf 1335363))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 117112082825364) (lf 3309863)) (node (lf 7748434236364146507923) (lf 136351858475176) (lf 140752589668560) (lf 3457383)) (node (lf 846763051944411276) (lf 11953868503918561476612) (lf 132507192058063) (lf 876568)) (node (lf 127005875314855) (lf 7315628109) (lf 140754468946108) (lf 16107462768))) (node (node (node (lf 110510650499207) (lf 14227955796) (lf 110510650499207) (lf 110510650499207)) (lf 1080961229026295952) (lf 999917328870719638) (lf 3473719)) (node (lf 117108525670533) (lf 4094074925) (lf 1612349146718330918) (lf 3375481)) (node (lf 2080612377) (lf 56630687883271) (lf 13577312605488510992432) (lf 123155772080156)) (node (lf 101716705222823) (lf 16040730831) (lf 1153061709118423230) (lf 15771959336)))) (node (node (node (node (lf 1597575) (lf 109963377180726) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 132506252353743) (lf 3227907)) (node (node (lf 113809185431687) (lf 139653010145376) (lf 113809185431687) (lf 113809185431687)) (lf 846777897163571364) (lf 69825498701855) (lf 3162443)) (node (lf 100615985488007) (lf 8523341855) (lf 66527500509225) (lf 9663963152)) (node (lf 1368227) (lf 12101424440460528091144) (lf 1024121) (lf 131951999451166))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 14698586323) (lf 3375385)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 101717107859607) (lf 140202699612319) (lf 3440987)) (node (lf 120409073885339) (lf 499761) (lf 16980484301) (lf 286744)) (node (lf 1368103) (lf 12175328519692063703106) (lf 17114816731) (lf 14227767331))) (node (node (node (lf 13355901063) (lf 116561655005256) (lf 13355901063) (lf 13355901063)) (lf 3288670225) (lf 52232641372183) (lf 3457321)) (node (lf 29139004497941) (lf 12819341499) (lf 140752589668560) (lf 3309933)) (node (lf 846763051944411276) (lf 14295834821) (lf 132507191861423) (lf 16912449560)) (node (lf 127005338427527) (lf 15906480325) (lf 210015244632158) (lf 16912769148))) (node (node (node (lf 110512261111941) (lf 138552693194836) (lf 110512261111941) (lf 110512261111941)) (lf 12148170899) (lf 16846151899) (lf 3350935)) (node (lf 954848892909928580) (lf 8389107757) (lf 127008828350631) (lf 3506553)) (node (lf 253969) (lf 113812943986823) (lf 132507192107217) (lf 136349911810076)) (node (lf 828759099802173604) (lf 13893165199) (lf 141304359002353) (lf 139649252048936)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 132505178579145) (lf 3326211)) (node (node (lf 96217938911367) (lf 136354877866086) (lf 96217938911367) (lf 96217938911367)) (lf 846777897163456660) (lf 105784551419033653416149022) (lf 3293515)) (node (lf 819742003734659206) (lf 105015911309471) (lf 1958123) (lf 9664225296)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 1024053) (lf 11274616867))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 14698569875) (lf 3277083)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 140202699514015) (lf 3211615)) (node (lf 1286173) (lf 581699) (lf 9298240007368015970476) (lf 12214255640)) (node (lf 56627600613383) (lf 1695939) (lf 2072701) (lf 15033172003))) (node (node (node (lf 40134925950983) (lf 13422649416) (lf 40134925950983) (lf 40134925950983)) (lf 97318524493969) (lf 1540282755446259734) (lf 3244331)) (node (lf 46732801155093) (lf 16845889723) (lf 15839543492) (lf 3342703)) (node (lf 105014032031887) (lf 117111747289221) (lf 140203773255855) (lf 92369446043676)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 1720444884026638398) (lf 100066832859176))) (node (node (node (lf 900812294115631238) (lf 14362173526) (lf 900812294115631238) (lf 900812294115631238)) (lf 6863008549520194945170) (lf 1126021967331868826) (lf 3522881)) (node (lf 30238650343447) (lf 139100906021021) (lf 127008761233574) (lf 3375485)) (node (lf 6509797401) (lf 127008023109831) (lf 1153054011731837104) (lf 10940039198)) (node (lf 828759099802157192) (lf 1712209) (lf 141304358904033) (lf 109963242962996)))) (node (node (node (node (lf 4630814725) (lf 136351656640566) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 132505178579089) (lf 3514795)) (node (node (lf 5435957257) (lf 16108052592) (lf 5435957257) (lf 5435957257)) (lf 170428463505430) (lf 123710025162959) (lf 3375445)) (node (lf 1677893641) (lf 140200551833775) (lf 68727060930637) (lf 123154966773776)) (node (lf 11611218085) (lf 936859236700815496) (lf 2097401) (lf 12214255651))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 1531274456545656852) (lf 3326241)) (node (lf 10403111059) (lf 136901614297269) (lf 1843297) (lf 3514795)) (node (lf 86322065875085) (lf 1859779) (lf 69826572574767) (lf 14227767320)) (node (lf 100617059377319) (lf 5436448837) (lf 139105067180221) (lf 1925155))) (node (node (node (lf 40133852274697) (lf 139651399532616) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833321) (lf 122060220809414) (lf 3522869)) (node (lf 99516339626131) (lf 1548349) (lf 15839297700) (lf 3482023)) (node (lf 999886538786652302) (lf 1630279) (lf 1974385) (lf 13087506460)) (node (lf 10920940888539839889416) (lf 7449862223) (lf 141304358887647) (lf 116559507521576))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 101716973740181) (lf 105181121531399715726983244) (lf 3342661)) (node (lf 47832447000599) (lf 139100905906333) (lf 62129454243913) (lf 3408255)) (node (lf 6509764625) (lf 7896134315035445444742) (lf 1153054011597390000) (lf 10603749406)) (node (lf 1417379) (lf 53331750363153) (lf 141303956250849) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa5a45cc36308a1 0x22ee07281a705f2 0xa5a45ec26b0569 0x174a45fc0e50342) (w 0x13c1fa48c18626 0x8ec09a84a702ca 0x222461c205046e 0x12c422f408987a2)) (q (w 0x231e37e86a4918b 0x1b1c27448c98d06 0x198230ec6a90c3a 0xa7c31788cb8dfa) (w 0x233e24788c0919b 0x1742468c58909e9 0x68c14a48d38a76 0x178a46ac58b0882))) (q (q (w 0x14942e148d78b06 0x4d246dc5ab11b3 0x23760a4815105a2 0x1a9c30d87010ba5) (w 0x129c24e83bc91bf 0xbc070801491c3 0x1112471c443088a 0x40c14f48e58b06)) (q (w 0x23a62d485c291cf 0x51a475c6fd0df5 0x114a476c12701be 0x40c24a88ef91be) (w 0x3ac1a8844691e3 0x9cc138813291e7 0x23de2f688e891eb 0x23e64018525100d)))) (q (q (q (w 0x23ee435852510dd 0x1b9a47ec2c30b49 0x1a7a47fc6fb0dfa 0x114421f86a50dfa) (w 0x24062d485c68d3f 0x17c42d482fb0b8d 0x24162f6859e9207 0x241e36386df0d51)) (q (w 0x1a82484c3210569 0x149426b46a18df2 0x13da486c34f1217 0xdc427b490f838e) (w 0x1af635f86bc9223 0x1182489c37108c5 0xd2422149158946 0x24662d485c4922f))) (q (q (w 0x174a48dc37308c9 0x1bf4338491d8616 0x24862f88900923f 0x1342315c62b020d) (w 0x1bf436c49238842 0x172a493c6c1124b 0x1ae434b49298a4a 0x24ae0fd83af0cb2)) (q (w 0x1142496c26f0521 0x67414b43dd87ba 0x7ec30c865a925f 0x24c621684448cb7) (w 0xe92499c2fd0b8d 0x18b249ac3a30792 0x864105462d8c32 0x197637c865c926f))))) (q (q (q (q (w 0x1be63e588450029 0x118a422c52b0b95 0x16a4499493986e6 0x24f617e82909277) (w 0x82a49fc1bf0571 0x247c37d49418632 0x250e2f685a0923f 0x7ca4a2c2c30b41)) (q (w 0x1ba24a3c18d031e 0x1bf436046e98dd6 0x252629285748d83 0x11da4a5c58b056d) (w 0x19640fd494d8b56 0x253e25484ce8cb3 0x11da37dc9250df5 0x52096c437025a))) (q (q (w 0x24f23c0c7770f02 0xb426d492584d6 0x39c225493d805e 0x10c41de80150692) (w 0x111a4a8c8e3085e 0x176c2da4953869e 0x176e103820508de 0x255639a82bf0e6d)) (q (w 0x110a4abc5970e9d 0xc2c14e495986aa 0x257628e84d892b7 0x12e24afc17b0e55) (w 0x5940ae83eb08e2 0x116431086ac8973 0xd3c26d49618cd6 0x25962d9858c92c7)))) (q (q (q (w 0xcec1b6895112bd 0x259e3a48051031e 0x7742b5819512b9 0x25ae0b8872c92d3) (w 0x63c19d858311c5 0x25b60bd872b00a2 0x7724b7c9570e69 0x10b44714971832a)) (q (w 0x1440c7833b06fe 0x25ce16285a491c7 0xd041c6497583b2 0x1434311844b0d06) (w 0x1d2c35280e707fa 0x17e42458451002a 0x16344b787510862 0x25d415582a70bd6))) (q (q (w 0x1440c7835f0676 0x169439e84ef09e2 0x1d041f5896d0b3e 0x5ec39588e306ee) (w 0x1aac228496f92ce 0x122c14e86690c3e 0x2ac38449778616 0x188c338833104aa)) (q (w 0xc14175829d0cc2 0x17cc2f5874f0e96 0x1cdc4bb87510bda 0x1ccc0f481c703ce) (w 0xddc1f5874112de 0x25b447183ef07c6 0xd7c39a817b0e56 0x16944b384f1035e)))))) (q (q (q (q (q (w 0x65426c496d8b3e 0x25be286825103ba 0x25741a0828b088d 0x1b6c345856b071a) (w 0x1934328861b0c3e 0x14dc2f5858312de 0x1d241af83b107d6 0x1d2c286825107fa)) (q (w 0x25be471895e92bb 0x6bc2f685f312ba 0x7f4399859f0e7a 0xb0c15f81d3047a) (w 0x2576028818f0b4a 0x1c044bcc6eb0d4d 0x25ba4bec45112f7 0x1d444bb874106ee))) (q (q (w 0x25b413c895512ba 0x13c40d7835f0b4a 0x25aa4aec96709de 0x1bac343496782ca) (w 0x25be2d485e292db 0x1c04332c6eb0cc9 0x174c4c0c29d12ff 0x261603087089307)) (q (w 0x135c26d82250a6d 0x262617d820a930f 0x2622326c6eb0c99 0x1a9c228498985ea) (w 0x1984150498b8c36 0x9ac149498d8c46 0x26462458450931f 0x1cfc4c9c5950e9d)))) (q (q (q (w 0xabc1558966932b 0x17b43a889770e6e 0xdfc1f785a5132a 0x6bc1af833b089a) (w 0x259e1c2895d00a2 0x1cb44cbc12b08ed 0x16ac0bd81710e56 0x1d2419d83bd0866)) (q (w 0x259e4b3874106ee 0xd044ccc52f09ad 0x1b6c32889689337 0x1a1c345861b0c3e) (w 0x25a62868251071a 0x7944cec52f09b1 0xd7c2d289690e66 0x2924b4c4ef035e))) (q (q (w 0x266c4b4499f80fe 0x1d2c1fe84ef12ce 0xf2c26b49678bf2 0x266e21483c912d3) (w 0xbde17b82ff0415 0x5429a802f07a9 0x4a405c83bd0416 0xbdc0a8814d0256)) (q (w 0x542d5812c8a6b 0x14d403f807b077a 0x57c16a83268a6b 0x186430b432782ca) (w 0x186613780c68c2f 0xa4418b82210415 0x268613588bd0526 0x264a4d1c2710b19))))) (q (q (q (q (w 0x259e4ae873f12ce 0x19a44d2c6bf0d55 0x26a64ae8994934f 0x12e40b180bf0235) (w 0x14d411f823d039a 0x5c4384872b0e5a 0x130c1fb840302f6 0x1440c784bf0676)) (q (w 0x1d043a8848b0e92 0x14d606f892c8807 0x174a496c35f12ed 0x26b615a89ab860a) (w 0xc3c15a81090e59 0x26be13985d3060a 0x26bc4d8c59912a9 0x1144353861b0e02))) (q (q (w 0x26be39b85ed0ea2 0xef40a784730b19 0x135c29780290b76 0xa9c49e835309b6) (w 0x53e39b87490676 0x249249ec2710415 0x53c2d249b381ca 0x73417b89af002a)) (q (w 0x11ec395892d0e6e 0x1a9431186bb0806 0x17b43a8848b08a2 0x63c19d874b1352) (w 0x1d242778051035e 0x1cf41b8874106da 0xd7c4ae873f12ce 0x53c2fc8992829f)))) (q (q (q (w 0x22f20a7c95d0e7e 0x100e39b873512aa 0x16944aa830b1305 0x16543a785ed0ea2) (w 0x6bc0a784890b32 0x16320a7c95d0e7e 0x166439f447b8b56 0x1aee2ca873e8d4b)) (q (w 0x15d20a7c14f0b3d 0x1152496c57d043e 0xa8c334861f0d56 0x187c33482a092bb) (w 0x79c0e946ab8d56 0x16c410541e7846a 0x194412881e092cf 0xff41ca868b0c3e))) (q (q (w 0x1afc345461f8a1a 0xe544d7c6511353 0x188431a49b583c2 0x184430780008c6b) (w 0x184609481608c1f 0xad24dbc43312c9 0x24f60c781cd127a 0x194a4dcc26b051d)) (q (w 0x188433546538c42 0x26ee0e1820a8cd7 0x26f61fe850d0729 0x26e2310c6210cbd) (w 0xafc4c7465f8352 0x27061fe838c937f 0xe4a32bc65703f5 0x1a4c1d749c380c6))))))) (q (q (q (q (q (q (w 0xbe4179820a8d27 0x1b7636f86dc938b 0x271e2f685f3115d 0x271c45b85f91161) (w 0x24cc2c28294938f 0x12bc4cb49c985fa 0x166440449cb8b5e 0x53e0c0814e939b)) (q (w 0xa424e7c02500e9 0x17e42cf49d18442 0x188c330895a93a7 0x1a2636f86888c47) (w 0x26e24eac0c304ed 0x17c38949d7857e 0xafc45e49d980c6 0x277629884d893b7))) (q (q (w 0x182630586090001 0x1152305c599100d 0x277e07f86ab8d56 0x193a4f0c2bf0b49) (w 0x3c422b464f8dbe 0x259e28d896693c7 0xa8a4f2c12b0779 0x16a42f249e78612)) (q (w 0x79e0c781e693d3 0x11824f5c35f1321 0x1c0448e49ed885a 0x115c30dc6a70c36) (w 0xd6c26d46a78916 0x27c6078845493df 0x52a4f9c5971041 0x25441bf49f5824e)))) (q (q (q (w 0x2546028818f0676 0x238a4fbc07d0151 0x2a2471c95106e2 0xd6c225495184c2) (w 0x10c4139858c93f3 0x27f609380c693f7 0x10c413989ff81c2 0x280e18d85ea9403)) (q (w 0x1db2502c1770eb1 0x16644374a0784a2 0x198437e86489413 0x23c618988f08cc3) (w 0x2182505c5991021 0x4ac0a54a0d8b32 0x284618785d2941f 0x284e16d82d90b19))) (q (q (w 0x280a50ac5951021 0x16543fc4a038b62 0x28661108302942f 0x286e2e786fb0acd) (w 0x21ca50ec48b1239 0x165c3fe49df93be 0x28862cc8862943f 0x1ff4511c5971119)) (q (w 0x289e15f85a0944b 0x5940b083ef13c9 0x13221f7c33b11c2 0xf3c26c49e58946) (w 0x165c45b4a2989b6 0xf8c2644a2b8bf6 0x5d43b988e307d6 0x53c44787511156))))) (q (q (q (q (w 0x28b62ca88b691c7 0x167c2fd88e310e2 0x218a471c14f111e 0x17b45124a2f8b2a) (w 0x53c2cf88e30bea 0x17b45114a2593c2 0xf4c0534a238bea 0xd7c4ef4a31939e)) (q (w 0x6bc51288150e86 0x53c2cf88e30bea 0x136c51884d693bf 0x10b42234a31930e) (w 0x1004518871e9467 0xe4c1ca834107ee 0x78432886bf0d16 0xdc442980630a1a))) (q (q (w 0x221c277835f13be 0x8fc11a874304a2 0x22242f68a2503a6 0x63c0ec81af0be6) (w 0x167c47185f500a2 0x23f43f144ef829e 0x167c47185f509de 0x17b44468a1f029e)) (q (w 0x53c2cf88e30bea 0x1a2e24a8a1089df 0x1434471c06303c1 0x161410c828e93bf) (w 0xe52508c21f0b8a 0x2440554a1f8802 0x28c629d85ce944b 0x1c0237dc6fb0ad1)))) (q (q (q (w 0x17fc2d04a358dd6 0xca41008264946f 0x134c27b4a39846e 0x1400181189477) (w 0x28fe03e8150947b 0x117a520c5530415 0x126422f4a43893e 0x10d42314a458866)) (q (w 0x17438d4a47821a 0x12a42f34a4980c6 0x13ac48384549497 0x13c02882b6920f) (w 0x293e1f6855c949b 0x249e2b3892709c9 0x13d2528c8c90725 0x1bac36d4a5389a6))) (q (q (w 0x295e36c856894ab 0x175a52cc4951181 0x175e36286eb0e02 0x1b1252dc41509a1) (w 0x23843bd4a35946a 0x1372470c7f51002 0x1b7c363428d851a 0x1b7e20784ce8d8f)) (q (w 0x2976207849f099d 0x1e4a52fc4990995 0x298643f88b7092a 0xa4c14882cf1431) (w 0x1a1e52a86869433 0x18420083970ad6 0x298e048824694ab 0xaca532c35f09ed)))))) (q (q (q (q (q (w 0x231c3734a67839a 0x29ae09482dc94d3 0xa5a536c97b08a5 0x52a537c023004a) (w 0x141442a4a718252 0x16444374a738a1e 0x171253bc58f14eb 0x8dc49b4a798a4a)) (q (w 0x29ee02384f6926f 0xe5a53ec589051d 0x16241494a7f8802 0x185e30b80009503) (w 0xe5a541c4a108c9 0x74415b4a8580c2 0x2a2621180aa950f 0x2aa545c09102c9))) (q (q (w 0xb3c1944a8d811a 0x250618f89408653 0xaca547c1ab0525 0x8f415b4a918482) (w 0xe52549c26b117a 0x100429d85690d0e 0x22f45498328952b 0x2a5e1ba83a48653)) (q (w 0x159a4e8c9d10525 0xb4c2c64a998a76 0x19de33c86769537 0xc7415c823f02c9) (w 0x2a7e4a088bc953b 0x2a8624a8a6d0d15 0xca2551c21904c9 0x9ac1488a931342)))) (q (q (q (w 0x1c24129874a8653 0x2a9e04983f4954b 0x241e29d8363120d 0x2aa6022804b0145) (w 0x2aae005800301dd 0x1b12556c04d0565 0xd2c26b46c58dd6 0x134c27946eb8a4e)) (q (w 0x1c0424a898a955f 0x179c2a689669317 0x142c42c4ab18bd2 0x160426e4ab38a1e) (w 0xc6c2f34ab58b86 0x22255bc9670416 0x63c0ea40898056 0x9de0c8827683ab))) (q (q (w 0x15622dac51b0b69 0xcec1c145598a2e 0x156e28b855a8707 0xdfa1c0c33b0701) (w 0xcf421c437f8676 0xd7619c835c8873 0x75a0e9c18f03a5 0x145c2ae41d7831e)) (q (w 0x14de28a85368abb 0x27520d6c18d0359 0x63449b49d585b2 0x293e28b8a4e926f) (w 0x6f2291c5110a45 0x62c0dd41bd8316 0xd1e19a83468377 0x150a1b4c33706d1))))) (q (q (q (q (w 0x144c2a045438a26 0x66e0c4819a8a83 0x279a55cc2c10b49 0xbec50849e78206) (w 0xf7624983dc9423 0x241a52ac25314a9 0x8e4461490789fe 0x230e54989a08473)) (q (w 0x24d0c4ff1529 0x183400046158c2a 0x630980008c1b 0x7ea05ac6250169) (w 0x1a3c1d741fb8caa 0x189634883ae8c27 0xeba32ac695075d 0x1a641d7468f8d2e))) (q (q (w 0xf8634d83e0875f 0xf82235c6af08d5 0x1afc31943e18dfa 0x2d635f80b48c67) (w 0x184a31dc6790c75 0x1bd436646138de6 0x183637a860c8cf3 0x18920fdc6f503f5)) (q (w 0x1b9432246258dea 0x19f6372867c8c8b 0x2340c6e50d01 0x1b5432a40018daa) (w 0x18e635c86388cab 0x1852348c6b90d69 0x1ae434746158d72 0x19b6337866c8d1f)))) (q (q (q (w 0x5231fc66f0c7d 0xcf400a43b7876e 0xce619c8014867b 0x52337c7a50029) (w 0xccc00a4695907a 0xcee19d80148667 0x5219fc33f0029 0xeec00a43b38766)) (q (w 0x1a5e3ed80148777 0x5234cc8270029 0x212400a469b9056 0x1ad642680148d5f) (w 0x5235cc8410029 0x203400a46bf905e 0x1b5641b80148d9b 0x52372c73b0029))) (q (q (w 0x1fd400a46f39066 0x1bf638c80148deb 0xef200ac75f0029 0x1ea41de40138026) (w 0x2600483bc8e33 0x1c62007c00f0779 0x6444ea43bd8f86 0x19be0c3866e8e33)) (q (w 0xcca34ac7c10d29 0x64c19f43338f4e 0x1a5e3cc8696867f 0x1a6a34cc7ad0d31) (w 0x1f3c357469b8f62 0x1ad63e986b48d5f 0x1afa35cc7c70d71 0x1e8436646bf8f6a)))))))) (q (q (q (q (q (q (q (w 0x1b563de86d48d9b 0x1bca372c7310dc9 0x1e7437a46f38f72 0x1bf638886fc8deb) (w 0xae200ac7550029 0x143452a4711927a 0x8e600582388e77 0x112c21883510679)) (q (w 0x4c37c475f888a 0x1e964518009001e 0x1c1c3d3c66b053d 0x16b412f83008f53) (w 0x14942e585c30afe 0x149c20d85748f83 0x126c252800e8f87 0x1fd611485c68fb7))) (q (q (w 0xa4a406c31311cd 0xad2413c1a304de 0xd8c3ff482b9282 0x14ec3ff482f8fee) (w 0x68414948339006 0xbac1788758906f 0x210655482b6907b 0x14e42e84849822a)) (q (w 0x24f62c084fb109b 0xe5a4eac02d051d 0x16a42f34a5587fa 0x2aee29c8566952b) (w 0x183a55ec1af03b9 0x6d42734abf81e6 0x37c34d4ac18a76 0x2b162c285c89587)))) (q (q (q (w 0x29aa563c58308c5 0x144c2b34ac984da 0x6240ee4acb8a22 0x10cc4cb4acd8316) (w 0x31a567c5ab095a 0x49c13784350216 0x1b3c29140c781be 0x3cc14f46cf8d1e)) (q (w 0x2b4632786ec81e7 0x171a569c23b1545 0x2340b24ad58b5a 0x6000862895af) (w 0x13a2314c0e90889 0x3ac19944e9836a 0xdbc1cf4ad981c6 0x2b76075844495b7))) (q (q (w 0x1ad256fc53b09c9 0x2b864558009001e 0x1b603d806d0159 0x28a546c0671519) (w 0x2afa571c08d00fa 0x3dc14f40fb81f6 0x246e088891a957f 0x1112572c8eb0ba5)) (q (w 0x44449c4ae78192 0x1b454686f89273 0xa5413582c680db 0xdc422f4a8d852e) (w 0x298e18e8a6295d3 0x2a52575c5ef12dd 0x9044c44aed8642 0x372577c18f0a2e))))) (q (q (q (q (w 0x15142be40018002 0x2bc603181de81bb 0x2bce14a85850b8d 0xe5257ac37109e5) (w 0x10b43144af780c6 0x2bee018833895f3 0xaea57ec3ff072d 0x10b44894aff839a)) (q (w 0x193c376859c9227 0x2c0e4d486ee9603 0x1122582c1d10575 0x2bea583c42d01d2) (w 0x104c0544afb831a 0x17bc4804b098126 0x2c36009833a9617 0x2c3e07482fd1519))) (q (q (w 0x2c462a481cd09e9 0x4c004800f0d7d 0x38c4a9487990f2 0x2c56475891c9627) (w 0xa7a58bc5ad0b91 0x10b45744b199196 0x2c6e29c85ce95d3 0x2c76078835f08c9)) (q (w 0x1e9258fc3710749 0x16b42e24b21908a 0x2c8e1a083928b8b 0xa7a592c00f15f5) (w 0xc8c5584b278616 0x2ca6335829c9563 0x1742595c7070ba1 0x4c5704b2d91d6)))) (q (q (q (w 0x17cc2cf4ae19156 0x212c25a877e965f 0x2cce2f68a949663 0xa3a59ac3e30851) (w 0xa4a59bc191031a 0xdf42314b398b0a 0x3a407580149677 0xdac1b98b0c967b)) (q (w 0x2cfe12d80a8961b 0x227c009800f0d71 0x2d0e58c86709683 0x23ca5a2c0e30675) (w 0x38c59e4b47885a 0x13cc12081d2967b 0x9c1ce4b4989ee 0x38c2234b4b874a))) (q (q (w 0x2d362ca8784888f 0x256a4eac9d50521 0x6d456086cb0cd6 0x2b06121855a8d97) (w 0xcf25a7ca9512de 0x1fc0a84b51886a 0x2d5629588e896a7 0x96c5abc0910151)) (q (w 0x299e18e8a6696b3 0x2d6e07489c50521 0xa525aec5f90b45 0xf9c2ae4b5f8b16) (w 0x2bf602f8afc96c3 0x2d8e07b8309053d 0x20925b2c31f0565 0x2d9e19b8335071a)))))) (q (q (q (q (q (w 0x2da605580210151 0x117a5b5c1bf0565 0x13bc27a4b6d8956 0x2dc62e68b6f89e6) (w 0xdfa5b9c3ed0701 0x117602783eb08ba 0x17745bac2d70b69 0x2dde08281ba8bbb)) (q (w 0x2a405580210115 0x2de620484ce8043 0x17ec2d14b7b894e 0x2dfe2fa85a296fb) (w 0x291a1c1c3eb0705 0x1b742b24a4786e2 0x1c1638285d49703 0x137a5c1c3631341))) (q (q (w 0x11453d4b858a3a 0x2e1e46388b894f7 0x17525c4c0470d2d 0xc3c2478b8b8a76) (w 0x1f7428187e4891f 0x2a0654084da971b 0x1f525c7c5310b91 0x6a426c4b918b26)) (q (w 0x14243f44b938a52 0x13cc0a784f4972b 0x14ec4d28704972f 0x134c26c47059172) (w 0x2e6e46384529733 0x28a5cec4d309ad 0x2a425cfc091046a 0x43c34b4a918486)))) (q (q (q (w 0x10b42314ba18212 0x2e961a7844a9747 0x2ab61358aad13b5 0x75a5d3ca3509cd) (w 0x134c5cb4ba9809a 0xd841ee83e09757 0x110a1eec8c70a7a 0xd3c22143e1885a)) (q (w 0x2ebe02f8b82975b 0x75a5d8c8c708a9 0x1a0c1ca4bb3846a 0x28d651a85d0976b) (w 0x2a3a32fc2f90cbd 0x4545d14bb781ca 0x5560aa81489773 0x11525ddc18b0539))) (q (q (w 0x134c2c64bbd81fe 0x2f06185884a977f 0x2f0e2fd8597108d 0x11825e2c5951051) (w 0x2f1e2388473017e 0x2f26221802f0889 0x4ac5e5c1750eb9 0x11c42398461022e)) (q (w 0x211a08bc739178e 0x16643f94bc78b2a 0x2f3e56c8444979b 0xa7c26585f51781) (w 0x1ab433581811062 0x3fc2388337177a 0x237c22c4bd1905a 0x122c30d48df892a))))) (q (q (q (q (w 0x2f4e2cb87f28c37 0x202c08b8bd10e71 0x2f4630d8990822f 0x2ef25eac5391755) (w 0x17ec2654bd7866e 0x2f6e3d386ac97b3 0x112a5eec24502c9 0x20a25efc0e706a2)) (q (w 0x164c3f94be18b22 0x2f842228ad917c7 0x17f446c4be588e6 0x16725f4c47517cf) (w 0x2092534cbbd14d2 0x16442848829175a 0x109c2664beb8b3a 0x210a5f7c5fd17db))) (q (q (w 0xa5208bc11717ca 0x164c3f98be58356 0x2fce1b684f297e3 0x26c0b24bf58aa2) (w 0x2fe60d1829697ef 0x4ca5fdc5450bc5 0x211a5fec2d105fa 0x21446e4bff8b1e)) (q (w 0x40c19b88de9803 0x300e581839291bf 0x152c602c4a50bd1 0x4c0048332980f) (w 0xe4a605c40f1813 0x303619a83370a1e 0x1d72607c2250359 0xcdc2744c11824e)))) (q (q (q (w 0x302e20d8c0a89d3 0x143c6068b030b39 0x13542244b0380c6 0x2fde2538bf6981b) (w 0xe8a609c4a90bd1 0x231c5de4c1586e2 0x30664168c178dce 0x306e05c80e70665)) (q (w 0xa4414a81a3058d 0x30c05c859b05fa 0x231c3738bea8187 0x13925f5c337177a) (w 0x258a60ec53b146a 0x30860d18c1f89a6 0x2ffc39c80c31795 0x3046608877e8187))) (q (q (w 0x1fca061c0c317c5 0x2fc62c98bf117fa 0xa4414a81a1058d 0xb641688be315b2) (w 0x166c08b81370266 0x30c19985911052 0x11142c58bf095b3 0x20a456c875d1836)) (q (w 0x2ffc06183330b22 0x60441840c3822e 0x4cc60d89f895b3 0x2f242c185c705a2) (w 0x1ce25f8c3330bf6 0x306e4188bfd8302 0x14bc2e44bf197e2 0x1d740bb87389847))))))) (q (q (q (q (q (q (w 0xbf40728be4984b 0x20a41998c25179a 0x45c061884317e2 0x129c1e5800897cb) (w 0xbf45e64c2589a2 0x309e1688133179b 0x2f5a612cc250995 0x4d2614c0ff17b6)) (q (w 0x172c2e385ad184a 0x20c461385fb1076 0x45c5f8882917ca 0x2f9619980c31086) (w 0x161460d85fb1265 0x3096015815097e3 0x1c6416c8bf10265 0x30c421811717ca))) (q (q (w 0x1c6620884ce85b3 0xfae23083eb08c5 0x2fc062883b0026 0x12dc2f34be59846) (w 0xc24425877f0bda 0x30425f8c3050616 0x309e0b88c1182f6 0x3042615c4a70e31)) (q (w 0x17b4418884b11be 0x4c5f885c70bf6 0x20ec5f2882d1846 0x2fc60ba873897cb) (w 0x1dfa608c4451051 0x2fc43ae812711be 0x14bc2e548df8616 0x20b4230849f0026)))) (q (q (q (w 0x31441d85fb11be 0x309c41848df817e 0x2f942d4884b11be 0x30445e68bca91bf) (w 0x237c39c80c50172 0x210c08b880b05b2 0x141c27442d98186 0x2f3629c84e491bf)) (q (w 0x167a5f2c83b1815 0xcdc60e4bf18bea 0x1b1c381891c9817 0x30762ff859e9823) (w 0x1742267c5ff099d 0x27bc5e24c278616 0x1dfc09383330356 0xcc4178816b0eba))) (q (q (w 0x46a199c30b0cee 0x1adc0b28497089a 0x1d740fd877f024e 0xbc417782e502d6) (w 0x20e43d183a90662 0x12fc16c8847075a 0x20b20fdc7391836 0x277c07f882506e2)) (q (w 0x19cc465864d0546 0x8fc11e81fb0ce2 0x14fc27a81af03a6 0x1c1c48e85d10a72) (w 0x9442698b490666 0x1fcc41a82c30fb2 0x169418585971816 0x306c39c8c1d107e))))) (q (q (q (q (w 0x30c42182d9108e 0x3fc22c41fb9016 0x5ac3bf84a3105a 0xcdc48e870112f2) (w 0x7ec177c48905cb 0x7ee40587391836 0xcca1d4cbd71059 0x944280883509a6)) (q (w 0x1c1c16187d90667 0x12242cb891d0fe6 0xc4c55f43ad8b4a 0xeb460e883e88b3) (w 0x125e5f284ce875b 0x20fa267c30b11a5 0xb0c24b87d90666 0x1ab42cb87f30b4a))) (q (q (w 0xdc41d44333875a 0x20d441284d31692 0x1f6441f85010a1a 0xccc1d682c3092e) (w 0x45c16c884703f6 0x210c4058c1b0e72 0x30c42185a50186 0x45e16c884717a6)) (q (w 0x306c08b8bf11095 0x1182061c0c31086 0x270208bc45f009e 0x2e2a0fdc335066e) (w 0x246c3bf42d98616 0x20fc0fd848f104a 0x26a42fd85f91062 0x7ee36387030d92)))) (q (q (q (w 0x1664199c8fd0fe5 0xeb621681168753 0x14ec28081fb09d9 0x17e42f6883f1096) (w 0x1f640da859f066e 0x7ee1d688290752 0x2f1a1d4c5011815 0x7ee1d6882903f6)) (q (w 0x24e460888df1049 0x1ce40b5877f1662 0x12242ca8829085a 0x125e2cb8332891f) (w 0x123e0fd848f0fb2 0xc2c276c5d709c9 0x17b441f884b0a76 0x1a41d146b78bf2))) (q (q (w 0x20944148373069e 0x20fc16284ff0b32 0x1fcc2cf85a50bf2 0x1e8e1858c0a8ebb) (w 0x17b43ae883f1096 0x1d76405859f0bf2 0xb0c41f85010fb1 0x20e62cf85a50bf2)) (q (w 0x20e42cf83370d6d 0x211c244880b0eba 0x30c40581fb091e 0x73c1f8855c83f7) (w 0x167a247c4f709e6 0x10cc00746b78bbe 0x24d4231846507ca 0x1d76022804d074a)))))) (q (q (q (q (q (w 0x12ea41cc11108cd 0x11c427c85df07e2 0x118c08b8111009a 0x24e62c3837d0b3e) (w 0x17d442582ef0e71 0x161c49c859f022e 0x119460e848e85df 0xdf427b804d1506)) (q (w 0x20a42fc8bc69273 0x118e231842d0b3e 0x136a4e0c52509b1 0x1adc2474a8386ba) (w 0x13cc026846308ca 0x20d41be82ef09ee 0x7ee061880b03f6 0x2f42177cbf11835))) (q (q (w 0x2d841d24463866e 0x28ec53d84f3039e 0x2ef235bc37509a6 0x18c55fc3931192) (w 0xb0c3ec87390a1a 0x20942d28335066e 0x20fc2cb87f30d6e 0x20c42fd85ff108e)) (q (w 0xbbc2cf884b08c6 0x7ec41680c31016 0x118e3358b2685df 0x212c41f84ff0f45) (w 0x13623d1c5f50bfe 0x12242634b31850e 0x2b042f34bc587ee 0x23f43ec4bc78bc6)))) (q (q (q (w 0x165c18587f30752 0x17fc4258847107e 0xea25e8c5f50bf6 0x2f442cf43a98616) (w 0xbbc41a880b1062 0x25de0da897697a3 0x212a605c1b50d55 0x26444bd85f3143a)) (q (w 0x304619b85f31096 0x211a16cc48b05b1 0xb6224bc5ed092e 0x125c425899112f6) (w 0xb6619b8c11107e 0x1b244d28bd70e71 0x304441f850109d2 0x2f442cf82d90fb2))) (q (q (w 0x7ec41682ef106a 0xd3c51941fb9016 0xbbe216891685b3 0x4ca24bc37908cd) (w 0xe9a274c5ad08ea 0x11cc222497b8816 0x2f5e373859c97a3 0x1ce45f48beb107d)) (q (w 0x171c168813308e6 0x30a439c4be989d2 0x2fa42f8884b0616 0x7ec42180c30016) (w 0x2fa65fe88311016 0x2f062f88bc11851 0xc2c3f9893b1095 0x1ce45e08c290b26))))) (q (q (q (q (w 0x202c0fd884317d2 0x4c25e0cbfd1062 0x3a5f4c4710946 0x11942e483790a5e) (w 0x4c4099811105a2 0x20ec0058be909d2 0x2c5f481168263 0x2f8a098c13108e6)) (q (w 0x1644414842d0c52 0x160c08b42d1905a 0x20b4168813089d3 0x210c5fe88311782) (w 0x210c5ff80c303f6 0x17f45ff40c383f6 0x3c5f2413189a2 0x14942e185ab03f7))) (q (q (w 0x103c2c788470bfa 0x4c641d81310836 0x3022168c4310889 0x14942e24bc1801e) (w 0x103c41d81fa8b8b 0x2f0641d8bc083f7 0x136a5f2c22b0a6d 0x3a45e54be989a6)) (q (w 0x1644414834f0896 0x129c2644beb8e72 0x2ffe24c894c97fb 0x11142168c190b39) (w 0x142419b85911052 0x20944058131107e 0x1ce2098c73917d6 0x4c45f080e91796)))) (q (q (q (w 0x126424f8bc08263 0x2f8618583309797 0x2fae24d85af08ed 0x2032098c13117c5) (w 0x170a406c10312c2 0xf241e584430b06 0x17d4172884a92c3 0x132439c848909a2)) (q (w 0xb9640581311086 0x210a5f1c0ff164d 0x15a2604c1310b3e 0x1dfa608c2550802) (w 0x126c24e884b101a 0x14da3bfc489066e 0x2f3c5e9480d8452 0x20a62ca8829085e))) (q (q (w 0xe3a5e7c433022d 0x2f3c4168bbd1192 0xcd419b80631052 0x1ce417283f71016) (w 0xe645a44829904a 0xea441a89870d6e 0x20fc2cf85f51096 0x202c41d88290842)) (q (w 0x76417281311086 0x13ec41a43a98b6e 0x1b040f088df035e 0xe4434686830ca6) (w 0x1c5c286825300c2 0xf9c1f1883f104a 0x2f040fd84090822 0x202c19a83370752))))))))) (q (q (q (q (q (q (q (q (w 0x20d21d4c2e507ee 0x78446f81af1476 0x1a3434186530d82 0x143412980610722) (w 0xf8c41f88250e2e 0x2f040fd84090822 0x7ee1fb8335066e 0xea42c0858708ed)) (q (w 0x202c17281fb0186 0x7ee2fd859e8187 0x4c442180c3108e 0x20b43bf8bc08187) (w 0x202c0618bcb07ca 0x2f0c19940c385ca 0x1f6409888431812 0x26a45b340c38186))) (q (q (w 0xcce27f84e50d92 0x30243d18b9d1069 0x10541e483cb104a 0x210c40582e50186) (w 0x9442b440c38262 0x30e0618ad88263 0xdc45a4875d09ed 0xcca1c8c4d305cb)) (q (w 0xcce41283370a76 0x2b21d4c0f1053d 0x24a235bc41f00fe 0xbf453c471785fa) (w 0x30c39c475d8b52 0x153e2a785768187 0xf823bfc38108bd 0x6bc0f047a3869e)))) (q (q (q (w 0x202e21984608fb3 0x135a414c58709ad 0x20b62c384db181e 0x15aa276c53b09d9) (w 0x133241dc5c90a3a 0x17f4494483f87ee 0x14942f785c29097 0x17c447448c98b52)) (q (w 0x24a60e382b691bf 0x132256cc2490661 0x231c4f84b678912 0xcde19b8ade93e3) (w 0xaea56fc2230359 0x68c4c74bc18642 0x2c0c39c4bc3857a 0x24009869a9607))) (q (q (w 0x2b22434c869001e 0x259c4e28ac98636 0x2f2e130825b0416 0x1194230837d16a1) (w 0x2f4e03f814896a3 0xa3a604c23b0ab9 0x15da607c1a304da 0x172c17b854904b2)) (q (w 0x306e01881ac9833 0x243a614c4d70442 0x10345534c2d89a6 0x25ae0c0896a954f) (w 0x2c5e10582f7162d 0x1b92617c5090b39 0x1d24004800f0026 0x2ffe2198bfe9863))))) (q (q (q (q (w 0xc5c4c48b8f0415 0xb540994b8f863a 0x292e2f88a4a85ab 0x10540074c338b06) (w 0xa342e44c358812 0x2252146c5870b06 0x27a261bc5030a12 0x3fc14f4c399282)) (q (w 0xb3c1054c3b9196 0x30f62e385c30452 0x2d0644f80091681 0x156a5b6c43316d9) (w 0x114a61fc24507e6 0x26942294c418916 0x310e47381030cd2 0xcc2622c5970f35))) (q (q (w 0x1c1c4694c478ce2 0x312e475868a9893 0x1eda626c2511599 0x62c5784c4f8302) (w 0x3ac41b4af18312 0x31462c787c8906f 0x1f22629c5910f5d 0x314a62ac9e10b22)) (q (w 0x315e4f087c901c6 0x19bc41b8c550f5d 0x9ac15b81c518ae 0x8c0f94c55857a) (w 0x2a843e840238342 0x7cc3ba819d1282 0x454021810f0f66 0x61c15880230cde)))) (q (q (q (w 0x2dc07882bd0f7e 0x19bc41b8c52830f 0x2dc0c382b3009a 0x27843e4826b18aa) (w 0x163c3e64187857a 0x19be07c8aa08563 0x114a0c3c1871785 0x7345294c558912)) (q (w 0x1a0634086d294a7 0xac2369cb0115e1 0x10942bc8af18a4a 0x93c29c87c50e1e) (w 0x2b34273824904a2 0x1bc437386530d82 0x1eba580c7c90316 0x163c2c887cd121a))) (q (q (w 0x1eac28287bb09a6 0x1e5c28587c50a1e 0x24364f087c9030e 0x1edc62bc48b0b9d) (w 0x1f4429c86e711d6 0x1c3c21285790a8a 0x6240c581df00ba 0x2b3412887c50492)) (q (w 0x2c043dd86f10ca6 0x1cbc36987ab0b3a 0x61c3cb87c9121a 0x17f41584b0193c2) (w 0x1f14212857f1602 0x1eac566824904a2 0x1cbc02e870f0da6 0x1674378865303be)))))) (q (q (q (q (q (w 0x1e5c48681890316 0xac64f087c9030e 0x2bc61288af10f89 0x1bc43298acd0562) (w 0x24344f087c90b3a 0x2b32158c1870f2e 0x1674378865315e2 0x1e5c48689e10f92)) (q (w 0x139c3dd4af1830e 0x10942bc8539163e 0x9240c582510f8a 0x2bc448681870f2e) (w 0x1eac38782b10f66 0x15439786d300ba 0x194c3608acd03be 0x62c2ce86f10dce))) (q (q (w 0x1e5c4f087c90312 0x256a0c3c90d030e 0x142c62642b18cc2 0x24362928b988da7) (w 0x140c3dd8acd8346 0xc142508a9495e3 0x62c4ad8bbb0fa2 0x1f4415886d29603)) (q (w 0x62c2fe85f10f8a 0x1b4e25484ca8563 0x2bc62848af10f89 0x62c4ad88cb17ad) (w 0x68c4b18c52963f 0x13f43d587bb09a6 0xac43cb8b1f0a12 0x17c43e487c50fa2)))) (q (q (q (w 0x61c3cf85fb0bfa 0xa8407f87b28563 0x131a580c18b1602 0x30843dd4b1f98aa) (w 0x1f1428584fd0f2e 0x1ecc07f8b1f0842 0x2c0433489a50f46 0x61c3cf872f0562)) (q (w 0x1e5a3d7c5910f5e 0x1ebc3d58af10a1e 0x2c0446586e70b3a 0x61c3cf872f0562) (w 0x1f24158859e8f5f 0x6a44ee42b18f5e 0x1edc0c0872e8f5f 0xb1a158c2b10f6f))) (q (q (w 0x161c4b14af183b2 0x2c7e2478b489603 0x2e9a5ddc4d315e9 0x62c5d3c8d30a76) (w 0x175e2eb84e697af 0x199c3d5864f13bd 0x1f44128895b0722 0x167c60e85f50f8a)) (q (w 0x61c3cf87bf0316 0x1efe39782c30f2e 0x1f14185850117ad 0x1e7c2fa85ff0fa2) (w 0x2f5e1618797030e 0x1efe3df87bb0b3e 0x3086185897f0ba1 0x61c3cf818b12b6))))) (q (q (q (q (w 0x1cbc3df8c4e989b 0xf3c1ae47bf8b4a 0x79c0488a8898a7 0x1eac028870f03a6) (w 0x13d4279805500ba 0x1dd429c81db13be 0x134c52c8c4d04a2 0x17fc3dd87d10f8a)) (q (w 0x1e5c0c48bd70bea 0x1c1c333864f0586 0x1cbc07f82a10cd6 0x1e7c2d287bf0f66) (w 0x1edc2cf818b030e 0x62656881de830f 0xac43e6818718a1 0x62e2188b12830f))) (q (q (w 0x13d4150c3ed06fd 0x1c3e0c38c448563 0x2dc23bac2b1121d 0x7ec3e647978a8a) (w 0x3102387cc4f0e1e 0x1e7e07f861b8c36 0x2892387c70f0e5d 0xf94268472f84ae)) (q (w 0x1eae1388a6a87cb 0x1e6c38785930f91 0x3c42294187830e 0x1e6e1a08b9c8e1f) (w 0x2f923d9c03106b9 0xafc55647b787a6 0x1d762f7875c8f77 0x1b3a11cc3b90471)))) (q (q (q (w 0x124c1ee46cf8a22 0x1dc001807887bb 0x99c0fe826880ef 0x99e2f6890080f3) (w 0xf72134c48b0e09 0x1a437c43dd87f2 0x4c59247bf8fd6 0x3a447289328f8b)) (q (w 0x1f365398b8c8f93 0x1f4652489850e79 0x2fb2480c5f112dd 0xb042d049858bee) (w 0x14b4130857e94b3 0x2a262d5893294e7 0x1342556c3cf0b95 0x3d422a4ad18846))) (q (q (w 0xd8c2724b1386c6 0x2e3607f8120964b 0x172a5ebc5a90b19 0x11525f2c52d05f6) (w 0x3ac5a24c4586c6 0x362626c445168b 0x3660c386090c4e 0x17aa627c5d90b19)) (q (w 0x12542294c518aa6 0x145c5204c598206 0xf942654a4189f6 0x316e20d84cc87cb) (w 0x2d0e1858b430661 0x3176021804708c9 0x291237dc6fb0ba9 0x12442e74a4586e2))))))) (q (q (q (q (q (q (w 0x1244249892a98bf 0x10440044c61830e 0x17c45764c63883a 0x319629885c295db) (w 0x1822633c5870891 0x61c3064609830e 0x185e0c386168c1b 0x1852307c1870c1d)) (q (w 0x61c32c4615830e 0x196e0c3865a8cb3 0x24aa32bc1870cad 0x61c000492b830e) (w 0x3ee0c380fa8003 0x6ea0c3c5f914b1 0x1aca0ddc6150c8e 0x71c27a46478caa))) (q (q (w 0xff437d4c6989a6 0x31b61fe856898d7 0x4c004800f0de5 0x185c1d74c6f910e) (w 0x31ce2528c3098e3 0x31d621a810d08c1 0x54263bc5850b85 0x26ea115c22b0452)) (q (w 0x11cc09949bb831e 0x1ac42404133818a 0xe0423244818c26 0xd84228461396a2) (w 0x18ae306862a8d63 0x31e60fe82050601 0x13da63dc2bd1371 0x17aa63ec1c906fa)))) (q (q (q (w 0xd0c6384c7f9282 0x20de15e88369903 0x17440ee864d0e01 0x320e29d8501036a) (w 0x13ca642c04706fd 0x145c643c4f500a2 0x293427d4c898a32 0x20e61be88389917)) (q (w 0x482646c1b50539 0x10b43bf4c8f8c6a 0x14844954c91875a 0x324e0da81e08a43) (w 0xad61598ba90569 0x13e25d4c3630719 0x3fc4c64c9586be 0xaec1af89e2931b))) (q (q (w 0x306c26b49e389f6 0x163c4534c1b89b2 0xbc05c833a992f 0x326e2c988009933) (w 0x221c64ec1810e91 0x2ca659486f0993f 0x256a650c42d1791 0x1bc4651c66b036a)) (q (w 0x329e0cc81e2994b 0x78a654c8eb11a5 0x32942ce4cab80c6 0xe7e1a7839e995b) (w 0x32be28c851509b1 0x322627a8c8903a5 0x311e4658251188d 0x146410385171911))))) (q (q (q (q (w 0x145e2cb8800840f 0x122c07f8a6d18ad 0x167c2fd8c9e8a33 0x29b63608b249003) (w 0x122c35384e31305 0x146607f830b0a32 0x1a9e2cf85f5193d 0xc2c44982511905)) (q (w 0xb0c40d82070fce 0x1a9c45585a5057e 0x327444385ff113e 0x145c65781950b3e) (w 0x9f2103c801114e 0x3fc4834517832a 0x2e1c36c46a7836a 0x20063d4891c8fcf))) (q (q (w 0x221e185881b81fe 0x224e1b1897d1461 0x227e469891f0661 0x6b207dc0fb0cad) (w 0x19fc1a348a7805a 0x4244ff467f8c2e 0x326a455c43104e6 0x145428d85c905fa)) (q (w 0x174228ac2071146 0x14543b5451b860e 0x114228ac74902ea 0x145464b43d787ae) (w 0x1012103c2071146 0x18c1cb451580ba 0x1dae21184c88e93 0x228e32b81b30c1d)))) (q (q (q (w 0xcc248fc2510ad5 0x3f430b497d84a2 0xd7c22849ff81ea 0x315e15e88bc970f) (w 0x17a2641c3c10ad5 0xc1c32c4c898c0e 0x39c4fc4c97861a 0x32764758a309937)) (q (w 0xf642b44c9f8dce 0x12a457643df87be 0x12c11f81d695db 0x32be5e0832102ca) (w 0x226a658c5fd1265 0x24ee3b488991276 0x1d6c3b98bc10ea5 0x27262fe89c89967))) (q (q (w 0x120a657c4a9195d 0x2612241c6550d66 0x1740f14cb58952 0xfe01f81de996f) (w 0x248238bc5fd0e2d 0x138c1514cb985fa 0x1ff457688089977 0x32f63f8877b100e)) (q (w 0x1d443958cb90e9d 0x217a65fc7350e86 0x3306407878315da 0x15fa661c4210739) (w 0x66c0ee4cc58a4a 0x33261288aca998f 0x78a665c1d109ed 0x24ca00dc0190036)))))) (q (q (q (q (q (w 0x16a440a875b0be2 0x65c173827c999b 0x83e10781e2999f 0x2aba668c08d00a5) (w 0xf1c2914cd38a8a 0x335629284de8a47 0x145a66bc04b03ad 0x16ac570451785be)) (q (w 0xee01d803e99b3 0x115401e803703bd 0xf1c64140378076 0xa456f403b8906) (w 0xf7c234803a807f 0x6440c782b28077 0x2b7e2a284f487bf 0x17f44014c8389a6))) (q (q (w 0x160426b4cdb8ffa 0x337e2a9890099bb 0x6b2670c101053d 0x23e45ce4ce38a62) (w 0x81c10548f98ffe 0x1c4610387108417 0xbda461c2071185 0x81c4e242f7840e)) (q (w 0x261e1038986938b 0x24da1f7c20707dd 0x81c4a04937840e 0x262610389889283) (w 0xca255bc207156d 0x81c54f4329840e 0x20ae103882a953f 0x3a004c2070011)))) (q (q (q (w 0x81c009400f840e 0x1f6e10387da8027 0x2c325adc20716b5 0x81c5c74b0d840e) (w 0x30f61038c3c971f 0x30e2172c20705c9 0x81c60c4c39840e 0xe4610383909833)) (q (w 0x30d25e5c2071795 0x81c58b4c35840e 0x318e1038c62962f 0x31fa3e2c2070f89) (w 0x81c4dd4c7f840e 0x1ce4058862a840f 0x26ee00486f48c57 0x772672c10f0571))) (q (q (w 0x4c3664ce78536 0x4c3574ce98012 0x102461a800919d7 0x10245704ced882a) (w 0x3c36a4cef882a 0x2a02678c0090026 0x3c4dd4a818346 0x63414949bb8026)) (q (w 0x4c34b4cf38322 0xf142b24cf58012 0x33de191820a878b 0x33aa67cc07b0065) (w 0x1962675c009001e 0x1d5a67dc2e105ce 0x35c3fe4cfd85e2 0xd9422a4cff8e86))))) (q (q (q (q (w 0x340e0e081f29a03 0x3142682c3230bd1 0x4146804c518646 0x2e065c086ec9a03) (w 0x2daa683c1a317d1 0x27144974b6b9282 0x82a497c31f1282 0x82a684c25904be)) (q (w 0x5440a5807d0252 0x2bb43bc4d0b85ee 0x31ea686c7ed0fae 0xc5c1054d0f8346) (w 0xbf45fc4d11863a 0x70404b805297f3 0x8ae11585c89a27 0x24009800f0029))) (q (q (w 0x88611085ca9a2b 0x1b9268bc9890b8d 0x346639580df01ca 0x33aa68dc3f7072d) (w 0x3c67a4d1d883a 0x33a60078ce899eb 0x82a494c26b1251 0x3392538c2f714e2)) (q (w 0xb741054ce5838a 0x2624688893e9a3f 0xd146404d2185f6 0x42408786f2868b) (w 0x33406a86169903 0x348e29f85d08c2f 0x349663d819d1a21 0x3492693c31d127d)))) (q (q (q (w 0x293c6344d259312 0x129c4dd4d29985a 0x17f436f4d2b893a 0x3444308820a9a5b) (w 0x34be29f85668c23 0xc7468882f70455 0x8ae2c085890576 0x13d4527831d17b9)) (q (w 0x29442284bdd921e 0x23642928cdc9a63 0x43c08486f899bb 0xac615884f69a67) (w 0x1d3269aca4f09e9 0x1d0a69bc76f01a2 0x2962068c76701a2 0xcf42c64d398bfe))) (q (q (w 0x30fe61f81629a77 0x1a2a69ec5fb0b8d 0x8c077498b9316 0x3be0df8bc3016e) (w 0x225c3c883631315 0xbf407789291a42 0x3be3e58d0f1312 0x8dc3df80b70571)) (q (w 0x76401181ef03e6 0x8e0df81a31786 0x216c0778b651169 0x343c4c481bf0046) (w 0x169413587cb1166 0x8e21d85910b2a 0x28c42e78bd50ffd 0x173e0cf89dc81df)))))))) (q (q (q (q (q (q (q (w 0xadc15c8d110b12 0x139c07c81af0ef6 0x30b43ff88330e6a 0x1144229835f01e2) (w 0x3bc38089790d8a 0x17b43fe88090916 0x61c4018a590bf6 0x8c402879d100e)) (q (w 0x2012011c5910b2a 0x164401182c1057a 0x3be2a484f48047 0x61e208841d0f49) (w 0x24a610589671591 0x2c8230ec61d1779 0x1e924c5c5ab094e 0x262c2654a31894e))) (q (q (w 0x262e17e8cb10bfa 0x1e92564c4a71a59 0x1945714b21895e 0xf741b08bb495c7) (w 0x3486298820a96cb 0x82a696c23702c9 0x14745624d3f93ba 0x29f469f4ac5851e)) (q (w 0x7dc11a8989181e 0x5d43b741f383e6 0x1d3469fc2fd03ef 0x17242978a829a83) (w 0x350453e828f0b0a 0x68c2ca88b30876 0x29f401784da9a87 0x16440d18d41052e)))) (q (q (q (w 0x16442ca88b31a86 0x82c3df8d029a83 0x2774137802f0672 0xa5c53e828f09b6) (w 0x68c3e581d9181e 0x16544598d411a7e 0x1d32147c5910e9a 0x314c26c4c0f8302)) (q (w 0x13d269fc4db1a07 0x7ca6a0c5d10a72 0xd720f9c1a3128e 0x14fc0dd4947933a) (w 0x1ab20ddc5d100b2 0x122c449453f991e 0x13640178c528d5b 0x16941474c5389b6))) (q (q (w 0xd9c0dc895c851f 0x9b40ce820a8373 0x22321b3c291052e 0xd430a4c8f8b2a) (w 0x9745714d438de6 0x147e28f852095c7 0xc9a290c595100d 0x20126a2c3f107e6)) (q (w 0xa3e14785910b4a 0x13ca6a3c79f0fe1 0x15941af88970a72 0xfdc1c68d49988a) (w 0x132434486dd134a 0x122433386690a3a 0x1624477829f0b92 0x248414a88b50b0a))))) (q (q (q (q (w 0x10f44e482fd115a 0x1d3407f80c91a6e 0xd7221ec1a30b22 0x107417e8c53184a) (w 0x13243b784d31a0e 0x17c0ba88970e4a 0x18cc4d28121188a 0x3fc244829f0cd2)) (q (w 0x222c45981a30e9a 0x1dba612c43b070a 0x22d40ba892105fa 0x3fc21e8c2511de) (w 0x164444588b30e9a 0xfdc6a48bbc887b 0x147426486dd134a 0x172424486670cd2))) (q (q (w 0x16142c488ef053e 0x22b44908295116a 0x32469b89c905fa 0x68c2c8874d01fe) (w 0x4841c38bbc9393 0x1a8431989a5087e 0x272414f86630cd2 0x22cc3a680ff087a)) (q (w 0x292a1c3c5911116 0x22d43c8843d8b52 0x2726182830b0612 0x164444588b3070e) (w 0x54412b8088870f 0x1be43df81c103e2 0x277426d820b06a6 0xa542c4826d04de)))) (q (q (q (w 0x7640648d3705fa 0x225a0e0c1a30f96 0x234c29c835f155e 0x26943838565177a) (w 0x199c334866b0dba 0x120c1e383c1053e 0x248445688b50926 0x3fc09b82fd1096)) (q (w 0x11a42c8888b1166 0x11a62c8874d03ee 0x120e07f8bdb08a5 0x234c1a08d07112d) (w 0x19ac3508707087e 0x22b445a829f0cc6 0x3fc17e884b1242 0x704241846903ee))) (q (q (w 0x216c44588b30e9a 0x222c4e48591070e 0x17aa0e0c5911166 0x1e9425b83878aae) (w 0x2774494858b1396 0xbf414a8589133a 0x16a43e580c91a6e 0x16540c081c088d3)) (q (w 0x30c161881f0e9a 0x7062c8828f0046 0xa3e680836514a1 0x185c1d78361157d) (w 0xd744c3428f851e 0x16540fd880686c3 0x16440e088050ffa 0x167c2f685208907)))))) (q (q (q (q (q (w 0x120c07f861b1012 0x201401187f10e6a 0x2ada011c5910382 0x154448041c19562) (w 0x1486136820a8907 0x3ba30bc4b71641 0x16042d6820b040e 0x27265ed8c448f7f)) (q (w 0x34ba011c5990045 0x2aec27a4a4b8496 0x2ac61a08b8494a3 0x1e92590c1270df1) (w 0x28d42734b85882a 0x28d6526833a89cf 0x2f6e084810f0d5d 0x1234621c3091885))) (q (q (w 0xd8c5d88bb4891b 0x34be3db8150976b 0x34a46a4c31d0575 0x106c2684d4b838e) (w 0x2c9629d8b249a9b 0x27a26a7c37f09f5 0x27026a8c5530646 0x2e2a6a9cbe70b02)) (q (w 0x14c448c4d55861e 0x9c4077820a9233 0x355e68882bb0b12 0x16ac207841b0f89) (w 0x2f9c6a987c119ba 0x356612a8b828f83 0x16a46adc2f70b8d 0x2c6c5cb4d5d8e62)))) (q (q (q (w 0x6cc1b286aa9abf 0x6bc1af86aa9ac3 0x3512355c4f509e6 0x12e451d4d458aaa) (w 0x9041218d63848a 0x18453f4d658aba 0x35966a28d6494ff 0x28ea150c2a11691)) (q (w 0x15741bf8d678482 0x35ae29f84529ad3 0xd1229fc53f1889 0x10341d04335866a) (w 0x262448c8ab6868b 0x82a1d0ca950646 0xfc4308491994d6 0x2ade0e68d6294d7))) (q (q (w 0x344455b8a6b0ab9 0x2ade04b820a94d7 0x136a25cc2450971 0x136a671c4d719c6) (w 0x13da6b1c3530356 0x64c4e04d6d809a 0x2acc3ee4d6f831a 0x35ce2a984f49ae3)) (q (w 0x35d6401850b0fa9 0x35de3f2850b1129 0x35e61a981a517d1 0x13da6bdc23b14a5) (w 0x2dc3884d359a6a 0x57424e88f49afb 0x73448c48f582ca 0x12e427b49198576))))) (q (q (q (q (w 0x9c415388d10416 0x306c2dd89190973 0x1034036491989a6 0x4ac093807f0f4a) (w 0x3312036c14b02a2 0x35bc3e34cc58842 0x1a626bfc50b1adf 0x36060098009001e)) (q (w 0x35ce10582071ae5 0x82a4ccc34b1331 0x1f2c2a48ad595aa 0x3616296820a9b07) (w 0x16042d68b110b96 0x96c5124d878b8e 0x355c087837e9b13 0xbdc0e68ac909f2))) (q (q (w 0x15b42a48b169aaf 0x36362cc88049b17 0x15da5f9c54717e5 0x1eac1054577846a) (w 0x15de12085768f57 0x6b26c7c1750ecd 0x86426c4d918006 0x16ac2e44d939836)) (q (w 0xc6e18d8cf69b2b 0x82a4bbc36312ed 0x33de2c085ad1622 0xbdc17f85491aad) (w 0x136455687b29aaf 0x17e453c858109ae 0x1c1c5c547b38a4a 0x344457f4aad9946)))) (q (q (q (w 0x328e2c08d5e95ff 0x286e2e5851d1435 0x1c426afc5531871 0x162425c4d979a22) (w 0x33ea25ccd971a22 0x34826ccc1b10c2a 0x34443d54d9b8b5a 0x170a3d5c5c90a62)) (q (w 0x2eac3a24d9d8a5e 0x306a6cfc5390a76 0x2e2a6d0c5c30b02 0x35945d54b8b92fe) (w 0x36961e186ce9b47 0x34aa6d3c35f1691 0x1ff252dc4cb14b6 0x1cd42fd8da98302))) (q (q (w 0xa826d5c5990b3e 0x354417b4dad8006 0xd744164daf8b8e 0x36c60c88007177e) (w 0xbdc2e38d9b0b95 0x35a402783ee9b37 0x35226d9c5551476 0x36cc5294db5839a)) (q (w 0x319417b8d11039a 0x31966ce85c71b62 0xaec2aa810f1ad1 0x35a60e6831d14a6) (w 0x1c0c6894719c5 0x36c61ae8ce2928f 0x13d427981d106fd 0x8844ee4db38aba))))))) (q (q (q (q (q (q (w 0x14f452b42218a62 0x28ea29ec3f907ba 0x4c41af83890fb2 0x194c4bc86dd08a2) (w 0x317c38387010e06 0x338a1c4c2510a1a 0x5ac3bd47038682 0x26be4d78a548fb3)) (q (w 0x35a200cc0190036 0x29566328d9b0b0a 0xf52632c55314a5 0x14bc1a5841900fe) (w 0x36e66d58d8c9b6f 0x185c6db81830e49 0x366c25c8afe8c2f 0x137225cc4d30442))) (q (q (w 0x21c111808306ba 0x11c62388134810f 0x31606284730871 0x11ce13889a305ba) (w 0x366c10585bb010d 0x21e26985851b6a 0x26c04b82451a9d 0x20de135883695ff)) (q (w 0x3312664c50b1991 0x1ce406c4cc58bfa 0x353e27e8a9881b3 0x23e2649c5051925) (w 0x271449448f98b6e 0x29fe2868a7e9253 0x230a1b3cb3706cd 0xaf449748c399e6)))) (q (q (q (w 0x35162a88d44925f 0x6e2288c5110a3d 0x8fc57f41b9820a 0xca667983288a3f) (w 0x2d924d6c5851359 0xf641eb4aff87f2 0xee565803a87af 0x14d21eccb3308d1)) (q (w 0x162c222446985fa 0x14d617e80e90522 0x8aa3d5c2f70f55 0x27846d5422b8326) (w 0x2a5466f8c3c9597 0x2cce0c08750952b 0x24140fd8b65911e 0x36ee0c0873299bf))) (q (q (w 0x223a6dec0631719 0x5d43b94dbf8302 0x370e0c088829b83 0xe826e2c1750ec1) (w 0x34444ed4dc78952 0xafc4d9865f1902 0x26ce3c48d8f0f72 0x29e26e4c1810e6d)) (q (w 0x205253cc5251662 0x1f12598cdc903f6 0x2e745cc85ab0696 0x2d742928a7917e6) (w 0x35923e2c4d30bf2 0x2a9c51d8b49009a 0x57a53cc4d306da 0xdd40468a3b009a))))) (q (q (q (q (w 0x16ac095812d0776 0x1ee46db8a7918de 0x12246c7812d83f6 0x1f140be88ef0e3e) (w 0x7ec3c484d31ac6 0x5ac18585cd089a 0x29e659880ff0c36 0x15fc2ba823b0415)) (q (w 0x109453982fd0b8a 0x1c7c3b385f90a4a 0x234c0be81751112 0x6d4151866b0e0e) (w 0x186c18588830f72 0x2cc453c81fb01fe 0xf2c2088d808aeb 0x23bc38d8489099a))) (q (q (w 0xbf454485cb02fa 0x214c2fd830b0ec2 0x15d40ba80ff0c36 0x1f146b245759662) (w 0x3c4081872d1756 0x11340fd87430c36 0x122c2eb471b8b9a 0x1d2c3a1853b0a02)) (q (w 0x167c2fd8745036a 0x2cc4185871b13a6 0x36ac66f8acb0aea 0x337c56585750e7a) (w 0x6043f145759b56 0x1c6e15f8b7d0baf 0x2f623abc1750ead 0x186c47787e30912)))) (q (q (q (w 0x1c6c3eb830b01fe 0x337c6d585750e66 0x1c6e0c088148aeb 0x5ac38d81811365) (w 0x1f142fd8a268f8b 0x13341f184f29367 0x14bc67484a70aaa 0xbf45448d9b0b96)) (q (w 0x1d6a539c4d30f42 0x17ec5398a7982ea 0xe4c536868294e7 0x124407a80fd066a) (w 0xd8c449853f0a76 0x143457f8a73102e 0x26cc40c877d103a 0x5ac03189d30f8a))) (q (q (w 0x3fc4668dbc81fb 0x169207ec0fd0616 0x3f413c853f92aa 0x9446cf86fa8f8b) (w 0x1d2c24583fd0a1a 0x31c2466c30b0e86 0x29ce1fd89b380b6 0x2a9e2458bd518d5)) (q (w 0x1c1c27a86531579 0xe240ca891d0a72 0x134c1a0833509b6 0x414128850d0a7a) (w 0xe2618588ef0202 0x1a84198813b087d 0x175438386ff0cee 0x11f423c89b28dff)))))) (q (q (q (q (q (w 0x13cc1af869f1a62 0x4041c486ff0a72 0x134c18588ef020a 0xe26128850d0a7a) (w 0x231c67080370669 0x1b8c36c866b0ca6 0x33846808334806f 0x78c32488cb118e)) (q (w 0x65401b891f0716 0xd0426b84db0a3a 0x15a201bc2510a1a 0x1a8c36e85671b4a) (w 0xcc4176813b087e 0xe2c59686708717 0xe2c01d843e8717 0x1b0419a86a10db2))) (q (q (w 0x13ac24881010d86 0x6e4382853b120e 0x233223cc1b506c6 0x11f63e280fd13a6) (w 0xa1c26c858111b1 0x10ec5ae85250f66 0x1a7e23e85fb070a 0x13d4279823d07dd)) (q (w 0x172c50d852f0a72 0x1cac07882fd1b36 0xc2c39c838911de 0x1d1c39884d30bf6) (w 0x23c439682510a1a 0x30c420887088713 0x133428e852f0e76 0x1a8e17e8a890b96)))) (q (q (q (w 0x194c0f080210fa1 0x29fc01087088d87 0xf8c04d86c30d1a 0xdfc0f381d30762) (w 0x13d427981af00a2 0x1a8c395838b0a72 0xe242448491006e 0x94429e88f10e5a)) (q (w 0x1ebc3a3874b0a1a 0x11342db84d30b42 0xa6407e8739070a 0x11f42fd87c50616) (w 0x14f423c41e78d3e 0x1d2c3a2850d04a2 0x79c18587390e8e 0x1f1423e84bf0d3e))) (q (q (w 0x225207ec0fd0b6e 0x1f5a0f3c50d0a0e 0x1f8a1c4c0fd13c2 0x11e607e838b9b76) (w 0x1334297841119e9 0x1d5c17e8a890b96 0x23bc0be84890e26 0x11e42fd830b01fe)) (q (w 0x3f439980fd0712 0x3f66d58cdf0aea 0xe260c085990ff9 0xe2423cc5990e69) (w 0xe245f889cc8713 0x172c2d68d848713 0x82a23ec2f70b8e 0x2ae43f845758b9e))))) (q (q (q (q (w 0x1a8e07e869f8b32 0x1fdc3bd85fb14b5 0x186c0b585990ffa 0xe24351847901fe) (w 0x1d62351c0fd11fa 0x3fc4e446c382ea 0x19ac29c8b2a8dc7 0x1ffc269829f0d56)) (q (w 0x3fc2cc830b0dc6 0x16643ff469f8d3e 0xe2434f84788dc7 0x3f447e80fd0d46) (w 0x25fc24a8d5481fb 0x1e921c4c30b11ce 0x71c5ee469f8aae 0x1bfe2c282ba8d47))) (q (q (w 0x3632382c49d1461 0xfa42ae47c581fa 0x14c68983a509f2 0x222a466c3750392) (w 0x3f460748e7981e 0x25fe07e888b120f 0x5d43c8898b0edd 0x262e3e2874d02d6)) (q (w 0x18424d9c0fd12fe 0x13224e6cd111516 0x1c942118db70e0a 0x1e440ba817d0ede) (w 0x3f43a6897f02d6 0xaec0ad84c89437 0x1be41ae81d10792 0x5340d480e509ba)))) (q (q (q (w 0x21c10588ed02a2 0x1eac6cd85ad0b76 0x225c07884d31b6a 0x9ac3e588931ad6) (w 0x10ec45a89b3115a 0x18c4bf816b0f22 0x1dbc17e8d0f0fd6 0x216c3e2881f02ea)) (q (w 0x21e07e874d1436 0x2e3c3d5809102c5 0x10743d285ab0256 0x21c24484c90822) (w 0x5f43c8876f0e4a 0x1f2c3a6816b02ea 0x25fc07e881f0f8a 0x23b60b48790810f))) (q (q (w 0x21c3a688871169 0x262c445497f81fa 0x1d3445a80ff0c36 0x1c924c5c0fd010e) (w 0x25fc244817d0ed6 0x1d3407f861b1116 0x26ce07e88b5010e 0x360a2a0c6810a81)) (q (w 0xbf427c87af1b16 0xd7c44b876f09a6 0x25e422888b902f6 0x24744c18701035e) (w 0x21c18587c50f96 0x222c24589b310b6 0x1142340c0fd116a 0x1c04269897914ca)))))))))) (q (q (q (q (q (w 0x122c4c1891d035e 0x1a044568269112e 0x216c043830b1116 0x9a607e88b51366) (w 0x114607e898b1159 0x10fc198813b0075 0x1a8436e86710077 0x10fe33186671196)) (q (w 0x14341c68a730725 0x1a84370803a8cc7 0x1a3434289a90cee 0x41422783350cc6) (w 0xee128850d0202 0x18dc09c82cd0249 0xcd41988655016a 0x232c21f86710686))) (q (q (w 0xec14f8d610cd2 0x94429e897f0922 0x210c45085b70a1a 0x23c413484bf0616) (w 0x26cc42d808708a2 0x25fa01dc0fd116a 0x16dc01d87eb184a 0x22d4043830b0f8a)) (q (w 0x12fc07e89b310b6 0x357c4c4403b84d2 0x1d32043c9211206 0x1f2c6e340b582ea) (w 0x24cc3b788ed0be2 0x3f4483888b0be2 0xee01d85a90f8a 0x58207ec26d1ae5)))) (q (q (q (w 0x60439541258256 0x2494068826982f6 0xec166c0c9057e 0x73c51d43359b56) (w 0x140400d434386ea 0x368c06c86530e8a 0x367c2ea817b0e0e 0x1d2c1288279089a)) (q (w 0x2c4078830b0916 0x23c4396861b020a 0x66a06cc7370ea2 0x19c40ee83310422) (w 0x199c46586410c9e 0x14040dc82a30c2a 0x3620cdc883036a 0x3660c0873313a6))) (q (q (w 0x66c2698d630259 0x1e24244817d0e3e 0x222447888ef04a2 0x33418580ff13a6) (w 0x1f8c447881501aa 0x30c06c874301a2 0x11346d5833504f2 0x10ec3d940cd8076)) (q (w 0x9442868aa681ab 0xc2c3a289d30e96 0x1ccc3a8873712ee 0x36616681810e7a) (w 0xfec3a487a70d19 0x220c2698037051e 0x14343538aff0922 0x3fc06a888911de))))) (q (q (q (q (w 0x205403182fd0616 0x221406887e3111e 0x30c06c874310a6 0xec0668dab059a) (w 0x12dc1d0403791ce 0x1cc461881710e5a 0x16a45448d9d0302 0xdc6dc82690bda)) (q (w 0x3464d781e2819b 0xe1a066c0cd181d 0x2dc206ac4b70646 0x222a06cc4d30aa2) (w 0xde01b80cd120a 0x3360da83630c39 0x2ab2096c1fb006d 0x34b4193419b8616))) (q (q (w 0xa3e38284cc8373 0x1c1404d8d3302c9 0xb1c33787911a22 0x6ac29782910f4a) (w 0x2bcc2e58585116a 0xbf44998a891242 0x35c6cd880503fa 0xec064874d1a6e)) (q (w 0xb3609687cb006e 0x224a19ac4110f49 0x8e43d243878912 0x5f43928db700da) (w 0x4a437c820b186a 0x1f2c0a5812b024e 0xe1c44b406d85fa 0x34cc6888db502ca)))) (q (q (w 0x207a11cc7cb04d6 0x1924465823917c6 0x1be410581e3012e 0x49c09480630a1a) (w 0x1e44036814b10b6 0x6540d481ab02d6 0x1d3469b82fd151a 0x22d43e5803b0192)) (w 0x22b43f582510be2 0x4b401b82cd0bfa 0x379b72 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2292169806059954773563903186214917),(13,10920940892388331790341),(16,62871669684270893469147278),(17,761166618121920597),(27,1139503072755245141),(29,1139476682261569556),(31,98967322140813),(59,109962438246537),(60,131953274978448),(67,633902378470208089876535353506),(68,108313439240333),(90,16643981341),(97,1491011),(98,117661972979867),(99,968373436358566035),(102,31435871731112846156963865),(104,2292169806059954773563903186337800),(106,1148555357825917087),(108,140204444541135),(110,9445881516150924902576),(119,1085494518957334694),(121,1396149973036507155),(125,2150098843603716468584700197396484),(126,631419243840370256300498821282),(139,122060220809351),(146,8191340761509711290518),(152,13577312605488242360361),(153,116010960257179),(167,1121523314164293729),(170,8227964015537009361036),(195,9150598490336890331256),(196,13909313428480787251208),(197,117111478722707),(205,4685981958111276490793),(214,810742502202318980),(220,76774980719650129266786446),(221,34894767842419992852672233953620146715634396372998),(222,10847144912193109417990),(224,77380661380303426583543967),(233,819750800968704134),(234,1035927981531660455),(235,1035923583082487942),(243,1080990361453142057),(249,1139511872942579848),(251,136349911810073),(253,16980582625),(259,1040433780048076967),(261,102266259734690),(263,89464532510089730620424200),(272,140754468749485),(277,626466273170921565242172555412),(307,140204713124028),(308,1278049),(315,837769598330101906),(326,9335115466820724105365),(327,77380403053821106177958008),(336,591805162583386717836973244550),(344,8523413693230765883526),(346,69520245219352135872135336),(360,14295400595),(362,981889732597473426),(364,118211795820692),(370,8523413693780588937384),(375,118211795853513),(379,1139514621251829917),(397,1148522919883980959),(403,76774980719648479999344782),(404,9371774752393350267028),(409,7379269648765816537155),(410,74961702832839809553277048),(411,13208440776058102145091),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(417,127007083323527),(418,7637857378905661513864),(419,1459212463857246212),(430,954875284611965060),(432,76171182090807096301387908),(435,6936804533563708219540),(436,12027736546106405347334),(447,963883583378350214),(448,1035941177416278150),(449,1035950524204638342),(452,4685981958110806728735),(453,15033761832),(456,1040449724912943272),(463,959381083329708168),(468,170434436251703),(470,122060220833927),(471,15053020595190753755202),(473,923326993851793540),(475,932334193106534532),(477,986377388634980484),(478,119860593524899),(482,111225344864159681416372293),(491,188022327484495),(492,42374274364976725419026678082995658773),(494,15237582624165011775561),(495,104465954168995),(496,14430150852),(498,17181712591),(501,118211594543254),(503,68009604521225754697244822),(513,9187334315103553486872),(540,981902380739747986),(542,1148557008301441183),(547,959382182505652371),(556,1396185707164459033),(558,122608969900183),(561,238052790689814),(564,1139511872942481555),(565,1891563526716874778),(568,1004404982089474194),(569,619038331847659695132846284983),(572,12080291864),(573,1139534965237235890),(574,9445872508947844579485),(576,2150173130585465956269840052797468),(577,9408979015306290381007),(582,53332152868895),(583,76775645023140106882039943),(587,8191322758109539254407),(604,348491351847928783395224685960536914108566),(615,1720444884228038711),(627,4685968447862754230310),(628,138003609215111),(630,38387564205356127059755070),(631,1121523314164293758),(648,309519165997544756919495245870),(650,6815127335798129937043953392230409),(651,1387212600152334356),(652,4685936918815998140441),(653,210015244632123),(655,69823804974946434722029711),(656,815249950523097250),(657,1639378441399410732),(666,1139527816062607517),(667,1135039063399170220),(670,38387564205347329960124464),(671,136892821962776),(672,12064675088394053337134),(673,13503584176538181550126),(679,9445818463005751771311),(684,1144046262788341966),(685,1080995317645164718),(686,1144046262788145326),(698,9335070417079078559906),(699,1153054011597119655),(730,1144052860663316666),(738,1153060609002537147),(743,139103388934313),(747,123156576927769),(749,1157563659545469103),(750,1157563659545428159),(772,1751936540138848260),(773,138550545711189),(774,1769950938648330244),(775,1787965337157812228),(776,549700692219197857197899096214),(777,549710364806472495737670254724),(778,1823994134176776196),(779,5172640921552683329800478139547745),(780,7748447747163028619411),(781,572010484828921878),(783,34155733401264832295256072),(784,3547445),(785,227057674412070),(786,14499618272979467206722),(788,117112082702493),(789,16321605477540953281576964),(790,3350807),(793,3514649),(794,3547417),(796,3318043),(797,3547421),(799,3350817),(802,3252519),(803,12876304794493026664514),(806,3449129),(807,3481897),(809,3547433),(810,14794766178158820032578),(811,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(814,3416373),(815,828762948898234525),(816,2548009),(818,3449143),(821,3547447),(822,3350847),(823,69824827088921),(827,3547457),(828,3219821),(830,3252549),(831,25390246427791075900964868),(835,3023177),(836,3481929),(837,210015244443679),(839,14942340130748496445506),(840,3318109),(841,14610298737421724516418),(842,80273342496875),(843,756685010740740136),(844,900800198816596040),(845,954843394345042004),(847,77078171661973341225738360),(849,5152326320370186281180438895779990),(850,14227513368),(853,8781690634850322014230),(854,4685981958111478079561),(855,1134987379439861884),(856,1540282755446333513),(858,1143994578694602878),(859,8892253978219175354504),(860,1080944183911415920),(861,14228103192),(862,3514721),(863,963850593599782998),(864,3383655),(865,98966515908633),(866,3449191),(867,3481959),(869,4685981958661636284457),(870,819735405523927094),(871,37480722203628425615786028),(873,140754602959007),(874,1035908187637710950),(878,3481969),(879,1153054010859307215),(881,126455917625429),(882,80273342496792),(884,3449209),(885,132506319429833),(889,1008886589873487968),(890,810728206269186100),(892,1116972980930379896),(893,314470926191642825358326612016),(894,657604719426961424),(895,1130507972356915350),(897,9335070413780140720197),(898,9150598493085333971064),(903,188026622558295),(904,8523251547150365327510),(907,1139543211976859805),(908,1153045214564835473),(909,123157516566553),(919,7674633757517367353480),(925,4169450589554852831249),(932,99135754491495030840434713),(939,92369446043673),(942,1148557009375109277),(943,959377232421355654),(949,123709957939345),(954,571996610354761197641585180806),(959,69521425950599287018160262),(960,711649014467035166),(971,1148554810352263394),(973,15839584325),(975,572010484828921881),(977,14430150857),(978,1117012568181407864),(980,210560637919254),(981,76473782286916550269329565),(983,139103388999853),(985,9335174030109628235964),(987,138554573168781),(989,1121500773102297223),(991,76473819441644812828483746),(992,77380587593328781549707420),(993,1153054011731747021),(996,1153060607123431581),(998,1035937876733272169),(1000,109960826789897),(1004,98966650126361),(1005,1148541615004549255),(1011,1661884893657489481),(1018,1153060609606918317),(1024,572008833883758614),(1029,122060489285782),(1030,1135039063399170237),(1037,4685896380920115945497),(1043,828761848581095571),(1044,15839420612),(1045,77075810226508334890238102),(1046,950367285595668612),(1047,8486403092793753395252),(1049,8855473082259450224692),(1051,959367338091946117),(1052,8523395679382683246727),(1053,911200342696349283335164002352),(1054,98966516506685),(1055,140752589668433),(1056,455617249381100916695742120071),(1058,1153060609002676412),(1060,532369834232725859626782916743),(1061,139104395993276),(1062,210022760964158),(1076,981901280825409620),(1084,981902380337037398),(1091,572008835561480217),(1097,4685981958111276752969),(1103,4685981958109129048112),(1105,17613609726801645310645872814238875652),(1107,810742502202318997),(1109,959367336615452819),(1116,1540287703718486089),(1117,828761848849604741),(1118,855785096552554646),(1119,6936804533563372576901),(1120,1720444882952577055),(1121,6789226077373397647508),(1122,1148536116574019782),(1123,3383639),(1124,17114833137),(1125,3383607),(1126,5152326320369263705272777752772743),(1127,1720444883153903647),(1128,130857387319462),(1129,1720444884228038718),(1130,7859263343236157448361),(1131,1153061708313116883),(1132,140754468946161),(1133,140754468872411),(1134,8043492071200085131404),(1135,140204713017569),(1136,8302039248048467902494),(1137,89464347903039054343880729),(1138,16846069908),(1139,16644833400),(1140,140754603188460),(1141,3383679),(1143,572008835561537558),(1144,69824827285535),(1145,959382182841196677),(1146,557130448407167381323044274318),(1147,140204713124076),(1148,9334935305787561263156),(1149,1067469668241768532),(1150,16711590057),(1151,3137913),(1152,1148557009174143198),(1153,1148557008301367469),(1154,17114833145),(1156,9408668240540568117398),(1157,139104396001476),(1158,139104396042404),(1159,1040455772025577641),(1160,1040455773166575782),(1161,1040449725718405270),(1162,1013428127752511638),(1163,117112082899145),(1164,105736424429672156485108170526729807652773086407559083498457505942),(1165,999917328266420359),(1167,13577312604388730732585),(1168,140204712927420),(1169,140753663434953),(1170,9334881264245931221140),(1171,34156213174255431560249392),(1172,77075699505508196780597405),(1173,262470492037476332793191841836),(1174,1153054011731607725),(1175,631407152995754114171500994708),(1176,14430150804),(1177,1153060609606459549),(1178,112713432350856),(1179,105015844151461),(1180,9187519004481194483847),(1181,77379738772830983683883036),(1182,115461677079162465094197310),(1183,7010591510958125162646),(1184,1148522920622260386),(1185,140204713124024),(1186,140754199945385),(1187,76472896973819696263790755),(1188,1153060609002946768),(1189,950360688727212182),(1190,1139532766213980314),(1191,1153061707440586911),(1192,8892267487367984693388),(1193,117112082866324),(1194,1121498015665127448),(1195,16911867928),(1196,14295908557),(1197,170432825581606),(1198,3210048754887929675798),(1199,10469777432),(1200,1153060607123661005),(1201,124259109773476),(1202,1017933926403367090),(1203,1148555905367113890),(1204,124258841370820),(1205,1294433),(1206,3449161),(1207,1153061709319880926),(1208,10921215642752396894246),(1209,136901412946088),(1210,136901412945961),(1211,38387195238940657974698025),(1212,3449175),(1213,1085481323140251784),(1214,1441214007326769193),(1216,210560637919270),(1218,1148550411231936657),(1219,1135039062660972740),(1220,1139514621721690274),(1222,1860034478551121945),(1223,828762948898160788),(1224,1540300898059345990),(1225,16912130072),(1226,16913170456),(1227,9224371956382669463709),(1228,139103389196489),(1229,8855455092055700259016),(1230,139103389196452),(1231,7674768858908179153032),(1232,314470925933248783541657018376),(1233,1126024165750956215),(1234,3514711),(1235,2810167),(1236,3514697),(1237,210019539738718),(1238,115461676867485035196833886),(1240,1121498017745518616),(1242,257515709381291302889053274120),(1243,1017933926738911410),(1244,846777897297813668),(1245,981897982156111924),(1246,99136086609449551411879944),(1247,1121496924677243028),(1248,139104396001444),(1249,99135754459968184181399577),(1250,851279847053607069),(1251,1157562001888608368),(1252,3800421132488084480022),(1253,1148538315596882077),(1254,549700692145365843257385468049),(1255,900812295524917382),(1256,828761849185280148),(1257,16980582641),(1258,846777897163571333),(1259,1121499673590669476),(1260,756683907134595081),(1261,1121500773102297238),(1262,139103388934308),(1263,89464679944432381115809817),(1264,16711606453),(1265,56829324605287432133439569433671221335),(1266,123709488234655),(1267,1396163716931960863),(1268,1153061709319880894),(1269,1540340482491293783),(1270,122060220833942),(1271,124259109470341),(1272,227059285286982),(1273,138550679355445),(1274,846764151657365651),(1275,7674638263315883761806),(1276,14295400581),(1277,1126024165952250003),(1278,63475173286816934754680979),(1279,15089828501747556081668),(1280,7859137221553789517971),(1281,1148548761762881695),(1282,810733701343641625),(1283,1080949675764555804),(1284,138552693194805),(1285,116560446799925),(1286,117661971955765),(1287,986391683158745236),(1288,9445872477612233072813),(1289,124258908332187),(1290,116560447381558),(1291,116560313163828),(1292,76169374120719644240347284),(1294,1720444883154165815),(1295,99136086640974748803276808),(1296,123159530176565),(1297,1157565308677652533),(1298,7674638264415529607304),(1299,140754199961781),(1300,15168282788),(1301,9482770505096359821365),(1302,139654889193557),(1303,123159530414176),(1305,118211795779732),(1306,60150848751903525773131908),(1307,136905372737720),(1308,9372026958370261237918),(1309,15503769766),(1310,117658348609669),(1311,846771848238760081),(1312,631419243840446821342454792354),(1313,1013428127752904902),(1314,1040455223679312073),(1315,1040449724912951443),(1316,900799093062967305),(1317,13577375657532561621039),(1318,896317493198864519),(1319,1144046262788087982),(1320,911193692718798608145111121968),(1321,130857387352239),(1322,1569465522324272844398675890768985604960000732053932073117),(1323,15200626083974682902576),(1324,140754199961769),(1326,1153054010859249871),(1327,140752589643991),(1328,9372081014208897974367),(1329,71937838568131166416920721),(1330,127008760971335),(1331,8523224525002509770911),(1332,4464580488032411901977),(1333,2832521351001005405254588182601429150036369558),(1334,15237506058024617959497),(1335,846777897163235461),(1336,76470978332271153245298836),(1338,138552693194873),(1339,16913170553),(1340,100066027552793),(1341,127008760733831),(1342,1022420481855627428),(1344,882806694182461588),(1345,8338883196601329025156),(1346,99135754491495030840434705),(1347,8523224525002509566087),(1350,9150431836806961201300),(1351,828761849185075333),(1352,1076461478293684399),(1353,828762948898250902),(1354,633902378470293661570809184418),(1355,1040445876621869191),(1356,111225861386506744800010288),(1357,1017928977191755954),(1358,8191183131675536384150),(1359,77075810226509984157679766),(1360,69824827088918),(1361,1080961229026295973),(1362,1080943078694789144),(1364,792725353370058887),(1365,116558702747783),(1367,15973802182),(1368,11006746693),(1369,1080973869852729385),(1370,1153060608667058340),(1371,6862963503626974257287),(1372,16711606441),(1373,13577880060690827116592),(1375,257517825001475639486164705288),(1376,1080995317645164735),(1377,64079746868077093224218708),(1378,9334899279194196574317),(1379,138003139313814),(1380,1139543211977072799),(1382,1139543212379513001),(1383,1139531116677685405),(1384,140752589496465),(1385,1080995314088083621),(1386,9445872479810786525346),(1387,8191210140077483237511),(1388,175933739221052),(1389,7674777890300112208007),(1390,117112082702469),(1391,1148550411634622630),(1392,1144034165945630846),(1393,6383334645262242160775),(1394,227057674731582),(1395,14295908373),(1396,1040453574143418569),(1397,1148557009375576286),(1398,1148557008301383839),(1399,1139542110049312935),(1400,136351858475049),(1402,1071983720075550921),(1403,99135754491495030974652441),(1404,118211795656861),(1405,108312969494662),(1406,99135754568056224505602065),(1408,117112149975204),(1409,66525352976425),(1410,8523251546600273789063),(1411,968391031027835037),(1412,8892262985418564313228),(1413,140204713058492),(1414,65894390187793823386845316),(1415,76473708635052092945629341),(1416,1085494518957400239),(1417,12618036865012607426579),(1418,227057674731575),(1419,9335115446478148223133),(1420,227053312335894),(1421,210022760964190),(1422,122060219670551),(1423,628946084029563755577671598248),(1424,74959267587872811111186552),(1425,12101951378659562012680),(1426,108203546837467972772749385),(1427,170432825581590),(1428,207262103035942),(1431,17114800369),(1433,17046683745),(1434,8855446076609772716231),(1435,103366442524835),(1436,1130504673687797908),(1437,1040449725516660871),(1438,959366236432547868),(1439,8892267488467496321164),(1440,1080983771162443888),(1441,571990141716267030),(1442,7859209291242790887558),(1443,968391031363379333),(1444,8523413684433464918150),(1445,114362699792517),(1446,116558836768798),(1447,77380661434356521609445582),(1448,8523395679379461947524),(1449,923341288241266833),(1450,1153061709319905485),(1451,7674638264415529607308),(1452,8892267488468435869836),(1453,64382089111547529435299997),(1455,950362887616233620),(1456,1144046262788169902),(1457,170427993546777),(1458,17047486590),(1459,15101198431),(1460,936845489248256133),(1461,631405037375556281070769217698),(1462,140202431144134),(1463,1121527164602957950),(1464,1148554810150936802),(1465,1076486768202145926),(1466,1144052860663316671),(1467,727939573918184966781059522583),(1468,1153045214564835529),(1469,1153045213558153375),(1470,139104932864184),(1471,140204444491960),(1472,13909353998815282921552),(1473,314470925933311835585707646984),(1474,74961702832839809687953528),(1475,188029843783767),(1476,7342560826347343609896),(1477,11474446833129337110590),(1478,10330568524683177787400),(1479,76473782322950296365711519),(1480,98967321780264),(1481,132506319233197),(1482,8855193826645483528232),(1483,1121527164602957921),(1484,15839584420),(1485,227055460081686),(1486,15839584452),(1487,6457112614357020278920),(1488,6752265023136403062824),(1489,118211795796118),(1490,14295834772),(1491,4685981958661636341798),(1492,99135754595085519656919108),(1493,136905171460193),(1494,14295908553),(1495,314470925933311835585707712529),(1496,227054990180374),(1497,1035925232349929606),(1498,31435871731116695655464968),(1499,828761849185149061),(1500,968391031162069127),(1501,130857387614409),(1502,1540278906014588953),(1503,137454457340082),(1504,9408663734191356371094),(1505,100617462030484),(1506,140752588628049),(1507,77380661420845722727334094),(1508,14295908485),(1509,631422264494694302494345109649),(1510,1612420065218322502),(1511,122060489285767),(1512,120410818699412),(1513,923324245609709713),(1515,1148557008368713906),(1516,139104932864222),(1517,9297983259302731743356),(1519,117111478526085),(1520,1441221703773904944),(1521,1396185709312139289),(1522,1153060609002479789),(1523,139105000104161),(1524,15503753380),(1525,1148541614736162970),(1526,1153054010859307153),(1527,1139543211977195665),(1528,17114800353),(1529,1085494518957596873),(1530,1148544913740783817),(1531,8301967182757513912470),(1532,9334881263145614286996),(1533,9445881521099398504670),(1534,123709018464415),(1535,1139534415481462938),(1536,65894021045722573658275973),(1537,13909313446075121041416),(1538,9445881514501254799550),(1539,9445881516150522241214),(1540,1144046262788145329),(1541,3800421130838347161622),(1542,1067470223769378964),(1543,16643981409),(1544,13577312605488242302993),(1545,9445881514501254660255),(1546,1040449724913057928),(1547,1697904892972556313),(1548,633901773564598946088650817693),(1549,1062973768954380456),(1550,16712081633),(1551,127007888842916),(1552,170982581846071),(1553,139104999809212),(1555,210015244632119),(1556,8707881120222623891621),(1557,1153045213557809297),(1558,127006882062505),(1559,206716307120201),(1560,119860593524760),(1561,9408979012006815711391),(1562,1013429776953188487),(1563,1080990362527146057),(1564,77380661434355418943291554),(1565,1860034479021023257),(1566,9445872513896787853474),(1567,72544367756494956485927066),(1568,1540300898059345942),(1569,51682885427231),(1570,1540287703248609302),(1571,1400681610680434729),(1572,1945624865596563518),(1573,227057674674207),(1574,7859258840735571787910),(1575,9482775003198496850098),(1576,9408965504507206557855),(1577,1017930077441392789),(1578,188031454339094),(1579,855784546662424726),(1580,1540300897387995167),(1581,1153054010859307213),(1582,122060220211335),(1583,1720444884026613847),(1584,2576128491667288936085707345477676),(1585,1013429776952729733),(1586,140203236188335),(1587,124808865546388),(1588,130857387352233),(1590,111225344864159682557190192),(1591,1008926177124515936),(1593,9408852910118207586328),(1594,122060220588179),(1595,140754468831411),(1596,103915929854108),(1597,846777347407683748),(1598,1040455773166313607),(1599,77078245444448234050519202),(1600,8264965591174996852832),(1601,140203907670182),(1602,963883583378350217),(1603,130857387704455),(1604,631425591512845717163984273598),(1605,589329282504680839952236593287),(1606,1396172513494884393),(1607,138553498271829),(1608,8486502191235465855176),(1609,89464975227449398050234376),(1610,130857387212871),(1611,1819524075560099884),(1612,7342691439533838475398),(1613,14295474309),(1614,1860056472676524126),(1615,1697926886091186270),(1616,14430150789),(1617,115461677160245397711233118),(1618,1697926885419704361),(1619,89464347812967061796225029),(1620,1860056472676524094),(1621,89464347903039054343864345),(1622,4686017987458655248425),(1623,631418941572030871145016451222),(1624,9335178533710127866013),(1625,440756830163169145189180882972),(1626,1148550411231420561),(1627,89464347790445215033270289),(1628,1148557008301367453),(1629,93695846661227923003334678),(1630,54406311020664021645164574),(1631,4649138005708648972312),(1632,76472860026247664137322526),(1633,1085491218744918212),(1634,1139543211977023664),(1635,6004316231097827095129925926305796),(1636,1657391190910001193),(1637,1040455772025577607),(1638,77078355872688551347273756),(1639,1387137825308483604),(1640,59847953106111429574983815),(1641,140203907670214),(1642,139104395755684),(1643,1035923583082487951),(1644,9372085538152712339582),(1645,9482765963555997745204),(1646,140754468872388),(1648,1396163717401862163),(1649,9335070422577039343748),(1650,7010591510957722427527),(1651,732891937652792580756763607063),(1652,981897982156128310),(1653,1135026966690889852),(1654,9298172442926567202940),(1655,9371959419221405409406),(1656,1035947774888738918),(1657,101167217795220),(1658,981897982156013608),(1659,76473819441644813566705826),(1660,59243416400319521383055493),(1661,1819512527668027438),(1662,756690507694317608),(1663,1008905279020638229),(1665,8338883194402104443012),(1666,9445881514501053210783),(1667,127006747828393),(1668,1085469776657326242),(1669,76470978287233507569860753),(1670,77077322791938689929117726),(1671,103366375415977),(1672,860288145685758111),(1674,981897982155915292),(1675,9445872513896116764834),(1676,815233455163146264),(1677,12102005421855090442248),(1678,76170628652454438862200956),(1679,619027450555899340452879679642),(1680,1139541010336301218),(1681,1720444884227702831),(1682,626455392838612595821153370271),(1683,6789226074075533926550),(1684,9372026980360896495785),(1685,8302039248048468779060),(1687,9298240007364928577684),(1689,9150409306713055330424),(1690,9372026980363782176934),(1691,1116978477548609557),(1692,1121528813467394217),(1693,75566202455965444049256580),(1694,1139548161390158012),(1695,1017930077441392772),(1696,14094352928083975069758),(1697,1002799137054100239357063610372),(1698,8818584112558756847766),(1699,55012766192342647716610073),(1700,6752310067929776644246),(1701,628946084029370076052736696470),(1702,140753663434957),(1703,111225861422538290866479152),(1704,9445881522747994398879),(1705,139104395993252),(1707,344405803003156501761731517257250455675037),(1708,38387564200843729929641992),(1709,9445872513895646904477),(1710,9445881522744169046040),(1713,124258304303237),(1715,131407143289007),(1716,5152326320369743460243478668501151),(1718,1040455772025315463),(1719,16979878000),(1720,8855337967673156640840),(1721,77077544414110445611589794),(1722,8855247895680609230900),(1723,8855473075661977755750),(1724,127007083274373),(1725,127005875380399),(1726,69822476674255792762953875),(1727,1139500324043431977),(1731,77380587593332080621576354),(1732,8892267488468435869832),(1734,136351522422869),(1735,123155772080153),(1736,810742502202318983),(1737,1062973768954421416),(1738,139104060399804),(1739,69822255308817260636004502),(1740,17613609734229285804599059595764219908),(1741,1153060604506030237),(1743,9187050567989889605656),(1744,9445872506199468245160),(1745,42208039780443430818801929224256143457),(1746,37480722203630075017445420),(1747,8523413675636432093255),(1748,123157382332441),(1750,591805162583386717836973244549),(1751,633902378470293661566580809885),(1752,626465972009548977187404972164),(1753,5152326320370186245164288341106862),(1754,8523220018653901873302),(1755,1139523419156750481),(1757,11275083816),(1758,84628017435285879810891796),(1759,139653010145305),(1760,139648446742553),(1761,126458870415385),(1762,109961632350233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601695,get4 s2601695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225a036cae50c91 0x35c6a3409791a6 0x241423c80d71012 0xec67f80371572) (w 0x1a419c40d783f6 0x2a0441381f306a6 0xdc47e80d6825b 0x22d20f9cd8d01af)) (q (w 0x34dc40f879f0eba 0xdc01d82bd0e9a 0x8e60f980d71116 0x34dc3cf8925103d) (w 0x35c01d80c90e9a 0x934125865a859b 0x9b419185748497 0x185c14a83d90b12))) (q (q (w 0x22d424687910346 0x34dc40f82fd0f3e 0xec06482bd0e9a 0x35c42d80370f96) (w 0xd9e4c48366870f 0x216c0f983870259 0xdc3e5803b0192 0x222a096c0d71116)) (q (w 0x35c2cc8805059a 0x232445a42398472 0xa5211cc0d70472 0x1e7c17e88b501fa) (w 0x2f0c40f874d1a6e 0x134c2e781f30346 0x8e445684ff112e 0xec064888b025a)))) (q (q (q (w 0x228401b80230f96 0x15541bf402381ae 0x1c941e6833481fb 0x544095817d0992) (w 0x23bc3c884890296 0x248445a830b11e2 0x34dc40f82fd01fe 0xec06482bd0e9a)) (q (w 0x7cc01180d7006e 0xec0648bf88047 0x34dc01181f3006e 0x220a011c0d70076) (w 0x1fa201bc7e30a0a 0x222201dc4fd0a0a 0x35c206bc7e30a16 0x1e62096cab3172a))) (q (q (w 0xf241ae41f39afe 0x127426542398732 0xcd62048bfc859b 0x2e62011c5910045) (w 0xcea1c3c4d31852 0x149460c43a186ea 0xf362fe855f1ade 0x1e021ecc98915a9)) (q (w 0x2b7c3e9443f8026 0x31ca228c18f0326 0x2419f44798936 0x171a246c00f0026) (w 0x13f442a45758b02 0x167c42d461790b2 0x18de21889fc8c3b 0x21b432dc1fb10c5))))) (q (q (q (q (w 0x22b40fd88888cc7 0x214c2fd861c8d03 0x1a166918c608c3b 0x1f8a350c16b0f21) (w 0x99a353c7eb03f6 0x1e243b38d5105ee 0x6f2133c5ed0f72 0x17b46d740398072)) (q (w 0xb45d241bd8b52 0x1b861a7896319c6 0x2c8a331c4d30cc6 0x2bb452a475d86be) (w 0x251c2fd87850ec6 0x1e9e269881110c6 0x366c25c82a91ad1 0x277453544b98b42))) (q (q (w 0x3c40d7819509ea 0x192c09089df03c6 0x143403184d30c62 0xe4c298879a8c63) (w 0x1b4244844f139a 0x18cc4d4812101e2 0x1e6e03181e30ca2 0x344464089190e21)) (q (w 0x6544ee89ef0f8b 0x113416f832b0f36 0x5ac3c487b909a6 0x5d43b3817d0e3e) (w 0x17043e2479b911e 0x65426c89dd13de 0x18c432e879b04fa 0x1ee43c487670972)))) (q (q (q (w 0x1e9c28684d3102a 0x8c128816b02ea 0x5d40fd8267089a 0x18744e9868102d6) (w 0x99e01181810cc6 0x1b82016c02d0895 0xe1c42544b989a6 0xfec34243878a4a)) (q (w 0xcac036844f072a 0x333c13e812105c2 0x197447586331352 0x78c32586490ca2) (w 0x1b6286825100c6 0x1124538858b14cd 0x365c699835b01ce 0x1044264427d8f96))) (q (q (w 0xd5438287a50657 0x14c417f8d9509ba 0x22d4036819504fa 0x1e44392876f15da) (w 0x22b40b5817d02ea 0x222c25c885b070e 0x210c45084d30302 0xb2440f802310da)) (q (w 0x604353406d84ce 0x36a2036c06d04cf 0x1b4402863183f6 0x1eac0fe8a6a80db) (w 0x122c2298ca301e2 0x2eac398844d0ea2 0x3572319c1fb0e86 0x1cac3198c650bda)))))) (q (q (q (q (q (w 0x23ac0b8872d02f6 0x14e42b486d9118e 0x2eac128850d07fa 0x1cf44e987430e96) (w 0x1cdc39f86e103f6 0x134c036874d0e66 0x384168406d8046 0x18ce2a4857c85a3)) (q (w 0xb61ad802d13dd 0x23a2325c5930fe1 0x1fda32ec5a90fea 0x164c47c87f9069e) (w 0xada342c59d0a16 0x1a12353c191031e 0x1cd2342c59d0a1e 0x1e9e0c0879b8b26))) (q (q (w 0x164c03647c580da 0x1a163428b908feb 0x74415b85850f55 0x1f40a880e70dea) (w 0x1d640fe8a0105fe 0x5f40ba8d970e2a 0x1a9c3fa87f90ef6 0xb2401180f101f2)) (q (w 0x365a413c06d0b36 0x39c0a848c98d4e 0x315426448e980f6 0x1ff43fb87150846) (w 0x484031805d0fea 0x1bc431a87c5104e 0x1b434286e7118e 0x2923e2c02309c2)))) (q (q (q (w 0x54e095815318c6 0x192c03687c51721 0x24c0b247c580da 0x1372413c4a70feb) (w 0x1e6a476c52f06aa 0x222a036c06d0f8a 0x1c6c03681811572 0x23e62fd8a588f8b)) (q (w 0x160c2d589170f49 0x245c1f78300920f 0x16242c58271121e 0x170c1148d110576) (w 0x71c5bd89070b8e 0x293a180c8f90f96 0x161427a890f1b6a 0x15d60e385c70aea))) (q (q (w 0x241e57684d30d45 0xbdc03f825716ad 0x1c1420e81750ede 0x15d40be8725120e) (w 0x248c6ab87c0920f 0x23e43e5844d1b0e 0xc046bc8d328f83 0x1f2c483430191f2)) (q (w 0x1dd2483c8f915da 0x43c2698775838e 0x11343e08301120e 0x1e4401188f910da) (w 0xe82180c8f902d6 0x162c139890f1792 0x23e43e58d4b0b12 0x10bc1b68b848743))))) (q (q (q (q (w 0x1bc5e483a3074e 0x21b41d08d3306a2 0x1dd21d0c02311f2 0x71c00180e70456) (w 0x16243978db28457 0x273415d8827098a 0x1be457180651a22 0x1f2c0e38a010456)) (q (w 0x11340fb85fd0be2 0x23e40be872510da 0x161c5e4422b8046 0x8ac0878d330eea) (w 0x17c4436844d0742 0x8ae01188f90bfa 0x1a821d0cc791a51 0x8ae47c83010456))) (q (q (w 0x1f1411581fb103d 0x164c6d4422b80da 0x134c0d289ee8603 0x43c08486f50f83) (w 0xc06180822a8f8b 0x23e619f833b121d 0x248c0ba8d570eb1 0x241e3ce85fd1b0e)) (q (w 0x5741e781410891 0x31dc487824507de 0x36d42c4858b11a2 0x71c17f82f71a22) (w 0x1e742ba86c3038f 0x1314351457595da 0x5f438a872f0aea 0x352c2c58bad190a)))) (q (q (q (w 0x2bb448387c51a52 0x31a461683ed09a6 0x1cbe5d687f68aeb 0x164c3fc844d0ae9) (w 0x15d62c987d90046 0x11f413184270c65 0x15d411546338bfa 0x54a180c30100da)) (q (w 0xbb432c415380f6 0x1244235457585c6 0x17c42548a948cb3 0x48c23547c58b52) (w 0x1a443478c61090e 0x15ac67d83fb0c72 0xcbc2e4851d1496 0x16dc16f82e705c2))) (q (q (w 0xc0432541238046 0x43c6da422b8456 0x2eb421888f885c3 0xb9e61683750f82) (w 0xc0616f832f1075 0x1d32197c22b0f35 0x8ac39b832f1572 0x6ec5c6406d80da)) (q (w 0x23ac1b282a319c2 0x1b9c60b866b0c6a 0xa640618c2f0de2 0x18cc38a41bb81fe) (w 0x1e740ba817d0eb2 0x6ec40181810ffa 0x76427085930616 0x1ff43e2877a8457))))))) (q (q (q (q (q (q (w 0xcbe3ce818102d6 0x8ac235c5931012 0xd3c21183a68457 0x1540be87fd0e2a) (w 0x30ec3178b8d0302 0x164c3fc87f70616 0x1b4011822b08d6 0x11ae07086f48457)) (q (w 0x20242118b671629 0x1c540c0832f0ffa 0x1f546de805d0fee 0x1b9c31a8b8d0b26) (w 0x8c11586850de2 0x27d202ec06d09c2 0x1044434422b81c2 0x14e426986aa865f))) (q (q (w 0xc2c33587070ba2 0x121e03680ff164e 0x1f2c3c887c51169 0x18e60b581fb0c67) (w 0x1ee43c481bd111d 0x5d40c087671116 0x174243863902d6 0xe4c001870280bb)) (q (w 0xd7c1f6837f0a1a 0x274c51d868109ea 0x1d320dec38509a6 0x174243c7350b26) (w 0x25e44f58a3a8c73 0x19ac4ad81af0e02 0x1d0c325ca1d0e0e 0x1b402e863903f6)))) (q (q (q (w 0x2c9c5bb895a80db 0x1a4648287508d03 0x17602e863900da 0xdfa036c5811a81) (w 0xe843ad4639801e 0x1f0469981c68743 0x1c0e40f87910f96 0x30b43ba804f0d45)) (q (w 0x164c38146a389a6 0x13d41f686388e07 0x1124103835509ee 0x134c2c185ad0b56) (w 0x203c35187828c73 0x161c222483b974a 0x222a23ec47d1622 0x2c6c4f148f98b26))) (q (q (w 0x23ac4d585810b0a 0x18e42e34907918e 0x1d6c3aa83a105ce 0x30b2173c4d30442) (w 0x1c0c2e343a1970e 0x134c11083850c72 0x3242e680cf05ce 0x18e2381c44d00ba)) (q (w 0x71a48bc583175a 0x1eb43c18c2d08ba 0xb9c381883b101e 0x245c2e385cd019e) (w 0x2e9422684d30442 0x71e337805d0192 0xf34110c5930edd 0x23e402e80cf038e))))) (q (q (q (q (w 0x8860678220838f 0x1e446cd81fd04f9 0x8842c9881f0f96 0x886164805d092a) (w 0x1a14373811d1735 0x33c27080230ede 0x3c009833885cf 0x11761ad8355077a)) (q (w 0x366c0fe827d0d41 0xb9c2c9881f0f96 0x71c02e82c90442 0x8862c9886c838f) (w 0x71e0c08023038e 0x171c07882ff1191 0x243a13ec9071736 0x1d7c22283750b0e))) (q (q (w 0x127422e844a85cf 0x1a8c3ba837b0e07 0x173422684d3185a 0x1a8406487cb05ce) (w 0x181402e8593103e 0x13da41dc1c70b9a 0x43c02940fd81fa 0x1dc1bd809903a2)) (q (w 0x20c03e845d0672 0x16ac0a8822b0892 0x1eac17b8a710b06 0x11241ad833880a7) (w 0x2a742c58273021e 0x1c0a029c05314ce 0x1a84041c053094e 0x33c3b787cb0192)))) (q (q (q (w 0xb242c9881f0972 0x71c2e686051076 0x886011822100ba 0x71c11085fd11f1) (w 0x49c34d41c78302 0x8860a5815100f6 0xe82381c1c70d85 0x231c35183a18912)) (q (w 0xb9c3fb8c2f0dce 0x1fe43ce85cd089a 0x238a41dc8030046 0x1224329827d035e) (w 0x1fdc12886f10dce 0x1f543428d7500a6 0x200c41d82c90972 0x1e7402e80c909c2))) (q (q (w 0x2014337877b0fe2 0x1c0c01181c70ff2 0x174064870308fa 0x1fc4011879d0ff2) (w 0xb9c3514053838e 0x231c1d080c90f3a 0xb9c3fb8c2f0dce 0x1e742e680c9089a)) (q (w 0x1fe4401866f0ef6 0x43c4a5427d8046 0x20c3af844503a2 0x5d43ac827d0592) (w 0x173402e80c90c0a 0x1fc43ce80230ff2 0x71c402866f0ef6 0x60466d408380a6)))))) (q (q (q (q (q (w 0x71c02980830abe 0x20e217899680a7 0x32545de41c78b56 0x2a403f87a50aaa) (w 0x173c53882570122 0x71c0c387cb09a6 0x269434587910912 0x2c9c33587070cd2)) (q (w 0x1c94011886d0ede 0x70c44580ff02fa 0x1e440be87251a16 0x2c9c33587070d16) (w 0x114c3e5876f01fe 0x3fc5938669134a 0x2c9c33489a51882 0x366213ec0ff0b26))) (q (q (w 0x9ec08f81db0366 0x9443338b430c9e 0x228445687eb164e 0x3fc064827d0b26) (w 0x34c06782990186 0x3fc62041db8196 0x222c1e6838684fb 0x2c9c33489a504fa)) (q (w 0x33c0ed85930ede 0x30ec37341db81fe 0xe1e1858c2f05cf 0x3241c38ba50fed) (w 0x21c3c0230ff2 0x200a000c01b0366 0x245c5f3401b870e 0x19a44d2827d0ffa)))) (q (q (q (w 0x113414f84d30b9e 0xc2c01187f901fe 0xe1c1738684870f 0x76c402830b0036) (w 0x17406484e10046 0x2ae440a401b80a6 0x14e00d818103f6 0x11142c38a6508a9)) (q (w 0x5f438f8d0b039a 0x7ec06787670f72 0x7ec34587890192 0x6f20edc8eb118e) (w 0x1f8c2cd89df035e 0x6f4331861c837b 0x47608e805c837b 0x1924341811f0379))) (q (q (w 0x1f8c128811d03b6 0x11340fd88151112 0x6c2cd805d0046 0x14e00d89d300a6) (w 0x10c421783bd0675 0xdb41ba83510692 0x4761d283a7088a 0x13dc53d818f0679)) (q (w 0x9c1cd85870862 0x47608e84450896 0x196a029c18100a5 0x6c02981810046) (w 0x6f61af8a3a80a7 0x15842e841db872a 0x76c2b185d085cf 0x8ac6a141db85ce))))) (q (q (q (q (w 0x221416f8cfb11d2 0x2d0c08f81da85cf 0x342c11781c305ce 0x34c064817d0e3e) (w 0x1ee414c80c30196 0x199c34480cf0ece 0x19ac3838c590f12 0xc2c5938669134a)) (q (w 0xf9c63740cb81fe 0x112c2c383490d56 0x32c429811d088a 0x1e242298489038e) (w 0x2c9c33489a518b2 0x33c3b380ff0192 0x14c14c888912e6 0x186c02e801b03f6))) (q (q (w 0x6c4e9805301fe 0x8c32d801a8197 0x14c07f861b0196 0xe64665833c80a7) (w 0x4741a885870862 0x6a065c44b088a 0x1d4a00dc0530c62 0x14e3b9876715da)) (q (w 0x1d6a067c5930c65 0x1f143a9405380a6 0x23e40b580ce823f 0x36fa067c1810036) (w 0x76e00d80cf03f6 0xac2173c16b0f11 0x24140ed42b1801a 0x1f146d440cf819e)))) (q (q (q (w 0x33c00d88090f3a 0x1b3a00dc0cf0fb2 0x191434041db8426 0x189c06d43498cae) (w 0x121a06dc7390c12 0xf430f43518036 0xf61b2805708ae 0x621b2c62b08a5)) (q (w 0xd9200cc50d003a 0x5c424588c7007a 0x4c200cc2510032 0xff400c86d91b3e) (w 0x2ae4399874b0a1a 0x1d4414c81fb0e86 0x6600d805d06a2 0x3c40818da30e59))) (q (q (w 0x1d0c3a8844d0c36 0x6c00c873703f6 0x1cc4065401986a2 0xb4400b833c803b) (w 0x1cac06d88cd088a 0x1c24396817b00e2 0x3c408281030162 0x1cdc162861b0306)) (q (w 0x6439e85a5003a 0xd440fd87430e62 0x17406480230e7e 0xd444e9801b0ea2) (w 0x247a00cc351120a 0x170c268851d07ee 0x94412a87128037 0x24f41bd845c803b)))))))) (q (q (q (q (q (q (q (w 0x234052403d8b56 0xcf419c844280bb 0x2400983bd00e3 0xf9446d841b001e) (w 0x82a065c5fd09a2 0x147c69040db9b6a 0x1bfc13888f50b92 0x36a138c4d30576)) (q (w 0x171c29885850b5a 0x10bc22240db8b96 0xd3c414895286a3 0x10bc22143658a4a) (w 0x1c9402f885a870f 0xe86217858c80bf 0xf360c88193077a 0x115608180ff0e59))) (q (q (w 0x3c19e80ed0891 0x11741de80130012 0xc8c61e447d8a5e 0x16ac22e44878b52) (w 0x302a25cc8d919ba 0x126c5fd456186c6 0x186e2c988088ac7 0x82a30ec5930ff9)) (q (w 0x16b42e78d090a9e 0x12e625c85250b02 0x15540e7837b09f5 0x185e61b86168a9f) (w 0xcf2313c0b701d9 0x140442a462b877a 0x1f92319c1e710b2 0x18cc3f487dd09fe)))) (q (q (q (w 0x120e25284828c8b 0x193e2a48be507b1 0x141c06646578f62 0x170c29788688cb7) (w 0x1a0629588688cc7 0xda2342c09907e9 0x138c11883db0a82 0x4142ea829d1322)) (q (w 0x23ac2458c410616 0x9a2118c8cb118e 0x82a14ec7a70f92 0x164c401436984b6) (w 0x150659b879c87b7 0x1d0a2eac5571a09 0x1872345c29d02ea 0xa7434587670f92))) (q (q (w 0x353c28e8da08d17 0x121632384848d47 0x137a323ccc91139 0x78c1a0851d032a) (w 0x94c0308a850ad6 0x1826304867a8d57 0x1eac2e4814516b1 0x51626b858118ce)) (q (w 0x172233dc5930fed 0x1c0e17e86290b06 0xc52242c6b10909 0x148c0fc821319ce) (w 0x1b4436b86790cda 0x8cc22988b90a86 0xc0424283310756 0x31b4261891f078e))))) (q (q (q (q (w 0x5c401185b707fa 0x9440c0873902f6 0x22e42a7874483f3 0xd542c3842f1862) (w 0x1cc4685844b088a 0x8ce1688c9b0dca 0x8cc180c0e90f35 0x25ac2ce86e7118e)) (q (w 0x5ec39581830e12 0x51439b42338302 0x1cf4118834f084a 0x17bc29287510466) (w 0x25ac2ce86e70abe 0x1cac0c187090e62 0x30c20a2c18102f6 0x254c685842f01aa))) (q (q (w 0xc046db85a90e62 0x17342d481f90e7a 0x1c240a286050e96 0x25ac39987470e56) (w 0x19dc25f868b0b36 0x1b9c46386f10ca6 0x1bb436e86ef0d7a 0x60c0bd81810b3a)) (q (w 0x172417e879a828b 0x17bc3a5891f0a3a 0x1ccc39587510b52 0x5ec0a2848b0982) (w 0x167437686dd0302 0x620a2c4bf0d16 0x6b20fcc7cd0e06 0x172407380e905fe)))) (q (q (q (w 0x335426b858118ce 0x149413481f9069e 0xa144a941f9828a 0x3c19e42318b1a) (w 0x358c1188431085e 0x307c00c899917ea 0x18146bb85a909a6 0x166c0fc803b025a)) (q (w 0x5140f984bf0d16 0x7ce5e1880e828b 0x3a431488d50895 0x5ec39a872b05fa) (w 0x5160a285930302 0xaf417d8b6b1311 0x14d20fccd0f04d6 0x1bc35c4233857a))) (q (q (w 0x164c3ff406f80d2 0xc066888ce4850b 0xc563a284fd0e95 0xeae3a585090e79) (w 0xbd413688d50b19 0x1db21e3c5a91ae6 0xcf2212c7610a12 0x64c4b144858012)) (q (w 0x68c00c44c1831a 0xd8c4e144c3983e 0xd1c1278ca68a47 0x1a4c34e867d080e) (w 0xe4c1ca83bf0c4a 0x1872203c4930922 0x3a46c74543828a 0xe4c1a0844b0cdb)))))) (q (q (q (q (q (w 0x1bbc4d4874300c6 0x1f8c429859d06c6 0xd9233cc543028a 0x1d0c0ba876701d2) (w 0x18542ba4365828a 0x150c1b286788d63 0xd960a28883006e 0xd92203c4071171)) (q (w 0x5d43b443658196 0x1af60a287428cf3 0x19b429183410895 0x1bbc4d485430d7a) (w 0x220c3f188530b3a 0x1b461b2812d028a 0x1b9c36bc53b14d9 0x16a400d47038b3a))) (q (q (w 0x6c4b08cd88ebf 0x36923cdc3e509a2 0x353c0988c5f041a 0x186c29d83dd0d46) (w 0x16dc1ed82510ebe 0x1bb436e86e711d6 0x19ec39c8b910b3a 0x3e45d843db825a)) (q (w 0x1b9c2db8c171a1a 0x1e9e59287ee8d47 0x1b9c36087e90d46 0x101c45846a386c6) (w 0x200c40e878f15da 0x19fa203c3630046 0x78c65e81b70332 0x101c128870313be)))) (q (q (q (w 0x148c57b816b077e 0x191c58180cd00c6 0x16dc1b18b130d46 0x1bc432981450046) (w 0x1bbc4d486e7118e 0xf6c2ce86ed0dba 0x19ec1b2812d0da2 0x1b743af879a87b7)) (q (w 0x2f14098467b8dda 0x1d2c33d853b1126 0x167437686dd0e66 0x78c62f81da8e07) (w 0x9441fc853b1a9e 0xefc0ba876d00a6 0x18c2918af702d6 0x1c0c3518b03019a))) (q (q (w 0x194c47589a90dba 0x1bc437386ef0dda 0x5142db83630b3a 0x5d439e40cd8f92) (w 0xf6c3e480cd0ec2 0x3363688365025a 0x76e36087a70fd1 0x135c1edc5870885)) (q (w 0x247c1c6851d0682 0x6dc00f867e87f3 0x2bdc4ef81e307f6 0xd8c58980630a46) (w 0xfdc5b388b88cff 0x231c1b188b107f2 0x1b7437789a90dce 0x112a1fcc59d0dda))))) (q (q (q (q (w 0x101c0ba876d01d2 0x1d2c03185230682 0x231c3788653028a 0x2c0c32386ef1352) (w 0x76c1fc8ca51896 0x17c437386ed0dba 0x612203c12d0b3a 0x11fc05880b3027a)) (q (w 0x1acc10a8217020e 0x1954367862d0c7e 0x4c41e181b7075e 0x30445d884eb18be) (w 0xf7429d8d4f0cfe 0x312c652840704a2 0x76c3238b0307f2 0x1b0447589a90dba))) (q (q (w 0x1bb4329863b118e 0x167437886e70dde 0x51401185b706c6 0x78a058c5f1025a) (w 0x1a741098405013e 0xf0c1eb86250d9e 0x1b7462f8d4f0262 0x1bb432988c711d6)) (q (w 0x9442ce86f10dce 0x215c42f809f8a76 0x2c43ee882510b2 0x5142db80cd0be2) (w 0x2c63688365025a 0x1d12059c5f10ebd 0xd0455a40cd8162 0x41e48f87490a3a)))) (q (q (q (w 0x4f648f8ab10e91 0xc3415c8c610e1d 0x26b20edc305060e 0x27fc09183af0922) (w 0x9ec09080f101ea 0x205c0ed833105d2 0x1ffc0cc819717c6 0x14f444888350592)) (q (w 0x3d63f2806304a2 0xfec07a8b0f0cf1 0x78c0d78195027a 0x334031866f13be) (w 0x26a436e80b31136 0x18d432988c711d6 0x1bb437486770cd6 0x167437886e70dde))) (q (q (w 0x1f9444a885504a2 0x166c09686d10162 0x30ca058c365028a 0x1f52059c5f1090e) (w 0xa3426e85c90a2e 0x33606485870b06 0x334297833519e9 0x2e941c3816b0ef2)) (q (w 0x1bc4310834f175a 0x5143f187330b3a 0x3361b2803b0162 0x84c34e851503c5) (w 0xf0c1eb86cf0c4a 0x1bc43298d4f0ad2 0x317c37686dd118e 0x167437388eb0a76))))))) (q (q (q (q (q (q (w 0x48e21789ca81eb 0x31bc02a83f715b5 0x10bc19e81e3123e 0x6ac28e852f0862) (w 0x2c3c2e48953032a 0x5d43b382fd01d2 0x18142d485930ffa 0x1a2c3dc859b04a2)) (q (w 0x1bc432981451112 0xec2ce86ed0dba 0xd9405886bd069e 0x2f142b4413d819a) (w 0x14ec37686dd193e 0xe9c023839c8333 0x6660cc859c83b7 0xe1c61884a516f1))) (q (q (w 0x160c2e1852f069e 0x9440cc8751175a 0xd94066803b0e96 0x1e3a0ccc13d0162) (w 0x5ac00d8b4116f6 0x6642ce86ed0dba 0xe1c01d85c30a5e 0x4f45d68583069e)) (q (w 0x6e1b280b1019a 0x1d2c3a88747013d 0xe140a285b70e72 0x43c15d409f8076) (w 0x1ae418e81cb0333 0x84e3e38c9b0f56 0x84c10bc1750ed9 0x22c43c78ca5103a)))) (q (q (q (w 0x3d2109c59d02d6 0x129c34240f5866e 0x3c13dc53906de 0x147429786b50ace) (w 0x164c404828d01d6 0x94407a8cef0f2a 0x1b740b586470426 0x167437386ed0d82)) (q (w 0x10c400d85f1013e 0x2e941c385830b16 0x33409e834f175a 0xd940a285b70076) (w 0x9ea00dc0b1070a 0xcf42b38cf1186a 0xa34075851d0a5e 0x5ac3c585930ffe))) (q (q (w 0x1d142ce86ed0dba 0x2e941c3843104a2 0x1ef444a834f175a 0x6c4418d770fca) (w 0x6e0a283650162 0x1b9204fc4951629 0x32ec2e840b181d6 0x19ac07f830b182e)) (q (w 0x33637388eb0de2 0x1bcc49f80e306cd 0xaf441b8ce51902 0xc7469240f58f72) (w 0x85a07ac7b901ea 0x4f640e88030466 0x157c6b784b917cd 0xc543a182138bfa))))) (q (q (q (q (w 0x14e441f856484f7 0x1cb419184a90bd2 0x30bc37686dd02d2 0x2c045d6428d8e96) (w 0x147414683d88573 0x32fc46f85f11206 0x1cc40a285b70ea2 0x1b9c36b828d8e6a)) (q (w 0xae439e874b0b3a 0x1af410987350346 0x6c0a2827b0b26 0xba61b18a6884f7) (w 0x5d43b380e918cd 0xba4429834f12c6 0x68c3dc81f9102a 0x7e60a285930ffa))) (q (q (w 0x3d63c480f51029 0x7e4447866f019a 0x5142ce85930ffa 0x33540d1861c83f3) (w 0x140c4448853069e 0x7e60a281f909fa 0xcf2174c1a30571 0x326c16883a300d2)) (q (w 0x1ddc3a9834f175a 0x3fc62243358f06 0x3e46224337918e 0x8cc666882286cb) (w 0xd9465e817500a6 0x231c0a285b7066e 0x1d821b2c59d0dce 0xf0e3fb885f1972)))) (q (q (q (w 0xe1c1ce80b319dd 0xf0c1a784c1175a 0x2ec41af8175066a 0xd940b580ff0dce) (w 0x1fda059c1f90b3a 0x33020f9cba503e6 0x2cc0b58cbd05d2 0x7e40a285b706ca)) (q (w 0x1c54211839e8167 0xae43b042e98fee 0x5f417481a301d2 0x5d4090835f00aa) (w 0x3272174c0c91762 0x7cc17484e5089e 0x33409e853b0dae 0x18d436085930166))) (q (q (w 0x84c2ce86f10dce 0x2ce13d801b03f2 0x1ae4066cc35074d 0xe1c21881a500de) (w 0x185c1a78bad0572 0x7e410980b309fa 0x1d14037c01b04f6 0x67418086d48167)) (q (w 0x26241b38c7b01c6 0x205c41b82bd1a4e 0x4f63de80f101fe 0x164c3ff81751275) (w 0x220c2db889b0be2 0x7ce059806f028a 0x1da41198b27102d 0x164c3ff813d02ea)))))) (q (q (q (q (q (w 0x19ac0f9866f0f16 0x6c059859d0de2 0x1a406640b380de 0xe1c21881a50daa) (w 0x185c1a78bad0572 0x1bc44180b30426 0x32da00dc1450036 0x1441bf406f84a6)) (q (w 0x2372059c4f309ea 0xc2c61d40cd885e 0x1de45d08db4827b 0x5d4533875283e7) (w 0x114a0fcc26b0512 0x1044e74233978a 0x1fba13dc0ad0152 0x1dca15cc7790f8a))) (q (q (w 0x14d40b58175023e 0x17c433d411f99e6 0x17c404342e98ea2 0x21e3cc87d70fde) (w 0x1d2a029c17500a5 0xae2174c73305d2 0x36f46e242b98f32 0x5ac15c80530603)) (q (w 0x18d400d814505d2 0x1d5a029c59d0de2 0x7440cc42b981d2 0x64c3ba87a08333) (w 0xa1c0fa4335801a 0x196449541f583e2 0x4e417682e307f6 0x1ba45f0856b0276)))) (q (q (q (w 0x1b7452586f10cee 0x30342e443658dda 0xa521b3c5850b16 0xf0e2e4839f89aa) (w 0x78c0d8805b0d61 0xf5e2878be103ba 0x2c3c2e484d50895 0x160c0ba876705fa)) (q (w 0x150c2cd8743088a 0x19b43a143d9828a 0xf660a2854307b2 0x223c337813d01e9) (w 0x1d0c2ce86e7078e 0x2b3468388890a12 0x214c1ec85cf0a86 0x6c26981450f72))) (q (q (w 0x2a341b3829081eb 0xf661ad84dc86cf 0x2e3c01e85bb09b9 0xfe6145803d860a) (w 0x3ba202c0190035 0x101e26985250aee 0x14d4227c7570e65 0x10142cd8299058e)) (q (w 0x1d2c1288be088ff 0x281c5f0428d851a 0x11fc146811f02ea 0x4b42ce86f10cee) (w 0xa64163853504f2 0x3d4202801b0b36 0x11fe2fe8406823f 0x6c16f8989023e))))) (q (q (q (q (w 0xb1c1b380f5080a 0x47e202859b0532 0x1124244813302c5 0x43c372835b08a6) (w 0x147c6da80f10212 0x5a4198872d060a 0x1d2c39b825104d6 0x19dc269844d0e56)) (q (w 0x113c37388c70de2 0x101c096859d080a 0xbf453c41338036 0x8cc0834367880a) (w 0x299c6da828701e2 0x9ac0ba87530eda 0x113c099816b06ce 0x1bb446389a90dba))) (q (q (w 0x4b42ce86e70dde 0xb7c08f801b080e 0x10144c482fd05ea 0x6ac1ec410781ea) (w 0x19bc13581f28267 0x7ce39980870fae 0x1b94119c2e10e59 0x1cdc13589fb02d2)) (q (w 0x6c20284d30e56 0x54170875287b3 0xd9c13589fb02ea 0x16f409983d902d6) (w 0xbf44c481070b82 0x47c00d840509a6 0x27ec582833c820f 0x16b418b89a31742)))) (q (q (q (w 0x19bc135820b0ef2 0x1ccc04387d703e6 0x8ca043c01b09a6 0x183405786e51896) (w 0x138411780390c86 0x147452840398e6e 0xe410585ad0b92 0x77402d8057035e)) (q (w 0x1cdc128826b03c6 0x6c269874b05d2 0x194c37381951096 0x167437686dd0de2) (w 0x6a40d580871606 0x43c35c4039880a 0x34443b682bb0456 0x20743c7826b02ea))) (q (q (w 0x78c0ef8251035e 0x21c01c806302d6 0x6ac2ce86f10ca6 0x2a3409681950352) (w 0x166c08f81071096 0xa32043c0f5080a 0x19dc31a830108fe 0x113c287859d0de2)) (q (w 0x6c13c82df1312 0x101404380e90192 0xae439940af81ea 0x6545628364820f) (w 0xd412883dd07ae 0x191c372872b0e96 0x1b7467081070602 0x19dc33586350ca6))))))))) (q (q (q (q (q (q (q (q (w 0xc2c37886e70dda 0x212c09680530b3a 0xa6406182c7015e 0x3ac07180c90b36) (w 0x3d4202808701d2 0x7345488c8a806b 0x1d6a057c7370dca 0x2bc0b5817503f2)) (q (w 0x134c14182891312 0x3a407580e30036 0xf415d40af880a 0x5a4396810f01b6) (w 0x1b94395826b03a2 0x38c26987370072 0x3a4064805301d6 0x4b42ce86e711d6))) (q (q (w 0x21c01a80af1096 0xe607a801b080a 0x9ac15b83f904e1 0x1d6c3a980db03a2) (w 0x4840ba80f1167a 0xe40b582b900c6 0x1bc4373863511d6 0x212c09680530b3a)) (q (w 0x3240748035015e 0x1014269844d010e 0x1d5201ac01b01ea 0x6343988b0f02ea) (w 0xd6202859b006a 0xa6416385351b89 0x371201cc73d0b36 0x43c34c403d85fa)))) (q (q (q (w 0x34440d782bb0212 0x6540d481ab03ba 0x3712029c26b0f5a 0x1e0c3298053161e) (w 0x1674128866f0de2 0x2484096885910be 0xe4407803d1096 0x101401a87dd0e7a)) (q (w 0x346a01ac0f50b36 0x8ec0f8403980aa 0x81c1058a7b11a2 0x7d401c802080a7) (w 0xcc438482490122 0x1cb433b89a902f2 0xc2c47886f10dde 0xeac3a8872b0b3a))) (q (q (w 0x1092010c2fd05be 0x4f4373859d02ea 0x341c1a080211b82 0x173c17a820705fa) (w 0x29e439b402189a6 0xbf44c480210073 0x9b402983388043 0x841e1405384de)) (q (w 0x23b42268bc30c72 0x14c07a8213078e 0x173c20281a31a0e 0x6c26980350f82) (w 0x13642df858c8043 0x173c0d18d0700a6 0x1940f8408789a6 0xcc40bc82490e12))))) (q (q (q (q (w 0x2be2ce86f10cee 0x2bc17682e30691 0x1bb433586dd1496 0x1cac2ce830b0de2) (w 0x1d1c1d5874b0ea2 0x85a057c1a303b2 0x2bc6e0830b0376 0x72406481d909c2)) (q (w 0xce40438d0f0072 0x8407180e90882 0x173c3e08213078e 0x68c26c851d1a0e) (w 0x3d401a840509a6 0x120c1e640218036 0x1b9c09e87d30b52 0x1cc419a85090b3a))) (q (q (w 0x23b422680211ade 0xd420284d30346 0xf0a010c01b01ea 0x14c2268639007a) (w 0x68c3d6873d0f82 0xd42028d070b9e 0xd6010801b09a6 0x1cf401a80e91b89)) (q (w 0xd12010c4050042 0xcf453d8c6f06ea 0x1c7c1188431085e 0x1674378865300de) (w 0x35c44487430b76 0x6340a2868b0fc6 0x14944cc84c3032a 0x6ac269834f09ae)))) (q (q (q (w 0x6c0108c1f080a 0x30d41ba839c806b 0x2eb41c380e3067a 0x10140d58035174a) (w 0x8460f834f031a 0xc2c3eb401b8036 0xfb42ad40218fde 0x1bfc233824109e2)) (q (w 0xd62f385e90b06 0x219a01cc2bd03dd 0x1644433403d8b2a 0x2a3a037c9ed00a7) (w 0x10b422f408781d6 0x35e2a38aae815f 0xeb4221835b0d29 0x229463a803d085a))) (q (q (w 0x14a01ec81910ee 0x45408686951942 0x14e40c887700de 0xf40298bd91141) (w 0x14e22e83e0807b 0x128c3c6816b0e8d 0x221201ec877007a 0xf601e87470302)) (q (w 0x1be1288501124d 0x22ba06dc1b11145 0x1fb207ac88d0bfe 0x129c19541078b2e) (w 0x4ce2868c6c823f 0x74a0a2c26b056d 0x6ee27a84f300a2 0x13d20f9c5f1169d)))))) (q (q (q (q (q (w 0x4f433841f5855e 0x6440c9858c83f3 0x5f40b5870c8427 0x8be02882ba842f) (w 0x8c63fc80230ff5 0x8ce00d80230d35 0x1112138c36b08bd 0xa0e2168ca101da)) (q (w 0x306a146c49f16f1 0x9c2111c4d90446 0x1f443ee4271893e 0x2c3466142b993b2) (w 0x4c0048b410672 0x8c43442c7801e 0x3c1c042e190f2 0x127c38c42e987c6))) (q (q (w 0xcd627f8ba88603 0xd162a8837709e5 0x18121a4c5971165 0xd962e585c90b52) (w 0xd9e66980511905 0x117a1d5c45d0885 0x1a5a1e1c33b067a 0x1ae435786d5159a)) (q (w 0x163c37a85030a1e 0xf1e2c9859d185e 0xf3640980231021 0x227a1ebc4010d55) (w 0x2dc08c43d984a2 0x8c00d88628233 0x63c0c984f687f3 0x10163da83710803)))) (q (q (q (w 0x101e25884ab1375 0x8c63fd801b0461 0x1322109c42d0425 0x63c1584425883a) (w 0x16443d842b18326 0x114e2c787ce889f 0x84a23fc7b50466 0x1362109c44f0b52)) (q (w 0x1372243c193031a 0x149426e44b98a5e 0xe02261c193031a 0x63451444dd87c6) (w 0x136429b84eb8326 0x145e0c087308a2b 0x340c88b3d0525 0x7fc28a451f831a))) (q (q (w 0x17420c9c193031a 0x2fc452743118622 0xc0a28aca3b09ea 0x7fc2a0829301d2) (w 0x1e74104818d0322 0x7fe2d78bc68323 0x1ba2a0c16b0f01 0x64a288c4910a22)) (q (w 0x145c3dc81fb0abe 0x540ba87308327 0x560038011001a 0x1c0c9844f0df1) (w 0x5457c800d0022 0x1c0c986f908fe 0x150200ac00d0022 0x3400380110642))))) (q (q (q (q (w 0x542c986f4889f 0x1c00681930df2 0x44c4e640158022 0x11fe00a83c28327) (w 0x1a6a28bc58f0df1 0x5ac61845418b2a 0xeec23f84a30f02 0x11fe00a83b3076e)) (q (w 0x11fc63781811861 0x541d983b70776 0x15062a086ae88ff 0x15722a1c665053d) (w 0x159627b84f30482 0x1c22bbc07d028d 0xb842a04071802a 0xecc1dd847f00e2))) (q (q (w 0x1aba038c015076e 0xcf422145bd8b2a 0x183619f8b488b83 0x45a30ec49f022d) (w 0x165445946218932 0x16bc1d046258046 0x18b6312886c8743 0x7b615e81c503d9)) (q (w 0x1d3a31cc969130d 0x17d4369463b8b1e 0x190e033805c8c7f 0x191e208841d15c1) (w 0x195645a82870b49 0x217a332c37701ad 0x191c5fe466d8cb6 0x112c0a5812b08ba)))) (q (q (q (w 0x1dcc3ca872901d2 0x223c0ba816b02fa 0x20243a886551666 0x28ac2cf465590e2) (w 0xd3c4168bac8cf3 0x1d4433c8dbe8cf7 0x28a33fc8b50cf3 0x135a1f4c0ad07d2)) (q (w 0x12b440546858a4e 0x195633f86548d17 0x1dca33fc58f116d 0x3a46e0469582ee) (w 0x19543a8861b10e2 0x13cc1f8845e8c37 0xfb41f884648d3b 0x21c430d893087e3))) (q (q (w 0x1a8e6b68b488c37 0x111a355c3771485 0x143c65544478862 0x220400d867e8d63) (w 0x186e32a88710c36 0x202a1a3c3bf068d 0x12b422e43bf8932 0x19fe1b88cc28cab)) (q (w 0x1112359c35b19f1 0x2dba35ec43101c6 0x323444c46d189a6 0x3762fb80dc8e07) (w 0x11145e48627077d 0x163c402470d8866 0x8c42c788068e1f 0x2c341b580088e33))))))) (q (q (q (q (q (q (w 0xbbc1a7845f070e 0xd54225436b885a 0x1d1e185889e8e73 0x1d2620e84111375) (w 0x30020ffc3b903fd 0x91404e4755876a 0x1cd43188806813b 0x44408583c28c63)) (q (w 0x94437d475f96a2 0x1e3618587f08eeb 0x13223cdc17d0e29 0x44c4f6479d87ee) (w 0x1e9e1be8bb88f43 0x206a3e2c12b02c5 0x11bc2c647d98916 0x111405b80bb08c2))) (q (q (w 0x2e72237c4d3085a 0x117240cc45d0a4e 0x2f3c1c0481b88de 0x44c233438196da) (w 0x2761f9809c904b 0xfce669836706fd 0x2312414cc3f0bd5 0xf8e1f383e311ae)) (q (w 0x324241ac5950c61 0x202241bc3b90932 0x13fc397483b8dae 0xee45d684288e5f) (w 0x20fe2af842f076a 0x238426585f51075 0x20bc1c6868302d6 0x2eb43fb88370ff6)))) (q (q (q (w 0x1cd427083b507ee 0x1cbc21783870682 0x1fe4387842f107e 0x2ffc05c82828e1f) (w 0x1e8c21440b98462 0x1672141c3b50772 0x5042e4851d1702 0xa0c5ff84450172)) (q (w 0x10bc1fb88090a76 0x8c427e85ab0abe 0xe645b640b9900a 0x101c0f98429070e) (w 0x18c440282310172 0x1fe4270870f100e 0x2e62af83b50772 0x50616f88e91079))) (q (q (w 0x7ce2e4856d0b8d 0x8c625684b31375 0x15642ae83711acd 0xd3404283d48507) (w 0x152c2588aea869b 0xf562698c7c8733 0x1672203c35b1465 0x309a214c5d311fe)) (q (w 0x127c1d545598f52 0x39c23545c78932 0x27b405b833a88d7 0x2562387c0af075a) (w 0x265c4dd472f885a 0x44423284e906f2 0x11ac0b6877b0462 0x1cd43978931085a))))) (q (q (q (q (w 0x110c64c847682db 0x1cd40b68a048463 0x126424f89ba82db 0x59e0b3873488ef) (w 0x5cc38a874913c9 0x1ff40b3877b0e6a 0x1ff409b870d02da 0x45c235416782da)) (q (w 0x1ff423b81670eb2 0x10b4498872f02da 0x5b623186f082cf 0x23405444638b3a) (w 0x30f4121896e88ef 0x24c2386c5a90bce 0x1cbe2168bc90e1e 0x15723d4c5ef0e19))) (q (q (w 0x134c2e7482f8486 0xac1e8835c906f 0x13dc1cd8be88057 0x7a626981e903d6) (w 0x190a0f5c58f10dd 0x143c2ce439b8832 0xae615c81208c87 0x1aba41dc3751995)) (q (w 0x134c41d8d630316 0x20f62c888b28317 0x6a426c822913ae 0x20fe0c5886f09a6) (w 0x33ac105843712c9 0x1f3c29b8bf31622 0x250441784f490af 0x9ac23982910556)))) (q (q (q (w 0xa1c167871090ef 0x10d405e80c110ee 0x1862388c26b0b1a 0x18661358291055e) (w 0x13d430c828b1af9 0xb5c4b382db0aba 0x82c388858305a6 0x163406082ba85b7)) (q (w 0x319452985b50486 0x136c16d8205039a 0xec41da834b0a4e 0x62c13587cf10ae) (w 0x134c41d8d630d5e 0x20fc69f418b907e 0xaea16dc4d30352 0x1c460e68a530486))) (q (q (w 0x4c1bf86eb10ed 0x13dc15d83ed059e 0x44005826b09a6 0x10d421885830402) (w 0x20fe21b80c1017a 0x9ac16782ab0521 0x14dc5f98012859f 0x13641e7835d10af)) (q (w 0x22f417a828709b6 0x80400284d308e6 0x30421a84310b06 0x20fc27a4473886e) (w 0x134c05e8473059e 0x4c375837e859f 0xaec1f68a4f021a 0x16cc00584f709ea)))))) (q (q (q (q (q (w 0xb3c2c6896705ae 0x81400884d304d6 0xf3c42b44738402 0xa2c62984db09b2) (w 0x186407180b7117a 0xb4c2d982d708e6 0xb3c2c68a130b5a 0xb3e13584d30402)) (q (w 0x1dba239c2f10ec5 0x18662c780b5816a 0x275c06f80e305b6 0x1ebc26c8229052a) (w 0x134c0e6820b0352 0xb3c008800504d6 0x1364294882e85b7 0x1634105828b0bc2))) (q (q (w 0x2f438882bb056e 0xb3c008826b016e 0xb6c27a84f707da 0x8a414a40bd89a6) (w 0x4a114c1a909b2 0x21b241fc9990b56 0x21de2c788578b2a 0x21dc448ca751165)) (q (w 0xdfc2c6883f189a 0x1c4415f810d0182 0x2f4114820b1522 0xb6c27b84f507da) (w 0x134c0058011059e 0x314c54740bd84d6 0x2a6a167c1ab1ac6 0xee414a820b0872)))) (q (q (q (w 0x13641bf8c530a52 0xb6e00181ab1ac6 0x15744c48cf703e5 0x13d4027837b0e22) (w 0x1ebc13581d109ee 0x8c35f41f389a6 0x7ce05e81f30d36 0x63400a890d0f8d)) (q (w 0x21842ca887e907f 0x227628b86ae912b 0x239a44fc5910f21 0x20fc3e748a38b1e) (w 0x73407e8a52907f 0x358c62982951312 0x134c0f980030356 0x20fc44880fd84d6))) (q (q (w 0xbd410541f39146 0xd6411482950a6e 0xb6c26d84d918a6 0x74419d81ab1ac6) (w 0x13d42798a53031e 0xb6e05e826b09a6 0x250406289891a3d 0x3f45eb85a90aa6)) (q (w 0xb6c13584d30f5e 0x2bec41d835c818b 0x14dc4c384d90356 0x259c2c68439076a) (w 0x31405e826b09a6 0xce207ec2db0a8a 0x136c0178c531076 0x9ac26981a90452))))) (q (q (q (q (w 0x15bc2634891817a 0xed41ae84d70ada 0xb5c2c6843908da 0x293c15f82bb03e6) (w 0x74427b8a4d009e 0x2f413584d31076 0x31405e854105b6 0x10e644880fd0416)) (q (w 0x1634004846d098d 0xb4c2a3856d0ade 0xd6414a81f30a6e 0x136c26c8c53057e) (w 0x10e40d58d63059e 0x9ac269820b01fa 0x31644880c505b6 0x13c19d8d6306fd))) (q (q (w 0x7342aa871109ee 0x2f413584d3018a 0x163c3e540c585b6 0x20fc26c856d144e) (w 0x3140c680150f8e 0xac2062c4d305b6 0x1a1400740fd8982 0xb5c2c6842f08ba)) (q (w 0x13c41bf804f0576 0x2c445c9820b04d6 0x151c06280fd09a6 0x7440d5889c83e7) (w 0x136c4f783388563 0x15b451382b0859f 0x13dc0e882cf0a4a 0x3f426980bd03e6)))) (q (q (q (w 0xb3c57d84d7018a 0x134c0f984f703a2 0x7ce06280fd017a 0x74419d81ab059d) (w 0x2f426984f509e6 0x1ae2158c0c501fa 0xb3c0d582d780e2 0x8a422084da85b7)) (q (w 0x17844a0858d0352 0x13c38882bb149e 0x134c16d81d109ee 0x31407e80bd04d6) (w 0x289c28b40fd8562 0x135c292856d0316 0x7cc41d8d63069e 0x134c06282b101fa))) (q (q (w 0x330c25d40c5817a 0xeec1db8cd30226 0x10144898ae905b6 0x20ec6b18371069e) (w 0x31422680bd09a6 0x143c0c483c681fb 0x6bc0318a270df2 0x28ec27986e50ada)) (q (w 0x1a5c19d869909ae 0x6540d181ab15f6 0x134c05e82cf05b6 0x300c321418981fa) (w 0x1a5a0c5c0630a1e 0x1cc43e5818b0072 0x15c41af8341144e 0x1eb426d84f50ada)))))))) (q (q (q (q (q (q (w 0x543e384870802 0x624003818d031e 0xe607e84d3017a 0x14da07ec37d1995) (w 0x136400482f50a8e 0xbc57d8359052a 0x16f2017c4d30672 0x11fc34d86b90a4a)) (q (w 0xbc26d84d70356 0x734448820b136e 0x9ac27b84f30802 0x31407e8039017a) (w 0x16fc29b402f89a6 0x82c2c681cd01de 0xa5400489b70866 0x136c26c8c5306b2))) (q (q (w 0x9ac448833b0356 0x134c07e8039017a 0x314017837706e2 0x6342758a82817b) (w 0xbc1b880bd000e 0x134c06280fd0072 0xe600a87c6805f 0x12e205ec43308f5)) (q (w 0x3160d5800906b2 0x2aa077c6a10e99 0x12740af4189883a 0x5d4385418d8256) (w 0x5f4391418f82fa 0x7ce2c78792839b 0x3a158c16b0ea5 0x21aa167c5510742)))) (q (q (q (w 0x20ac19443a18b22 0x1f7a1e3c26b13a2 0x39416b44018b22 0x8c3a0440581be) (w 0x8c3f044398e7e 0x1044053446d8fbe 0x117426b447b8126 0x21b4312887c8973)) (q (w 0x13ae2c888048977 0x13c6436802310f9 0x2e7228bc18110c5 0x4ca1e8c3d307a2) (w 0x1f4455289bd0d0e 0x29a099c73d0e96 0x14e4399813315a6 0x293c10285b48267))) (q (q (w 0x15be2fa8a268a83 0x21a2058c0e30161 0x1d8c17e8ac9108a 0x19bc3c28175059a) (w 0x642fe80230036 0x126c34085c28ae3 0x21c42d484830bc6 0x8c00c86570ae2)) (q (w 0x1c22b8c5fd0036 0xa5c0d5829104de 0x170e00a8d6e8b7b 0x4411982130d7d) (w 0x1bf2109c00d000e 0xc942fb84a917da 0x60422787b902fa 0x82400a87c70e62))))) (q (q (q (q (w 0x44003800d0406 0x80e07f895c802b 0xe2104c4510071 0x164431243258986) (w 0xee01d8d76889f 0x11aa228c4a30f41 0x10cc310446b81d2 0xf8e25883e28987)) (q (w 0x1aca002c0050ea9 0xddc34e45e181ce 0x148e28385228c43 0x1b5a312c4ff1649) (w 0x134c28a465789fe 0xb1e1de82c68a2b 0x2ed21deccf3078d 0x140c44c43c789fe))) (q (q (w 0x166c227466f90ba 0x1a1e09e88b68d03 0x15e427a82350375 0x17dc2d785628d3b) (w 0x133624e84cc8ac7 0x13d200ac0151281 0x1a862c08967046a 0x49c359c00905ad)) (q (w 0x68c68146b98256 0xb1a36bc4d31a0e 0x19fc3328a450696 0x14143ef42c78abe) (w 0x2d841ce434b90ca 0x19fe5cb836d0aaa 0x136a385c2fd02a1 0xb2c14f475586a6)))) (q (q (q (w 0x1e8626989108597 0x1a14007837b01ad 0x1fc1cd40d789a6 0x1a162ca884e8737) (w 0x1a723d6c4a1022d 0x13cc0d581a30472 0x1a765ce8b9909a6 0x21923e3c427167d)) (q (w 0xa123e8c0230036 0x1d12142c86515f2 0x33c424e878b02d6 0x225c2fd83e50996) (w 0x17ec4b088750fa2 0x8c43287d1112e 0x225c2fd84d110ea 0x134241fc8750fa2))) (q (q (w 0x1cbc24f8cf112c2 0x20fc2fd8a5f0f7a 0x131c174845e8f7b 0xa36678849f051a) (w 0x1ef443282fd0dc5 0x160c297828c85d3 0x297c1748d3d0b96 0xa12146c83f0bf6)) (q (w 0xa3444b883f0b22 0x1fb400d87de850b 0xe541a38392851b 0x496257812485d3) (w 0x116443f84a30f25 0x269462a434797c6 0x1d3c1a380ff0cd2 0xe560b58792868f)))))) (q (q (q (q (w 0x24543c944598946 0x1ef618589c88dc7 0x1cba41fc1750ee1 0x28243a784590f9e) (w 0x1fb42d282c3100e 0x2264103806c9123 0x16cc357833515c6 0xe1c0418bc90682)) (q (w 0x104442e8ceb085e 0xb441fb841d0846 0x1c1c33386890992 0x1dc40b587930cd6) (w 0x2f8c0be872702ea 0xc2c448887f068e 0x16943a782c11042 0xb0c4038a090fda))) (q (q (w 0x22da036c7ed0b4a 0x1b6036808397e2 0x12fc07ac0f50b3d 0x1e4a036c06d040f) (w 0xd1e24484a91886 0x56416f8ad90151 0x107403f8bd302a2 0x5d467587270ee2)) (q (w 0x127425380c902fa 0x19c431787931b7a 0xc2c3a78c3b02d6 0x5660368347116e) (w 0x132420e817d0e4d 0x1e721a3c74f02b2 0x46de415982b2 0x18d43298ce10546)))) (q (q (q (w 0xe5c0ba868d0cd6 0x261a000c06301fe 0x564000834109a6 0x3074457850d04a2) (w 0x196c13c83471132 0x764423874f058a 0x6185829900da 0xd7455f80031b4d)) (q (w 0x143426989870682 0x7641a38c1d115e 0x18c21d83850532 0x1d3c036865b1132) (w 0x56400085a482b3 0xd1e28086ca8003 0x10bc67645b39132 0x20fa08ec11d088a))) (q (w 0xa64162811d01d2 0x21743a7806d03b2 0x603685b30002 0x1d3c07880f70dc5) (w 0x21fc57c883e823b 0xa64162874f0002 0x12fc07a806d03b2 0xc5a50106)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9298280533166182596663),(2,923324795566850181),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,140200551833772),(12,139103724535895),(13,139102516093015),(14,92368641335345),(16,1144014372185038888),(17,16979255381),(21,116561655931021),(22,15168348293),(23,15503646901),(26,633902377990552206066352316566),(27,8486511172590022500448),(28,1966243),(29,1080990365681393769),(30,7181353014),(31,98967322140813),(41,119861197578446),(46,7674561686727914750087),(47,9150485859658302169097),(54,1135044010395533352),(55,4169459615997910106153),(56,80273342496881),(59,109962438246537),(60,131953274978448),(65,1135044010395549820),(67,959367887847833733),(68,108313439240333),(75,115461566394155387459608638),(78,131402243891334),(79,1860056470931300383),(87,122060220833990),(88,959366236432547864),(89,8781690634858846077128),(90,16644276344),(92,66196400173633820154298420),(94,1139534965237276850),(97,1491011),(98,9335070434673412186245),(99,968373436358566035),(101,139104395993301),(102,64383085132133171704512652),(103,9335092931772841107481),(104,2292169806059954773563903186337800),(106,1148555357825917087),(107,1085494518420635783),(108,140204444541135),(109,2150098843603716459575852614696964),(110,9408924972110761820336),(119,16644292728),(121,1396149973036507155),(122,1135044003617439840),(125,2150098843603716468584700197396484),(126,1040455773166428295),(131,138549739823144),(139,122060220809351),(140,963857191810539654),(142,76170628638944184232239127),(143,123708950962321),(145,1148538315798208669),(146,9408825870374541697174),(150,1080973873006977129),(152,13577312605488242360361),(153,2676414768330435982481626837879052642881683480),(158,1860056470931300377),(160,7859123703056715194429),(162,828762948898177174),(167,1121523314164293729),(169,557121078272726585324201902213),(170,8227964015537009361036),(172,623997043733695996572836896823),(179,118211795648564),(182,207266465112086),(195,9150598490336890331256),(196,8301958167859664371848),(197,4464440867097980248089),(198,8302021208909404094606),(199,10470162457),(200,1135024216435089460),(201,549710363957796167558068674705),(204,8523251546600273862791),(205,4685981958111276490793),(214,810742502202318980),(220,76774980719650129266786446),(221,8781690634856698331304),(222,15503507527),(224,77380661380303426583543967),(227,9335052420825128099997),(230,131951059927065),(233,819750800968704134),(234,1035927981531660455),(235,1035923583082487942),(237,114362699776135),(243,1080990361453142057),(244,1040442027257700489),(245,138552693170260),(246,55315034761450421757214855),(249,138549069291550),(250,8781690634856899731607),(251,136349911810073),(252,1445725305213214745),(253,16980582625),(255,9445881515601102094555),(257,3210048754887929675801),(259,1135044010395533424),(260,15503483006),(261,102266259734690),(263,89464532510089730620424200),(265,140204712419449),(267,10604380185),(272,524943402037294886083166781524),(273,1062973768954347661),(276,1017913033534840980),(277,959370085394522259),(279,7342659925882862485639),(280,5071152112486908197570549644435590),(281,9334710100518767632471),(284,954878033323925636),(293,1842034377115516977),(307,1139503072754860057),(308,1278049),(312,1013428127752904905),(315,837769598330101906),(317,62871522110316105373458572),(318,12618144956902162227225),(321,9372026984761090752713),(322,1139537164662710374),(326,6198664521646495924264),(327,77380403053821106177958008),(334,1153060607122940001),(336,591805162583386717836973244550),(344,86871887806489),(346,69520245219352135872135336),(348,84632186827337429963423764),(355,1085494518890553545),(357,1396149423549374486),(358,140752589643935),(359,631421661876679606973020651655),(360,14295474323),(362,981889732597473426),(363,131951194325124),(364,118211795820692),(365,72543888064565304504762502),(368,9335034403677772824780),(370,8523413693780588937384),(371,123155906297881),(372,812186592599899355134134648836),(375,118211795853513),(379,1139514621251829917),(384,1153045214095073425),(392,1720444884026351671),(394,1080990362527146008),(397,1148522919883980959),(402,16980148387),(403,76774980719648479999344782),(404,9371774752393350267028),(405,123709957988497),(407,68010121088617062100770900),(409,7379269648765816537155),(410,99136086636478846428848196),(411,15237474523479364001817),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(417,127007083323527),(418,1148544913740849359),(419,572019281995685929),(420,138555109081141),(421,8486457129394494054484),(422,8707800064226833440901),(424,14698586260),(430,954875284611965060),(432,76171182090807096301387908),(434,9335169525961855860924),(435,140203907670151),(436,8892168410377017901201),(437,999917329072070818),(447,963883583378350214),(448,77077507502626044510847176),(449,1035950524204638342),(451,14698586308),(452,4685981958110806728735),(453,15033761832),(456,1040449724912943272),(458,138549069316121),(460,1148557009375387855),(461,7564070381167729320071),(463,8744644003431160627348),(464,131955623403632),(468,170434436251703),(469,119861063336142),(470,122060220833927),(471,15053020595190753755202),(473,923326993851793540),(475,932334193106534532),(477,986377388634980484),(478,828762948898046100),(479,123709756727446),(481,8191322731717166416004),(482,111225344864159681416372293),(483,34155954825249611298553864),(486,1139528367697477686),(488,15503827085),(490,127008022798471),(491,911223011752229737491532685329),(492,4685981958109129048105),(493,15235457220),(494,15237582624165011775561),(495,104465954168995),(496,14430150852),(497,1153061706769506511),(498,17181712591),(500,932341889620869256),(501,118211594543254),(503,68009604521225754697244822),(504,131406069620886),(505,9408924972110023606472),(508,1139533859148005463),(512,116559507824680),(513,9187334315103553486872),(514,1080963426908545158),(515,118211795386501),(530,123709957972113),(532,572023680109625406),(540,139102583947288),(542,1148557008301441183),(543,65894058146376852752597022),(547,117111143178387),(551,16643711061),(552,1013428127954034847),(553,16912769145),(554,86867257516055),(556,9298172445675748294681),(558,119861063303365),(561,572023680109305878),(564,1139511872942481555),(565,959353042293014580),(566,1139528367697362984),(567,1040451924875976851),(568,1004404982089474194),(569,954848891298807869),(571,7674638255618497020039),(572,1148541615004549144),(573,68009715098090362155139208),(574,76473302829218064208658588),(575,968354193227153521),(576,2150173130585465956269840052797468),(577,1148557008704381135),(578,65894242622850079749456006),(579,1933475),(582,124809201172684),(583,76775645023140106882039943),(587,8191322758109539254407),(604,1062973771504853198),(605,136353804877944),(608,14295834787),(609,123709756727431),(614,1153045214363517087),(615,1720444884228038711),(622,1035942826683719814),(627,4685968447862754230310),(628,138003609215111),(629,136351522136116),(630,38387564205356127059755070),(631,1121523314164293758),(632,1139547059529613432),(648,11602063196714858899717746501376146798093822967849),(650,9187559539626619551910),(651,123159530078233),(652,4685936918815998140441),(653,210015244632123),(655,959367887847710748),(656,815249950523097250),(657,99135717629532080812924953),(666,1139527816062607517),(667,1135039063399170220),(670,38387564205347329960124464),(671,136892821962776),(672,76776087835077566113988807),(673,231451358846998),(679,1040455772629491847),(684,572017629976780822),(685,1080995317645164718),(686,1144046262788145326),(688,3800421132487614603286),(689,1148550411634614491),(690,9372026980363782439110),(695,1148554809278128309),(696,76473450461724040405639193),(698,1819512527667970077),(699,6936754980772325261457),(730,1144052860663316666),(734,6936804533561963102321),(736,7859195769997474447492),(737,2072739),(738,1153060609002537147),(739,1013432526135009490),(743,139103388934313),(746,9445881505703953555615),(747,123156576927769),(749,1157563659545469103),(750,1157563659545428159),(752,7859051652060552429701),(772,1463706163987136516),(773,138550545711189),(774,69822771813145524778877060),(775,1787965337157812228),(776,549700692219197857197899096214),(777,549710364806472495737670254724),(778,1823994134176776196),(779,1080990367828877417),(780,16644276349),(781,139649050722388),(782,1013428127752904839),(783,34155733401264832295256072),(784,1040455773166649551),(785,227057674412070),(786,13208440776058034905161),(787,810733704968315012),(788,117112082702493),(789,65894242622850078675615876),(790,136353669906519),(792,136901278269492),(793,1080990367828746281),(794,3547417),(795,64381867651527906635710611),(796,1135039062661013700),(797,16912424984),(799,140204444491935),(801,206716306792489),(802,1080990367829262441),(803,9371959419221404950654),(805,1040401339421220919),(806,3449129),(807,77380587593336481553752226),(809,3547433),(810,8228216247906159075487),(811,15237582624166085582921),(812,15495837029652341907482),(813,3800421132487614603289),(814,140754603188397),(815,828762948898234525),(816,2548009),(817,77380587633857332053131348),(818,132506655056079),(821,3547447),(822,628933990896997336276363714585),(823,9298194951023394496617),(827,3547457),(828,139654687866933),(829,959377233629479044),(830,3252549),(831,5152348606011160997626634615423073),(832,8120885333),(834,116561655341128),(835,124830962956175188397842457),(837,120410952949910),(839,14942340130748496445506),(840,139104932053016),(841,14610298737421724516418),(842,1144000075715584025),(843,756685010740740136),(844,900800198816596040),(845,954843394345042004),(846,72846562344937013403631797),(847,77078171661973341225738360),(848,77078282337941328869294242),(849,8523413684433464918167),(850,14227513368),(851,101167352012950),(853,1040455223410835663),(854,4685981958111478079561),(855,1134987379439861884),(856,89464975092337560468619289),(857,8855419053362740609158),(858,1143994578694602878),(859,8892253978219175354504),(860,72543150154257864512987270),(861,14228103192),(862,14295670931),(863,963850593599782998),(864,3383655),(865,98966515908633),(866,3449191),(867,3481959),(869,4685981958661636284457),(870,819735405523927094),(871,37480722203628425615786028),(872,136905171460222),(873,140754602959007),(874,1035908187637710950),(875,8523350635138126258308),(878,3481969),(879,1153054010859307215),(880,9335070431924297564328),(882,80273342496792),(884,3449209),(885,132506319429833),(889,1008886589873487968),(890,810728206269186100),(892,1116972980930379896),(893,314470926191642825358326612016),(894,657604719426961424),(895,1130507972356915350),(897,93701049215042998831079465),(898,9150598493085333971064),(901,1139510222064353420),(902,1153061709319749794),(903,8191322759755786788996),(904,1040432131183337622),(907,1139543211976859805),(908,117659824758836),(909,123157516566553),(919,122060220833954),(924,14295867540),(925,4169450589554852831249),(931,4685981958108994789424),(932,8302016732799110881332),(938,124258304163973),(939,92369446043673),(942,12101960436988187844616),(943,8523395679379462021252),(949,123709957939345),(954,314470926191642825358326612009),(959,69521425950599287018160262),(960,711649014467035166),(966,819754096751271988),(971,1148554810352263394),(973,98965710602265),(974,15101313105),(975,572010484828921881),(976,127008023060646),(977,14430150857),(978,1117012568181407864),(979,1040449725718257799),(980,1148557009375445154),(981,76473782286916550269329565),(982,1148541614467727495),(983,139103388999853),(985,9335174030109628235964),(987,138554573168781),(989,1121500773102297223),(990,4685936913317500477462),(991,76473819441644812828483746),(992,127007888580741),(993,1153054011731747021),(994,8191340761509711290510),(995,8892344049661161619596),(996,1153060607123431581),(998,1035937876733272169),(1000,1139537157682937943),(1004,4685909891718998056985),(1005,1148541615004549255),(1011,1661884893657489481),(1018,8191286718314182787217),(1024,572008833883758614),(1029,122060489285782),(1030,1135039063399170237),(1036,8892371094902989766861),(1037,8523364153085511901331),(1042,8191322758108935544991),(1043,8301967182756440096913),(1044,631424986754742959875395149978),(1045,77075810226508334890238102),(1046,950367285595668612),(1047,1144046262788145343),(1049,8855473082259450224692),(1050,136901277950004),(1051,139103724478633),(1052,8523395679382683246727),(1053,1040455772226904199),(1054,138555109113941),(1055,138548935098393),(1056,455617249381100916695742120071),(1058,1153060609002676412),(1060,532369834232725859626782916743),(1061,139104395993276),(1062,210022760964158),(1067,136353669947512),(1076,981901280825409620),(1083,16644735101),(1084,981902380337037398),(1091,572008835561480217),(1097,4685981958111276752969),(1098,138552828133462),(1102,1135043455338201220),(1103,136350045741086),(1107,810742502202318997),(1109,959367336615452819),(1116,1540287703718486089),(1117,828761848849604741),(1118,855785096552554646),(1119,6936804533563372576901),(1120,1720444882952577055),(1121,6789226077373397647508),(1122,1148536116574019782),(1127,1720444883153903647),(1128,130857387319462),(1129,1720444884228038718),(1131,1153061708313116883),(1132,140754468946161),(1134,8043492071200085131404),(1135,140204713017569),(1137,89464347903039054343880729),(1138,16846069908),(1139,16644833400),(1140,959370085260206213),(1141,3383679),(1143,572008835561537558),(1144,69824827285535),(1145,959382182841196677),(1147,140204713124076),(1149,1067469668241768532),(1150,16711590057),(1152,1148557009174143198),(1154,17114833145),(1156,9408668240540568117398),(1157,139104396001476),(1158,139104396042404),(1165,999917328266420359),(1168,140204712927420),(1172,77075699505508196780597405),(1173,262470492037476332793191841836),(1174,1153054011731607725),(1175,631407152995754114171500994708),(1176,14430150804),(1177,1153060609606459549),(1178,112713432350856),(1179,105015844151461),(1180,9187519004481194483847),(1184,1148522920622260386),(1185,140204713124024),(1186,140754199945385),(1188,1153060609002946768),(1190,1139532766213980314),(1191,1153061707440586911),(1192,8892267487367984693388),(1193,117112082866324),(1194,1121498015665127448),(1195,16911867928),(1199,10469777432),(1201,124259109773476),(1203,1148555905367113890),(1205,1294433),(1206,3449161),(1207,1153061709319880926),(1208,10921215642752396894246),(1209,136901412946088),(1210,136901412945961),(1211,38387195238940657974698025),(1212,3449175),(1213,1085481323140251784),(1214,1441214007326769193),(1216,210560637919270),(1218,1148550411231936657),(1219,1135039062660972740),(1220,1139514621721690274),(1222,1860034478551121945),(1223,828762948898160788),(1225,16912130072),(1226,16913170456),(1228,139103389196489),(1229,8855455092055700259016),(1230,139103389196452),(1231,7674768858908179153032),(1232,314470925933248783541657018376),(1233,1126024165750956215),(1234,3514711),(1235,2810167),(1236,3514697),(1240,1121498017745518616),(1242,257515709381291302889053274120),(1243,1017933926738911410),(1244,846777897297813668),(1247,1121496924677243028),(1248,139104396001444),(1250,851279847053607069),(1251,1157562001888608368),(1252,3800421132488084480022),(1254,549700692145365843257385468049),(1255,900812295524917382),(1256,828761849185280148),(1257,16980582641),(1258,846777897163571333),(1259,1121499673590669476),(1261,1121500773102297238),(1262,139103388934308),(1263,89464679944432381115809817),(1264,16711606453),(1266,123709488234655),(1267,1396163716931960863),(1268,1153061709319880894),(1270,122060220833942),(1271,124259109470341),(1272,227059285286982),(1273,138550679355445),(1275,7674638263315883761806),(1276,14295400581),(1277,1126024165952250003),(1281,1148548761762881695),(1284,138552693194805),(1285,116560446799925),(1286,117661971955765),(1287,986391683158745236),(1288,9445872477612233072813),(1290,116560447381558),(1291,116560313163828),(1292,76169374120719644240347284),(1294,1720444883154165815),(1295,99136086640974748803276808),(1296,123159530176565),(1297,1157565308677652533),(1298,7674638264415529607304),(1302,139654889193557),(1303,123159530414176),(1305,118211795779732),(1306,60150848751903525773131908),(1307,136905372737720),(1308,9372026958370261237918),(1309,15503769766),(1310,117658348609669),(1311,846771848238760081),(1312,631419243840446821342454792354),(1315,1040449724912951443),(1316,900799093062967305),(1317,13577375657532561621039),(1318,896317493198864519),(1319,1144046262788087982),(1321,130857387352239),(1323,15200626083974682902576),(1326,1153054010859249871),(1327,140752589643991),(1328,9372081014208897974367),(1329,71937838568131166416920721),(1331,8523224525002509770911),(1332,4464580488032411901977),(1335,846777897163235461),(1336,76470978332271153245298836),(1339,16913170553),(1341,127008760733831),(1342,1022420481855627428),(1347,8523224525002509566087),(1350,9150431836806961201300),(1351,828761849185075333),(1353,828762948898250902),(1355,1040445876621869191),(1356,111225861386506744800010288),(1359,77075810226509984157679766),(1360,69824827088918),(1361,1080961229026295973),(1364,792725353370058887),(1365,116558702747783),(1367,15973802182),(1371,6862963503626974257287),(1372,16711606441),(1373,13577880060690827116592),(1375,257517825001475639486164705288),(1376,1080995317645164735),(1377,64079746868077093224218708),(1379,138003139313814),(1380,1139543211977072799),(1383,1139531116677685405),(1384,140752589496465),(1387,8191210140077483237511),(1389,7674777890300112208007),(1390,117112082702469),(1395,14295908373),(1398,1148557008301383839),(1399,1139542110049312935),(1400,136351858475049),(1402,1071983720075550921),(1404,118211795656861),(1405,108312969494662),(1406,99135754568056224505602065),(1411,968391031027835037),(1412,8892262985418564313228),(1413,140204713058492),(1417,12618036865012607426579),(1419,9335115446478148223133),(1420,227053312335894),(1421,210022760964190),(1422,122060219670551),(1423,628946084029563755577671598248),(1424,74959267587872811111186552),(1427,170432825581590),(1428,207262103035942),(1431,17114800369),(1434,8855446076609772716231),(1436,1130504673687797908),(1437,1040449725516660871),(1438,959366236432547868),(1441,571990141716267030),(1442,7859209291242790887558),(1443,968391031363379333),(1444,8523413684433464918150),(1445,114362699792517),(1446,116558836768798),(1448,8523395679379461947524),(1449,923341288241266833),(1450,1153061709319905485),(1451,7674638264415529607308),(1452,8892267488468435869836),(1453,64382089111547529435299997),(1455,950362887616233620),(1456,1144046262788169902),(1457,170427993546777),(1458,17047486590),(1460,936845489248256133),(1464,1148554810150936802),(1465,1076486768202145926),(1466,1144052860663316671),(1470,139104932864184),(1471,140204444491960),(1473,314470925933311835585707646984),(1476,7342560826347343609896),(1477,11474446833129337110590),(1478,10330568524683177787400),(1479,76473782322950296365711519),(1481,132506319233197),(1483,1121527164602957921),(1484,15839584420),(1486,15839584452),(1487,6457112614357020278920),(1489,118211795796118),(1490,14295834772),(1491,4685981958661636341798),(1493,136905171460193),(1494,14295908553),(1495,314470925933311835585707712529),(1496,227054990180374),(1497,1035925232349929606),(1499,828761849185149061),(1500,968391031162069127),(1501,130857387614409),(1502,1540278906014588953),(1503,137454457340082),(1504,9408663734191356371094),(1507,77380661420845722727334094),(1508,14295908485),(1509,631422264494694302494345109649),(1510,1612420065218322502),(1512,120410818699412),(1513,923324245609709713),(1516,139104932864222),(1517,9297983259302731743356),(1519,117111478526085),(1521,1396185709312139289),(1524,15503753380),(1525,1148541614736162970),(1526,1153054010859307153),(1527,1139543211977195665),(1528,17114800353),(1531,8301967182757513912470),(1533,9445881521099398504670),(1538,9445881514501254799550),(1539,9445881516150522241214),(1540,1144046262788145329),(1543,16643981409),(1544,13577312605488242302993),(1545,9445881514501254660255),(1546,1040449724913057928),(1547,1697904892972556313),(1549,1062973768954380456),(1550,16712081633),(1551,127007888842916),(1552,170982581846071),(1553,139104999809212),(1555,210015244632119),(1557,1153045213557809297),(1559,206716307120201),(1560,119860593524760),(1562,1013429776953188487),(1563,1080990362527146057),(1564,77380661434355418943291554),(1566,9445872513896787853474),(1570,1540287703248609302),(1571,1400681610680434729),(1572,1945624865596563518),(1574,7859258840735571787910),(1575,9482775003198496850098),(1576,9408965504507206557855),(1577,1017930077441392789),(1579,855784546662424726),(1581,1153054010859307213),(1582,122060220211335),(1585,1013429776952729733),(1586,140203236188335),(1590,111225344864159682557190192),(1591,1008926177124515936),(1594,122060220588179),(1597,846777347407683748),(1598,1040455773166313607),(1599,77078245444448234050519202),(1600,8264965591174996852832),(1601,140203907670182),(1603,130857387704455),(1604,631425591512845717163984273598),(1607,138553498271829),(1609,89464975227449398050234376),(1611,1819524075560099884),(1613,14295474309),(1616,14430150789),(1620,1860056472676524094),(1621,89464347903039054343864345),(1622,4686017987458655248425),(1623,631418941572030871145016451222),(1624,9335178533710127866013),(1625,440756830163169145189180882972),(1626,1148550411231420561),(1631,4649138005708648972312),(1634,1139543211977023664),(1635,6004316231097827095129925926305796),(1640,59847953106111429574983815),(1643,1035923583082487951),(1648,1396163717401862163),(1652,981897982156128310),(1656,1035947774888738918),(1658,981897982156013608),(1660,59243416400319521383055493),(1661,1819512527668027438),(1662,756690507694317608),(1667,127006747828393),(1668,1085469776657326242),(1669,76470978287233507569860753),(1672,860288145685758111),(1674,981897982155915292),(1675,9445872513896116764834),(1676,815233455163146264),(1678,76170628652454438862200956),(1685,8302039248048468779060),(1687,9298240007364928577684),(1689,9150409306713055330424),(1690,9372026980363782176934),(1692,1121528813467394217),(1693,75566202455965444049256580),(1698,8818584112558756847766),(1700,6752310067929776644246),(1702,140753663434957),(1703,111225861422538290866479152),(1705,139104395993252),(1708,38387564200843729929641992),(1709,9445872513895646904477),(1713,124258304303237),(1725,127005875380399),(1732,8892267488468435869832),(1735,123155772080153),(1736,810742502202318983),(1737,1062973768954421416),(1741,1153060604506030237),(1748,123157382332441),(1750,591805162583386717836973244549),(1752,626465972009548977187404972164),(1755,1139523419156750481),(1757,11275083816),(1758,84628017435285879810891796),(1760,139648446742553),(1761,126458870415385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601695 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc42c3845908bd 0x1d3c03681d905ca 0x2fc0b142e58532 0x24412186af02ca) (w 0x13dc28a84f506ea 0x1a8c6a2424389a6 0xd7c2b284f308b3 0x358c12181af0406)) (q (w 0x1d3c03681d909a6 0x1e4c39384890532 0x3fc478817d11de 0x169417282c510fe) (w 0x173418583471132 0x157c14c874f03b2 0x20e103808300da 0x1d7c5f481ab0589))) (q (q (w 0x6d45d342038b4a 0xe4c1a082031132 0x1e4c251846506be 0x7643e780f101ee) (w 0x143418580630532 0x26a4036874f040e 0x56443f8bf1116e 0x4437808310ba)) (q (w 0x277c33082a28487 0x80c3ae8a3a85cb 0xb940d781b51132 0x90c0b587930946) (w 0x26a410382510a1a 0x18c14c81d90f9e 0x21fc5f888b70616 0x21bc041885d02b2)))) (q (q (q (w 0x80e036874f0002 0x18c408e840516bd 0x185406d8cfb0596 0x1d7c3b88003002e) (w 0x1e4c0ba82df0946 0x6cc0d881950422 0x277c655816b0662 0x307445782510a1a)) (q (w 0x19d43e78847114a 0x80c33480f30ca2 0x21fc5f888b70616 0x21bc041885d02b2) (w 0x1c0c3a7806d0002 0x22dc18582030cd2 0xe52000c06d17e2 0x20843a7808388a2))) (q (q (w 0x19244ef40db8002 0x3ce15b81af0cae 0x21fc4498a6117b6 0x22dc043889901b6) (w 0x15bc15f826b005e 0x2084128885d0e9e 0x3ca06dc06d0002 0x2b5c39340f384a2)) (q (w 0xd8c44989a10912 0x14dc1aa84da823b 0x14540fe8c1b035a 0xa9c357811d1132) (w 0x7642c48273054a 0x1b4128855f00c6 0x2f6c3a7885d01b6 0x36e00088210b4a))))) (q (q (q (q (w 0x47638881d10a29 0x132432b83f714ad 0x226429d88930912 0x20fc45586af023a) (w 0x944286855f01b6 0x2f6c3a7885d00da 0x22da06dc0011042 0x20fa06dc0db0c7e)) (q (w 0x36e3a780db1936 0xe520acc60905d1 0x21fa06dc74f01b6 0x20843a780db0106) (w 0x347402e40838002 0x36e2518c5d06f2 0x36c3578c630991 0x119463a819300fa))) (q (q (w 0x1e4c08984a3077e 0x1f3c0be816b0e4e 0x20fc00088210e9e 0xafc1de40db8e9e) (w 0x21bc135860a8367 0x80e00088210106 0xaac413837f0ac9 0x1694388811d0a2a)) (q (w 0xafc318411d89a6 0x47444c80f30b32 0x157c42e806d116e 0x20c43780db10fe) (w 0x4410817d0e4e 0xe545f882030e9e 0x5ac3a740db8e9e 0x9ac5db883e81e7)))) (q (q (q (w 0x1e4c5ed860b057e 0x20c43780db01e6 0x3d400088210e9e 0x140454c4083897e) (w 0x110c5ef882c81b7 0x1b40ec834f107e 0x282404182790e9e 0x1b44f0863080db)) (q (w 0x2eb2000c0011042 0x161c5a4406d885e 0x3d6000883c81e7 0x223408ec1810e9d) (w 0xc1b040f581ea 0x134c2b28b490762 0x81e36c81308407 0x8462d7812b1051))) (q (q (w 0x90e2d784af0bcd 0xa964a98c4d114d 0x1cd2155c59501e9 0x2f7c33d42cb82ea) (w 0xb2c4028ab90eb2 0x6640e888d08597 0x5040a686f502b6 0x12a43bd414185be)) (q (w 0x1ffa0adc16b0996 0x2e4027804d1476 0x10ec2648749031a 0xd443a440b9811a) (w 0x2e605c84c908d6 0x202405c8489110d 0x1d6441a87f90c7e 0x5ac0ba87150ef6)))))) (q (q (q (q (q (w 0x1fc40c087fd02fa 0xb961ab844a8333 0xcc21abc46b0dea 0x302444987ff0282) (w 0xe6c05487f70492 0x1c1c33b8357011a 0x202420e807f0ba6 0x157c31f8d2b094e)) (q (w 0xb4424481990c62 0x12f42fa84d08283 0x6661d883b5083a 0x12243ed88ef1011) (w 0x5040cc877b01f2 0x1ec0664199889a 0x66423586f5088a 0x3363cd82d10282))) (q (q (w 0x5ac38a80b90ef5 0x2e636180cd02fa 0x65451d875d17d1 0x19340f08cab035e) (w 0x1fe2066c06312da 0x1cd405c8141906a 0x6663c688088173 0xd5e05c8bf11572)) (q (w 0x166c1658bf10331 0x364c111827a8333 0x147438a83f709b2 0x9442b38c110ad2) (w 0x224a111c7d50a1a 0x1fcc1b1853d0a22 0xd5c3ea850104a2 0x2e4183830d0c62)))) (q (q (q (w 0x1fdc0cc8a1684f7 0x18c42af883304f6 0x56a13dc7ff0172 0x1cd413d88090bea) (w 0xdfc1d883ee82b7 0x2abc27a81d1055e 0x5d43ac82230a72 0xe1428680cd0db6)) (q (w 0x1f5426982510e6a 0x1fdc0cc814083a3 0x2024187877b03a2 0xc144ba85a517e2) (w 0xd5c3ea815b089a 0x9841b440b98172 0x2e460e88028283 0x1fec0b38a168173))) (q (q (w 0x1cd46d486310172 0x4c406686da8173 0x9441fe8bab0a72 0x1f44a8415b8a1a) (w 0x74621384c88333 0x88e10589671345 0x1c6213dc0b909d5 0x1fe405c880502ce)) (q (w 0x1fc05440b984f6 0x9ee25484c882cf 0x2522165c98d0dcd 0x126c26543078bfa) (w 0x130c30e800e861b 0xda62698b9286af 0xdf424786a308cd 0x134c01c842d05b6))))) (q (q (q (q (w 0x58c0a18b5886f3 0x3d443741438122 0x39c07082d68727 0x6c011886a81c3) (w 0xfbe255880a872b 0xb5a1b7c36f0739 0x1d02235c115021a 0x21c2257c73f0d02)) (q (w 0x16443b144bd8b22 0x14462c8886489d7 0x21d22c4c59110c5 0xfe443945b38fa2) (w 0x18264f980b887f3 0x27ca305c5970171 0xb0c05c84d30b9e 0xd5429b45cf8b4a))) (q (q (w 0x18762698be909b2 0x1694318c2c30c15 0x12e2330c8210ca3 0x1c423782d108fa) (w 0x198400c881318fa 0x79451d84f507da 0x20742d282c309a6 0x2ec2c6446f8f82)) (q (w 0x31f4216893100e2 0x18742dd80191026 0x134c3e0846f09b2 0x173c2d282c30b3e) (w 0xb0c05c8a0b103a 0x17e44f940bb8b4a 0x167c16180b90176 0x285441040bb8b4a)))) (q (q (q (w 0xd3c145844a88df 0xc9a23ec5a5183e 0x153c04c84a70d46 0x1b342178ce906f6) (w 0x1ce464d82d1088a 0x5d43be875b01d2 0x56c40a85f502d6 0x9e44aa859f09a6)) (q (w 0x203c05d87d70b4a 0x182440e846f08fa 0x2642ff871a8133 0x1694304827912aa) (w 0x56c4d840998b3e 0x10ec1e68391101e 0x17e440e80bb0fae 0x167c2d285fb102a))) (q (q (w 0xe1c67443278132 0x134c1a789990cfe 0x17ec40a89050bf2 0xc9c408859f0132) (w 0x203c0ad8736864f 0x17ec40e8815064e 0x2ec3eb80990bf2 0x1efc46c40998b3e)) (q (w 0x166405c40bb906e 0x13640d58c1a864f 0xec44c3853706ba 0x13cc0fe81cf06fe) (w 0x153e26981bb09ea 0x173e08e802f0c15 0xb2304c15b0fc1 0x10dc5df466189a6))))))) (q (q (q (q (q (q (w 0x199e29b8c1a886f 0x1d540128c151419 0x134c2e7801906a6 0x28321a9c02f0172) (w 0x291c01780b90032 0x20ec2e7835305ae 0xabc1f8435389a6 0x2e5c27b85650ceb)) (q (w 0x25aa33dc4d30b4a 0x2405e82a90d16 0x7f460d852f1b62 0x2e5c33d8377149e) (w 0xbc55c85cf09a6 0x56c428467b8b4a 0x19ea33fc46d0872 0xd4c55c867f120a))) (q (q (w 0xd4e01785cf0032 0xd4c435802f064d 0x182442843538132 0x2ae437046099572) (w 0x27ec01682d68cf7 0x15740fe8c1b0b76 0x167c07e842d0c42 0x19fe269802f1572)) (q (w 0x643a0860910f5 0x19fa304c02f0b9e 0xd4c33d8609120a 0x173c2698b97005e) (w 0x2642e789d30132 0x9cc21a8bbe86a7 0x9ce26980fd15f6 0x167c30185970105)))) (q (q (q (w 0x6b40128c150172 0x2fa40178b9d044a 0x173e2fd8a5e8107 0x29c304c17d0e3d) (w 0x9142e787431336 0x268c1058d7b14a6 0x14bc00485ab0866 0x305401f803909a6)) (q (w 0x2e7411281ad004a 0xfe1bb8be9005e 0x13bc2c5845b0575 0x173463282231282) (w 0xe4269803f0106 0xfe5ce8be9044a 0x16942ef82af08c9 0x134c27984f70b3e))) (q (q (w 0x159433a85a48107 0xfc27b84f30106 0x7f4333403f89a6 0x2462780bd149e) (w 0xabc51d837708b6 0x134c2cf85a50552 0x16940fa846b005e 0xfc269846b06b2)) (q (w 0x2f41df86028107 0x2f61ac8008814f 0x17ec3a180ad0c11 0x364c60d82010b6a) (w 0x8e421a83cf0b1a 0x2f416b835d00ea 0xa9c053845d0056 0xbc07e859f0b4a))))) (q (q (q (q (w 0x13d457a8083007e 0x134c279837716e2 0x2b1c2ec8a4e814f 0x136460d827303fa) (w 0x3f62cf802f09a6 0x1d0c637868b05cd 0x15940fe8a4e83eb 0x7d42fd8bf10cce)) (q (w 0x167c1f880fd079e 0x134c01f8083014e 0xfe04c8353005e 0xbc2fd860b0001) (w 0x6430140838b3e 0xbc2cf808310e6 0x167c01780b91446 0x642fd88728107))) (q (q (w 0x3f6000888c814f 0x21ca0fac73b0e3d 0xfc04142018046 0x3f201fc09906a6) (w 0xfc4e980838b2e 0xd4c04c802f0172 0x201fc0991572 0x1c204cc5fb0b2e)) (q (w 0x11fa111c8e90456 0xb0c23482fd117e 0x2f7c16880708457 0x9ce20e84d08473) (w 0x1aac23285870d45 0xb12153c377093e 0x8c15542a984f2 0xd660888b3a86a7)))) (q (q (q (w 0x1d92219c5950fbd 0x542234c7630046 0x394561447f938a 0x16544e344ef8ec6) (w 0x15cc5b044f78abe 0x9040228573874a 0xfc14c8a3b1692 0xd4c440460989a6)) (q (w 0x19d60fd8a2c8ccf 0x19ee447815b1161 0x15244e287b31459 0x217c21d87d30cf6) (w 0x166405c87510da2 0xf54115467b8cea 0x251433388b10c06 0x19ec3f785990172))) (q (q (w 0x2e44a284f70cea 0x1a5433d87ef0b32 0x8ae3a88675111e 0x1e840f481c30ae5) (w 0x1b442cf85a50722 0xa64333822b06e2 0x38c14a422b807e 0x186c60f44f784de)) (q (w 0x13222b9c22b10e2 0xd7c3948647163e 0x1d440318abf02fa 0x11144408587085e) (w 0x143401f82991262 0x23f43f7857310be 0x8ac4388c1d1162 0x3a46e087508ae7)))))) (q (q (q (q (q (w 0x21c45b283410ae6 0x126422e45738456 0x15cc33c80b88c8f 0x15cc30d8be88ae7) (w 0xb94004422b8456 0x186e4e9874e8ae7 0x39c03846318c62 0xd64134893105a2)) (q (w 0x1d0421681710e5a 0x1d7a038c73f0032 0x1c44ab4667896a 0xb0c05c86310e96) (w 0x167c2fd80828c63 0xb0c05c86310e86 0x9d45df46318b4a 0x23f419342758b5a))) (q (q (w 0x80443143278c62 0x6bc4b8861c8403 0x14e40dd84f503fa 0x19cc475864d0ba2) (w 0xfc26982990ce2 0x224247832a8b5b 0x162c22e822906f6 0x54422582db17a2)) (q (w 0x3a4168814b088a 0xcc416f82f10e56 0xc2c39e850d0b5a 0x2fc4162822b08fa) (w 0x7ec3a784d30b4a 0xa6460e874b04a2 0xc9c3998731007e 0x6ec52786088113)))) (q (q (q (w 0x167c269803f0532 0x1d0c04489948b5b 0x6ea044c74303f6 0x30122e8c1fd0aba) (w 0x165407e46318aa2 0x21cc43180230ce3 0x7600e83308ce7 0xfc14c827912e5)) (q (w 0x48c6184675864e 0x2fa426c853306ba 0x15442a989290352 0x1cb44758a1d0456) (w 0x5ec0b886d90e56 0xa842868c6d0006 0xfc14c87310e7a 0xc9c39982510e82))) (q (q (w 0x2245d5853909a6 0x1aea150c6750172 0x19d405c82a108fa 0x1e5c325822a8543) (w 0x1d04150874b09a6 0x313a150c089007e 0x2a5a290c5530a42 0x1984333453394f6)) (q (w 0xfc14c86bb06f2 0x31c1508731064e 0x182c150808904d2 0xde604481710e5a) (w 0x26dc61888190d75 0x2e4c2a4820b04da 0x134c5d586650172 0xa8404487310b2e))))) (q (q (q (q (w 0x345c16242a186f2 0x16a42f689430aa6 0xfc14c874f1756 0xa843988089064e) (w 0x34402a813286f3 0x9141af83410a1a 0x2e7439e899b032a 0x26741e8855d0aca)) (q (w 0x12fc1d8852f1332 0x9440448bab09a6 0x1d3c2cf85f90e96 0x34619387330542) (w 0x10bc5df82810b91 0xe441ae41338b56 0xc9c01f82990872 0x2c5a140c2a10e9e))) (q (q (w 0x4cc61882690aaa 0xa0421d80710f5e 0x1d3c39884d50062 0x2245d584d30542) (w 0x1c61f684588063 0x134c193803f0532 0x1f12140c0891756 0x143437d82690912)) (q (w 0x10e21e8c25107fa 0xf4439e839112c6 0x30c42ae882f048a 0xc2c14c80310502) (w 0x1d2c0b8872d09a6 0xa843a7859f0bf2 0xfc193822b0e66 0x3440448bab0a72)))) (q (q (q (w 0x10e421782a48063 0xf4439e83910686 0x15742b2882f048a 0xc2c39882990772) (w 0x1d2c0b8872d09a6 0xc9c11587330bf2 0x2245d58539007e 0x2e74298859f17d2)) (q (w 0xc6150874f0062 0x34401880711861 0x134c5d581710e5a 0xde419380890532) (w 0x73c5204031807e 0x2262f6870c80e3 0x23f401f82990721 0x16ac137843681a3))) (q (q (w 0xd0c2aa82e105ae 0x2eac6b185ad1332 0x24144e988fd09a6 0x167c2fd80d10402) (w 0x2441918162848b 0x24a44e285768503 0xa0606f81270502 0x2aba150c1810061)) (q (w 0x91444a42a58c12 0xd0e0b58b4c864f 0x49c20a834d0765 0x52c3db83430d72) (w 0x7e44be82df02a2 0xe41b68375080a 0xc401f82a50616 0x8ac193839311fa)))))))) (q (q (q (q (q (q (q (w 0x2e4122859f0c06 0x2d0c2ca847283f3 0x9141c9825103f2 0xc405c832701fe) (w 0x1c8a0fcc22b007e 0x23bc0be84890ed6 0xc9c07f830b03f2 0x180c115803f0062)) (q (w 0x10cc05c82450b3e 0x2e4122839311fa 0x7e42ff8a2e83f3 0xa8412283930b3e) (w 0x17d451741f98172 0x167c1c982a103f2 0x2e406880b9048a 0x1212068c0b908fa))) (q (q (w 0x7e620a8409186a 0x1fb2122c0090c55 0xd4400742a599fa 0x13d42b68486864f) (w 0xb5c19d814f0b3e 0x27e20a7c6f3067e 0x53e35e814f01d6 0xfc14c80f315b9)) (q (w 0x53c306814f11fa 0x1af447e803f0532 0xbe4179807081e7 0x180a038c00d138a) (w 0x2efc26c85bb0ada 0x111413f828b189e 0x53e26985a50b3e 0x35e2a3845d01ad)))) (q (q (q (w 0x9fe2c58441073d 0xd0e225828b17d1 0x180c17a827f0b91 0xd5411482cf0416) (w 0x10bc06b83430882 0x73c0a785830b16 0x167c2698aaf1476 0x35e079800d0b4a)) (q (w 0x10bc2d2845d0685 0x73e07980d706f6 0x73c269814f09e9 0x35e07980d700a2) (w 0x7f4222828b0c39 0x14422e8515085e 0x1af426982db06f6 0x16941a18c1d0072))) (q (q (w 0x5d43b2405183f6 0x123c1f384c881e7 0x2fc40288565155e 0xe435e84d305b6) (w 0x732028c0d7183a 0xc2c3838677003a 0x9445a1401d984e 0x14602880b881af)) (q (w 0x2ac052821d0115 0x53e00786b28117 0x53a0e6ca2f01f9 0x297c180814f8026) (w 0x36b41b041cf84e6 0x1f7a10ec4d30a9e 0xe4a114c46d0556 0xb3e02882ab8b2a))))) (q (q (q (q (w 0xc4167815b10c5 0x2e447e80510452 0x21ac1a9887a859f 0xe4c3428051059e) (w 0x2142167c0d100a2 0x56c43d43018f3e 0x56c43543438062 0x8ac18083430046)) (q (w 0xc41678201120a 0x3440288229007e 0x1c720adc0b911fa 0x5f410e8489084a) (w 0xa640188861110e 0x7ec47e80d1007e 0x56c5f8822b00a2 0x7ec15542018172))) (q (q (w 0x56e0ad820100a2 0x2fa2100c6a308c9 0x2d4405ec1ab017a 0x1a1442e421d87de) (w 0x87606c821c8453 0x6043f181f51111 0x87c1a08027015a 0x2fa41e1851d0f6e)) (q (w 0x313c0d4826f09b2 0x8741be845b0a42 0x2dc44cd85df0402 0xc401c85f501b2) (w 0x167c01f829911fa 0x6ea06cc4d30452 0x10d45df85db0a82 0x2f416b861304de)))) (q (q (q (w 0xa9c2cf8039077e 0x24e447e803f0532 0x8140dd41f589a6 0xed45df85410b6a) (w 0x134c16b836104de 0x6ee01f82990406 0x13641da85d10a6d 0x116c0dd81ab017a)) (q (w 0x80c153893903ea 0xa6426980d90c06 0x2f62cf88fd007e 0x1ae40a4807b0855) (w 0x2f40ad40d98006 0x2f605c80d100a2 0xc40ddc18110a5 0xddc06282d683eb))) (q (q (w 0x21342698aaf190e 0x5d43b380c7159e 0x334380816b0f12 0xa84444850d04a2) (w 0x17ec0fa815b0062 0xc2c05c80d10b3e 0x2f4482822b007e 0x2f42fd80310bae)) (q (w 0x2f605c88fd0b3e 0x6044e98c1d0399 0x14605e80510062 0x91205ec595115d) (w 0x166402840c5801e 0x7946c881d2819b 0xa641f685551476 0x3460288279007e)))))) (q (q (q (q (q (w 0x56e21785ab177d 0x56c25c852f10f1 0x10c413a415b84ee 0xf8440d86f2839b) (w 0x188416283d50f82 0x29c21684d30b4a 0xfc14c859f0bf6 0x21e2053c05104f2)) (q (w 0x7a40688387182a 0x33c60f834f1332 0x134c018805104f2 0x56a068c8370b4a) (w 0x15741bf82050016 0x1afa0adc4d30aca 0x34d410581c9039a 0xfc14c815b0aaa))) (q (q (w 0xc40288279019e 0x20dc26989d30072 0xf82067c0d10f82 0x18841ea82d71036) (w 0xb143e080cf085a 0x17b426985a51756 0xfc14c80a70b3e 0xfe4e9805104f2)) (q (w 0xc401f81fb0a2d 0x165c0284031819a 0x14620a814e807f 0x132c1f2849b029d) (w 0xa8407e40a784e6 0x2e2018c031007e 0x2784305403f8586 0x33e3288000819b)))) (q (q (q (w 0x3461858b8b17c5 0x167a067c1fb019d 0x42c23040998132 0x5ac3bc410b886a) (w 0x16ac118844482b7 0x79616985b4839b 0x7a6018849b03fd 0x12c446283ed12dd)) (q (w 0x163c2c8828c83eb 0x80e4ea80b88403 0x48210ec4b70fe9 0x1f3202cc05901a6) (w 0x164c05c40d38cca 0xe9c0168b888453 0x110c2188587073a 0x5ac399422b869e))) (q (q (w 0x91657c80b88463 0xbac13ac0e90171 0x2e7213bc5b7054a 0x702150c52508ba) (w 0x6cc3eb41c1896a 0x2e20d9c0f101fe 0x12ac1c042a793b6 0x9bc05c42ab8772)) (q (w 0x3a6074847e84df 0xb0e452801b10cd 0xb161b1850314d1 0x23ac61384e30595) (w 0x21942ce8a690dce 0xbd411442cb8046 0x17f46628d090b8a 0x21ac226851907f2))))) (q (q (q (q (w 0x219416584fd0696 0x29c2114c0230f62 0x7240e18469080a 0x21ac285828d02ea) (w 0xd7c29c857109f2 0x9f45de8c2707f2 0x134c4d287070f5e 0xc2c14f86690cd6)) (q (w 0x3fc3d8844d0b6e 0x6401188f10f0a 0x4f437342298452 0x8a6114827d8b3a) (w 0x211403f8b5905ed 0x17f456484cd10d2 0xcba146c7b1084e 0x101411042cb883a))) (q (q (w 0x47c6db814e8443 0x2042167c49d051a 0x1bc431a802f171a 0x17439f8055185e) (w 0xbf438582210192 0x213c44988650032 0x1fc2fd886d059e 0xb2c0a7886109a2)) (q (w 0x12a424e84a310e2 0x47c146886b0912 0x13ec1628864859f 0x13c026882f1022) (w 0x6340b1873f171e 0x2e417e8221011a 0x213c08f828d0f62 0x21b42f885ab0846)))) (q (q (q (w 0x2b3c43084cb0bf6 0xb2c095894d0b0e 0x21b42c982cf0992 0x13616784cb0bf6) (w 0x2e20b1c2f90171 0x67405c418d834e 0x69e14980b8833b 0x2e2110c8bb0171)) (q (w 0xa4405c428d917a 0xa4e15f80b88523 0x2e214ac2950171 0x22fc05c4297852e) (w 0x3b613c80ec857f 0x2e2072c0e50171 0x38c05c40df81be 0xa2614480b881c7))) (q (q (w 0x2e2075c0eb0171 0x68405c428b8516 0xaf615e80b88343 0x2e2135c26b0171) (w 0xbcc05c426d84da 0xb3e17a80b88597 0x2e20d1c1a30171 0x6ac05c41a98352)) (q (w 0xb2613c82c88357 0x2e20d6c2790359 0xbf405c4287850e 0xbce17d80b885a7) (w 0x2e217ac9b90171 0x230c05c42f993ae 0xbf64e280b885f7 0x2e2180c9bf0171))))))) (q (q (q (q (q (q (w 0x284405c432f94de 0xd2e4e880b88687 0x2e21a6ca190171 0xca405c43619312) (w 0xdb654f80b88653 0x2e21baca930171 0x29f405c4379951e 0xdfe31480b886fb)) (q (w 0x2e2063c0c70171 0x23cc05c4381951a 0xe7e57780b88723 0x2e21dccb5b0171) (w 0x24cc05c43d1967a 0xfbe3dd80b887ab 0x2e220ac65f0171 0x9e4416442b976e))) (q (q (w 0x11065a380b8886f 0x2e222cc98f0171 0x1c5c05c445b9796 0x11ce3e480b888db) (w 0x2e223ecb450171 0x315c05c447f98f6 0x121e65880b8890b 0x2e2247cd190171)) (q (w 0x24a405c44b99a0e 0x134649780b8899b 0x2e226ac5350171 0x9e400c44e39ac6) (w 0x13ee28f80b88033 0x2e213cc2790c4d 0x111c05c41ed83da 0x14362b780b8888f)))) (q (q (q (w 0x2e21dec3bd0171 0x1b5c05c42db85b6 0x2c605880b88a2b 0x2e2202c4050171) (w 0x21c05c451f8b7a 0xbe01780b8810f 0x2e2290c69d0171 0x51405c45358e16)) (q (w 0x150659c80b8828b 0x2e22a7cb070171 0x13dc05c455193c2 0x13be27780b889ef) (w 0x2e21b4c3690171 0xa0405c41338266 0x1c603880b88503 0x2e213fc27f0171))) (q (q (w 0x6cc05c45538c9e 0x2e607480b88367 0x3a6436803110c9 0x10fe0078009087d) (w 0x155600d80230f09 0x15763c280230f0d 0x1596074802310e9 0x15be2d8826d0b19)) (q (w 0x1332028c40900a1 0xa52204c2fd147e 0x254a165c26d0596 0x11c23e82db0b0e) (w 0x11e223839d074e 0x213a0f5c22903d5 0x49c16b42298452 0x1414594859c8ae3))))) (q (q (q (q (w 0x10f43c24577836a 0xc14185830910e2 0x16bc25585e2887b 0x3d601180f48b5b) (w 0xf841f583bf08b9 0xa0c5dd45bb885a 0x65e0cb820e8b7b 0x2182107c26f0c6d)) (q (w 0x8043f045d18b22 0x175e2068ada8403 0x161c218802d01d9 0x3b61a784430896) (w 0x1bac034897b001d 0x161c2178437067a 0x13042218c9b05a2 0xdba076c0ed069e))) (q (q (w 0x17021b7c00f0816 0xd3c07684470982 0xdbc20b81da8817 0x138c2c3839083b7) (w 0xd3c0ed840a86df 0x2232076c0ed06de 0x5cc38f41db8b1e 0xd3c1c380ec82e7)) (q (w 0xdbe2c7872681db 0x316218842f0189 0x8ba1c8c3f903b5 0x6a426f422f809e) (w 0x15b42f5440b8a52 0x53c6db8600882f 0x144568811f04f6 0x1dbc392879100da)))) (q (q (q (w 0x5d40be816b1116 0x10be3a680ed0302 0xb5a033c0670bad 0x3b416c844101c6) (w 0xbf40c6838085b3 0x242416482748863 0xb262c18585088a 0x33d221bc0ed0f99)) (q (w 0x34e3e680d31032 0x2f2422280b70785 0x34c1df84c30932 0x10b43d18799025a) (w 0x34e0e882b8816f 0x164c075412d95ce 0x454086869705ca 0x1de467a88c10fae))) (q (q (w 0x1284251849f0fde 0x167437388eb0912 0x1e8c06941d1816e 0x1bc431a80f115ce) (w 0x10b439980b70b3a 0x126409640d383a2 0x18d421680f101a6 0x1ccc05b859d0de2)) (q (w 0x10b42e389ed0f46 0x11f40e6810681a7 0x10740a780af022e 0x10b43cc82b913ca) (w 0x41e25180c90f46 0x110c1a0879d0719 0x41c078846506be 0x1e8c3ee842d0946)))))) (q (q (q (q (q (w 0x26a4378863502b6 0x1ccc05b859d0dde 0x2de216844501a6 0x1ccc0be832b0e25) (w 0x301a05bc0b7093e 0x2dc10040d38bee 0x41e0c68294816f 0x4b622d807b1611)) (q (w 0x243205bc0b70715 0x7d402941338266 0x171c3cc872e80a7 0x56e6dd87e3085a) (w 0x33605b80cd0fd5 0xdfc212811f0189 0x3343eb82a9003a 0x14ec2af85a50eae))) (q (q (w 0x2dc3f580310fca 0x17fc265401d8e66 0x743f480b70fd6 0x1f5c01089c8803b) (w 0x1ccc14987dd0366 0xdfc2d284c903f2 0xa94175835105a2 0x1e642e6801d04ee)) (q (w 0x56c3f080310fca 0x762db80b70fd6 0x743f785f50995 0x200ec0b70fd6) (w 0x2dc3f5801d17b2 0x741188778803b 0x167c3f5401d8716 0x13141154021816e)))) (q (q (q (w 0x746dd87e30042 0x31444987dc818b 0x17d42ff87ef0fd2 0x12246dd87e30042) (w 0x1f940ad87e1003a 0x7605b87eb0062 0x7420040218866 0x2de0d482f8803b)) (q (w 0xa4c1ba83610416 0x159c10a8330818b 0x7413340cd849a 0x7639980210fda) (w 0x8603d80e502a1 0x172a0adc1ab0529 0x33c20c6c5fd05a6 0x11a20d9c7a50062))) (q (q (w 0x157438e8175009a 0x8c00d816b02fa 0x15ec2a985b2839b 0x23ec2bb85fd084e) (w 0x924128832d072a 0x8c00d87b10b6e 0x6c21e829e83a3 0x8c32186f10cd6)) (q (w 0x11b41eb886a83eb 0x7e6011817908d2 0x19641cb83fb1255 0x1854438801f07ba) (w 0x4e417682e31242 0x21ac16f85750276 0x6c414d890d0662 0x324c0f081950b66))))) (q (q (q (q (w 0x6c14c80c303c6 0x1b9c28785b70586 0x1bc432986770dd2 0x8c32186ef1352) (w 0x4060fa81050202 0x11a4080859303a1 0x40c2ae8023009a 0x7e2080c01b03ea)) (q (w 0x6c080871d0b26 0x26a437886530a1e 0x190c37686dd0dde 0x109c2bf41018046) (w 0xe5447d871d0bfa 0x16dc1248251049e 0x10f2081c0230036 0x331a082c0230036))) (q (q (w 0x6142ba82ed0362 0x64320863d013e 0x248430a860f10e2 0x16cc030805b00ae) (w 0xcc42bb810105be 0x734081810519c2 0x1b9c33b866b0ca6 0x30c28786430de2)) (q (w 0xb0c00d84bf0532 0x10e202bc0230b6e 0x248402dc871027a 0x6c21e833105be) (w 0x167437886770dce 0x17f405d41018046 0x140c28485b3072a 0x40e011801b0f62)))) (q (q (q (w 0x16a418684830cc5 0xb3423d82e0820b 0x15744ce802b004e 0x27c0d184b90a2a) (w 0x1c7408288710032 0x134c05d886b04aa 0x924011801b0f62 0xd8c60b84388057)) (q (w 0x6c1c2802b0b66 0x40c2ce81010dce 0x16a015c057003a 0x1b9c00d802b0be2) (w 0x15c00e81030b3a 0x3fc3de402b8046 0x16e63e801c80af 0x7403580650df1))) (q (q (w 0x9ac26882b2813f 0x40601783148177 0x10e2081c5910e7d 0x416226863b0036) (w 0x24c209cc0ed0e79 0x4ee08287410162 0x61608a81cb1a91 0x6c608289310e81)) (q (w 0xa2442582690e85 0x9ac3988bb9146a 0x6c413a80030016 0x4143a0874b0276) (w 0x122418284ec8277 0x45c1af822f0e8a 0x9ac0588bb90f4e 0x11142af8101085a))))))))) (q (q (q (q (q (q (q (q (w 0x1d043a8842d0276 0x235c2304101820a 0x17d45bf84a1055a 0xab41f88ac08277) (w 0x4ee0188b7f0276 0x12c02284c50155 0x45451c82b708ca 0x9ac5268c1d0b46)) (q (w 0x8c44041b18526 0x1644408402390e2 0x7462ca80e8839b 0xc443a834710f5) (w 0x7d60c0874083c3 0x7d60fa81fb10e5 0x32c0fa85d110f9 0x102430385d48197))) (q (q (w 0x68c00e412d825a 0x7e613682dc8347 0x2e0a100c5850521 0x220c429871f04a6) (w 0xea10ac889111e 0x6d44da403b886e 0x8c60ce847e8457 0x246c25984ad18dd)) (q (w 0x164443182ef05b2 0x2c82126c3f90b26 0x94e0b28161011a 0x225a12ac03110e9) (w 0xbf2133c4ff0a12 0x9ac1ef82b3037e 0x945cf4277857a 0xd2c37284cd00f6)))) (q (q (q (w 0xacc24781090602 0x9ac14983ef054e 0x10ac37242898642 0x9ac484810f0212) (w 0x7f404681d68537 0xc8425a819302ca 0x179420f8606854b 0x24412082350152)) (q (w 0x6c156c2c90172 0xa943a085910e7e 0x49410e8c3100fe 0xc84398826b0576) (w 0x155c2b942b98e9a 0x15ca161c12314c6 0x6c0918155025a 0x1b942c8807b0e7e))) (q (q (w 0x43c0848741091e 0xa6c15e82b90226 0x1c2413482890e9a 0x12fc0bd818312d6) (w 0x163c3a6412d8e62 0x2bb43a7850d0513 0x59a14dc12d0e86 0x100c1444167883a)) (q (w 0xa4c15b42b98532 0xc7c2c781d70e9a 0x210215cc26b0572 0x1d3417c82930432) (w 0x25042c7816300fa 0x11d42f5421984d6 0x156c00787db029a 0x2941308411083a))))) (q (q (q (q (w 0x12c022807d1552 0x109c4cf800e8593 0x104400742dd81a6 0xb7413281890156) (w 0x259c10581f9025e 0x12c0e582fd0592 0xae410c82bb008a 0x4be395873104d6)) (q (w 0x6240558411064d 0x8ec23a8c7e8313 0x52446e87db03fa 0x2c050841d0172) (w 0x16bc00740a184ea 0x99411d83f518fe 0x1f403f87db130a 0x9d40c480a1014a))) (q (q (w 0x526286874c8143 0x10c050873f0b22 0x1cac3988049009e 0x32fc0b78709025e) (w 0xa6c39681690b9a 0x28fa0c4c12d0e86 0x126c63f421982c6 0x104420e8c310b5e)) (q (w 0xae605180a50476 0x29415c842704c9 0x1cfa132c7310146 0x14343a6859105a2) (w 0x996132807b0dca 0x43416884af0291 0x137a0a4c7430dca 0xa5417e87c70a6e)))) (q (q (q (w 0x1401280270b6e 0x9ac132814900f6 0x52639882190e86 0x16bc4b380951861) (w 0x142508c7f012b 0x11e463f4005947a 0x1b9405f8bd3012a 0x8640a4809d000a)) (q (w 0x1cc40978189091e 0x4b42e68cbf0e86 0x5bc38481690e56 0x7e2002c29b0e5a) (w 0x80410586e5017e 0x9dc0df8219057e 0x123c26880bb051a 0x7b204ac2bd0e56))) (q (q (w 0xacc4a0825d033a 0xaf404a81c500ca 0x5a40b78709000a 0x1cc4135829b0e5a) (w 0x12140488cd6800b 0x32cc254832102ca 0x9ac14c818f0ea6 0x140ba816b0b9a)) (q (w 0x27648081f2812b 0x126c2528167087d 0x9041538791013a 0x75c5d9831f047e) (w 0x1e1204ec26b195e 0x1f418f85910172 0x85c0b587771282 0x4be2c88784825b)))))) (q (q (q (q (q (w 0xaec149812d0f21 0x32bc10b809d056e 0x140b5826b012a 0x7fc2fa889e813b) (w 0x1e142388135130a 0x58c03e80b9029a 0x1ddc4a08319063e 0x2e6005826b195e)) (q (w 0x4b63c880a1025d 0xa9c11780450096 0x1ddc04e80b90576 0x5ac1358caf042e) (w 0x1e0204ec095000a 0x13440e2822101be 0x242435382b706da 0x25404e82bd090a))) (q (q (w 0x256002816b04d6 0x1fc2c882ad10c5 0xa944458c6f07f2 0x494153821d090a) (w 0x1c7c3c483211782 0x9ac04a87670f72 0x5d40b5818102fa 0xabc2154095800a)) (q (w 0x322204ecc8104d6 0x394161845b0476 0xc8413582b30526 0x133417e81068173) (w 0x164443181550172 0xacc149888b07f2 0xc843dc826b013a 0x44c640807b01ca)))) (q (q (q (w 0x2763b3871f0f12 0xacc0df82310999 0x9ac15e827707be 0x32d416b40b98642) (w 0x90c00441078dfa 0x12a42fb80d318b6 0x4d6072815a824b 0x26c123811f00f1)) (q (w 0x1c2ec813505fa 0x35421884cc80f3 0x1b4c072800700f2 0x1dc0194079824a) (w 0x394264841d0792 0x164438e4033810a 0x14426440778e4a 0x2140a882870066))) (q (q (w 0xa4c15780790012 0x84407280b904d6 0x43c0848107024a 0x5d404a809d0952) (w 0x140be818102d6 0x424083842b0642 0x25404e826b021e 0x5f40c0816b02ea)) (q (w 0x12941954033800a 0x3045e98beb087e 0x28f43c08119017e 0x10c1f7812c80f3) (w 0x9ac03c822f0092 0xbe43c840858eee 0x1e140518591126e 0xc64050816300fa))))) (q (q (q (q (w 0x12402780431282 0x1e63bb8079010a 0x9d41dc81bf0175 0x14343c885910f0a) (w 0x1ddc1358079057a 0x1dac15588dc80f3 0x1e0403d80e50942 0x85c03c810d022a)) (q (w 0x5d404a809d0066 0x140be818102d6 0x14342c7876e8067 0xcc3a98aed0ee2) (w 0x5ac0ba8095013a 0xbc002817d0302 0x5d40b4872c800b 0xcc158872a8067))) (q (q (w 0x1e60b587428067 0x1d0a042c96b0f12 0xada04ac2691b1e 0x1644445409b808a) (w 0x1d041228102813b 0x4ba050c16b020a 0x2842c7879309aa 0x2e62c884ee8143)) (q (w 0x4143a040bb821e 0xcbc0a98146817f 0x13453b40c180f6 0x176022805c820b) (w 0x166c03b85910209 0x41605f817d0142 0x194c0518a4903bd 0x167419e86f10052)))) (q (q (q (w 0x6bc11f82350892 0x745d2803b139e 0x43c13b82b315f6 0xa44533831d032a) (w 0xee445581a705f6 0x2fc082827509f6 0xee050813704d6 0xa34082c4151a21)) (q (w 0xec08986a7020f 0x60438f403b8142 0x60c3a140a18e12 0x18141a1411982fa) (w 0x163c424874f04c2 0x47e2cd826b0dca 0x1f408f81810b11 0xdd468883b90442))) (q (q (w 0x44c06386a7051a 0x284042800504d6 0xe4208fc03b0232 0xec08f80bf0302) (w 0xbe449b8aa88077 0x37c17e807d0de6 0xdd4688831701ca 0x222c1538329056e)) (q (w 0xa9a08fc26b0f72 0x604398874d020a 0x21401d8005023e 0xaca08fc1190142) (w 0x344417e8025173e 0xd2c14881a700f6 0x1cc424786e5004b 0x92092c13704d6))))))) (q (q (q (q (q (q (w 0x6043dc8c8101ca 0x47c0878109024a 0x9ac04281190142 0x107421180d8804b) (w 0x1ec5b487c70822 0xb5a06cc09101ca 0x8d406c8d33146e 0xc741598109021e)) (q (w 0x394060411f84d6 0xb845ba82b48183 0xcfc0188d390b1a 0xb5c19e83b3076e) (w 0xbf40608d330776 0x43c089826b0772 0x28dc3e540c18212 0x30608f80c10072))) (q (q (w 0x47e398816b0eed 0xec0b585a50f21 0x4545508740824b 0x1cb43a88291091e) (w 0x9ac0788137024a 0x94060811f05fa 0x49208fc0050076 0xec00280250182)) (q (w 0xf6451b874a824b 0x9ac247829105be 0xc3c0188745026e 0x14ec3ba412d803a) (w 0x109c211874b0c8a 0x743a2875107ee 0x4d411b80aa826b 0xfbc08f8741092a)))) (q (q (q (w 0x4b408a80490086 0x1d4418780ef0062 0x9406081250e5a 0x3bc06780050076) (w 0x9401d80050182 0x123c1bc86e48087 0x5bc396810f0212 0x10c09b826b0e12)) (q (w 0x42421586fc8093 0x1240be8217021e 0x412021c26b0086 0x85c39282a70d4e) (w 0x126021803b02fa 0xa9c0b781050e59 0x124398874d0e12 0x772024c0430076))) (q (q (w 0x14041288ca90c92 0x740ca8a370e96 0x6bc17e81c505f2 0xadc1ba8305091e) (w 0xc415383290e8a 0x9ac398874d0ea2 0x9401d8137000a 0x14ec10340c18086)) (q (w 0x1e2c3c787870cae 0x6c432287830f2a 0x1f41fb84231a22 0x7455180a30156) (w 0xb5c022804b038a 0x37c0728031000a 0xdd451b82fd05f2 0xa9c19486a7056e))))) (q (q (q (q (w 0x10c012800504d6 0x96060816b0092 0x943c887cb020d 0xec02180c102d6) (w 0x2a449b82f4804b 0x57c2538d150102 0x3444087800b05aa 0x2e0468317001a)) (q (w 0x2c1da809b0115 0x234087800304d6 0x2e65486e68007 0x108c3b68761185e) (w 0x89c054403b884e 0x23401d80030436 0x5d40c787730ed2 0x346888305012a))) (q (q (w 0x43c1358a87000a 0xd2a001c0250066 0xc05f84511556 0x34688809504d6) (w 0xf62001c0250066 0x1cac3a2874b05e2 0xb7c05b403b8ea2 0x1dcc3b4876d07b2)) (q (w 0x17fc000803b02ea 0x7142d18b7d003a 0x344400180b5056e 0x3404a8005060a) (w 0xcc087826b150e 0xcc087828d004a 0x6c2754001804a 0x44c14640038eca)))) (q (q (q (w 0xcc2c787710006 0x13aa01dc175004a 0xf441a6404388a2 0xec02184eb0006) (w 0x254019826b02ea 0xbd2000c001004a 0x163c3a783610352 0x44c1ba828d1a22)) (q (w 0xcc0008731017e 0x169405a4001804a 0x1862000c0250002 0xa012c0010526) (w 0x25401287710086 0x414980b502ea 0x2fc2288102804b 0xa4c05a8025012a))) (q (q (w 0xa4c14440258002 0x404081403b8002 0x143a6803b0e9e 0x13201dc0010526) (w 0x16044ee40438b22 0x940fe87ab0352 0x1dc02184f08093 0x53c37f8c228087)) (q (w 0x283c5388bf70396 0x43c169804304ea 0xa42b840439a22 0x101429a83810296) (w 0x614308402985a6 0xa408780430946 0x128c412402984d6 0xb84009800f0676)))))) (q (q (q (q (q (w 0x16ac29584730012 0x6342fe8ac90b06 0xaf40248029090e 0xec0be80010526) (w 0x128c5f74029804a 0x1f2c11986fd0f6a 0x44003800d0072 0x5f400082930052)) (q (w 0x58c01040298076 0x1be2021c253139a 0x2d6417e802100ba 0xaec021870500fe) (w 0x532021c42704d6 0xbf403e819902ae 0x126213831d1a22 0x1240108d330085))) (q (q (w 0x1f1c03f87048087 0x109c17e81430122 0x49c06f814a8097 0x124025804300bb) (w 0x2340ae40438e4a 0x52c13a80b90176 0x4fc23b4049826e 0x12e09b82750172)) (q (w 0x1de0878827001d 0xcf42c884490d35 0x54403f80770672 0x4ac09481410096) (w 0x17401084270092 0x544025814c8093 0x124688807d04c2 0x4c69d4049884e)))) (q (q (q (w 0x1fc007848d03ca 0x1f1c06c84a7093a 0x344412d81430122 0x109c135816305fa) (w 0x5f402180290092 0x414980250076 0xa4c021836f000a 0xec0be80250002)) (q (w 0x114c3e540438052 0xa400082930086 0xb34139814e8087 0x10c00286011856) (w 0x10e00082930052 0xa4021836f0e49 0xec0be80010526 0x10e01788828053))) (q (q (w 0x163c429824d1119 0xb4c1b24049985e 0x222c012851d03b6 0xec0c080290526) (w 0x353c021404b8002 0x12437686dd0096 0xaf400e888904a2 0xa44458005111e)) (q (w 0xec0c080010526 0x50458d8a628087 0x6bc14a82cb05fa 0x23ac35888e3032a) (w 0x190c37886e70ca6 0x9ac13a80ed10a6 0x222c3dc82bd003a 0x28401285890526))))) (q (q (q (q (w 0x222c002888f02fa 0x60400082930052 0x10a2024c0430076 0x144478049065a) (w 0x414980291116 0x342a002c03b0302 0x1f4130822d0516 0xfe40c981fd0a5a)) (q (w 0x1ee4149888b05a6 0x94002848903b6 0xa4445817d0142 0xec0c080010526) (w 0xbc01b40058086 0x604014888b000a 0x414982bd0076 0x142c780ee800b))) (q (q (w 0x4ba012c0010526 0x1e4c2aa8787048a 0x3bc01d816b004a 0x414980050066) (w 0x45c65083c28003 0x10841834005885a 0xa62c8884e804b 0xbe409801b0799)) (q (w 0xde25584b1029d 0x120201dc591103d 0x307444e40438782 0x12619c82d70b86) (w 0x1cc402481810de5 0x1abc19280498672 0xcfc48582d68097 0x14202ec6af0092)))) (q (q (q (w 0x4402540518842 0x1de1e884ee8097 0x1592040c5f503d1 0x464050408b8b66) (w 0x28601c82da8137 0x72051c0110501 0x97c00e40b784ba 0x2ee0ce801c8173)) (q (w 0x72060c2c10039 0x96400e40cf84c6 0x37e12b801c81b3 0x72035c06b0039) (w 0x1a400e406580ca 0x3960d0801c80d3 0x72080c2bd0039 0x70c00e4105837e))) (q (q (w 0x4260e4801c820f 0x7208cc19f0039 0x71400e411f834a 0xfe01f801c824b) (w 0x72095c1ef0039 0x7640ea401d83e2 0x4be0ec81d2825b 0x6b209ac1d903ad)) (q (w 0x764039413783b2 0x1d60ec807480e7 0x1720a0c1d90551 0x68c26d41438b1e) (w 0x5262ca805c828f 0x51c0a5c59700b9 0x16920a6c049067e 0x52434d8a330516)))))))) (q (q (q (q (q (q (w 0x136c112814d026e 0xcfc0a186f909ae 0x89409b41438092 0x68a09bc4d709b6) (w 0x4ba0a6c05d0b2e 0x50c35f4151847a 0x82419d84f28287 0x1ad419f82d70a8a)) (q (w 0x1cc1c18bec82a7 0x108401f83a7073a 0xc40a58049146e 0x1ad2024c2d70bfe) (w 0x1b9416b8b2f0f3e 0x196c01f85a680e7 0x1bcc2ff80490d32 0x52c37282d700e6))) (q (q (w 0x12622680310daa 0x12436682930b41 0x4d40a640738296 0x794159820505f2) (w 0xeec2c685dd0b6a 0x1cc2f98191067a 0x124366826b0526 0xcfc16b81490d36)) (q (w 0x1be4018805d0b6e 0xfc2d240498296 0x126024814280e7 0xfe202ec05d0b1e) (w 0x82a09ac44d0056 0x21b205cc0b901b2 0x128c3c240d98b32 0xd5426f414390c2)))) (q (q (q (w 0x17c50f41498a4e 0x5620a5c85b0e4a 0x238c0f181b7003e 0xd8c4bc864d1626) (w 0x7e4b6852300c6 0x27320a6c17d0e49 0x311440f848901e2 0xd8c3e58bbd1172)) (q (w 0x55e06f8b5682ab 0x10605680410151 0xf9c2998b4b00b9 0xdc45dd84d30506) (w 0x566073870e815b 0x6d41848c4713cd 0x14e216805282b7 0x576269811f13dd))) (q (q (w 0x59e18980f70ab1 0x5a62d28347007d 0x4da0b7c0c10b49 0x39c02441378b0e) (w 0x122073c93105a2 0x5940938129156e 0xfec367404982c2 0x14ec28380db0ad2)) (q (w 0x4a60d18458824f 0x4de1a781370885 0x12e003800d0095 0x5862a583e30af9) (w 0x1c320c4c0ed0cdd 0x12e25085b70096 0x1dfa0c6c1a309bd 0x1a820c7c4a10f5a))))) (q (q (q (q (w 0x3762a280dd125a 0x64644c865b1041 0x4c007800900b9 0x297452f8d4d0013) (w 0xb342538008801f 0x1f405b822c8027 0x46426c41938232 0x2ec17a41198a62)) (q (w 0x39607281a68177 0x40409281150289 0x40417980ba822b 0xc8408980348177) (w 0x92c1d74035896a 0x5160c0873e824b 0x160c2748b7308bd 0x1cda0ccc5e70bd2))) (q (q (w 0x67e0c0819d8002 0x16040e0831b082d 0x12d40a3818d0816 0x6862c58294831b) (w 0x2ac03f808f029d 0x10440a740418082 0x22020c041083a 0x1fe2fb80d30486)) (q (w 0x4aa047c0930011 0x14c40c9412b835e 0x80c0828360829f 0x20ac00a846b0566) (w 0x2ee13581010176 0x172082c5a907a9 0x1e0088007001a 0x12a006c1750ec5)))) (q (q (q (w 0x106c00440118be2 0x2fec2c080dd068a 0x12e2b185f70942 0x17bc5aa85ad0011) (w 0xf3c40641938732 0x69e29788de834b 0x314a0d4c56f0415 0x101428f41ad86fa)) (q (w 0x6de13689b68363 0x218a082c5f10209 0x320a2c591028a 0x21bc39f8593020a) (w 0x362c78591028a 0x546641836702a1 0x2c2c0c9854d06c1 0x158c3e180088327))) (q (q (w 0xdaa0dfc5450bee 0xde01c82ef006e 0x88c0e0c111092d 0x16a421680d505ee) (w 0x164c0cf881481ab 0x48c06a845c8387 0x25404280d58a9e 0xe43a581830e12)) (q (w 0x164c0c081c5801a 0x2120e4c59b0c0e 0x26a0e4c1c9096a 0x1e2425a809501aa) (w 0x724444874316c6 0x342ce86f10cd6 0x70c2c986170072 0x9a206ac59b0c0e)))))) (q (q (q (q (q (w 0xa7400641c388e6 0x2dc4fb41c981aa 0x178c04983e70636 0x2de01c8bc70bce) (w 0x196032806b05ad 0x1ae0c081c90c75 0x26c05b85a903b5 0x2d8c3c484b5012a)) (q (w 0x19ac03588150e86 0x35430b859d0de2 0x2ea01bc00d006e 0x166c30380390b26) (w 0xd40424039806e 0x18ea01ac0370072 0xde01a87310f52 0xc0a01cc2130f51))) (q (q (w 0x17429484f7018e 0x7042098a030af2 0x33c15580090a96 0x5241a08afd0e4e) (w 0x1e4c0d1818d06b6 0x1bbc33589a916c6 0x208442e859d0de2 0x164c006842d0312)) (q (w 0xde01b80350072 0xda035c1a30039 0xe40ed40378b1e 0x18ea01bc035006e) (w 0x63c05783ed1202 0xe6006842d006a 0x164c122858f107d 0x63c05783ed1202)))) (q (q (q (w 0xe4006842d006a 0xd43d1800c806b 0x9bc02d8152806b 0x136c22e85af177e) (w 0x5740d184d3068a 0x10b42e680350b26 0x1c01b4035801a 0xde006803501da)) (q (w 0x134c1b481070351 0xdc2c980071906 0xde0068035085a 0x10b41de847d08cd) (w 0x3ac0724039800e 0x45401c810d00ba 0xdc2c9826b0202 0x2e40b04037801a))) (q (q (w 0x63c2a585e30b62 0x1c2fb87a3085a 0xe4003804a8073 0xd60068035006e) (w 0x6042c981c50e9d 0x2bc426a8094806f 0xdc3d4811c8073 0xe201bc58f000e)) (q (w 0x164c01a800d0b36 0x164c000803703b6 0x1eb423e8930806b 0xd42c9842d015e) (w 0x21201ac007001a 0xd601a84b50942 0xde35b808f0155 0x1adc01b84130011))))) (q (q (w 0xc6c0244037819e 0xe6003807b00fa 0x1263a284ff0e79 0x99c025c42f10b5) (w 0x1f6259865480f7 0x220a047c2350259 0x1f404240ab850a 0xbfc0a7407d8bf6)) (q (w 0x104420e8008815f 0x8bc0c28c3c816f 0x1442c1858b09ba 0x44c263846108ca) (w 0x173c2fd80310946 0xb9800e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1499188),(1,1139528363938881564),(2,999917329071751314),(3,163),(4,14631420108),(5,1697926886091186238),(6,17114497145),(7,140753663434967),(8,140204712927447),(9,1153045214631919775),(10,140200551833772),(12,139103723774005),(13,139102516093015),(14,792724804889280552),(15,69952732903821922914033695318264324121),(16,846763051340308532),(17,1144053407936053374),(18,1139543212849635529),(20,116561655308360),(21,76472860089295311148228663),(22,15168348293),(23,1139528365683712054),(24,2040039),(25,1294492),(26,17114521721),(27,72845824128356207287140392),(28,631416521285304315171988152440),(29,136351656353846),(30,7181353014),(31,136901613223976),(32,594279228977908990835833241735),(33,2150173130585465956271489454456860),(35,72543408426712387317678132),(36,1035937873042153496),(37,136353737015368),(38,76472860080309007312625748),(40,123709689569481),(41,9445881522747122311381),(43,4685936913317500477465),(44,10330505473188882989061),(45,1040455773166034984),(46,9798992004),(47,9150485859658302169097),(50,1080944184649654312),(51,932355636938809479),(52,110510113611816),(53,792724803009544232),(54,14698586313),(55,4169459615997910106153),(56,631419243840446822990715346996),(57,16710533160),(58,900795251014271017),(59,671110017394835484),(60,15033171999),(61,9150621005580275163241),(62,77682819084260138699890885),(63,9408924968810817503391),(64,1148554810285105371),(65,138555175993397),(66,1835166),(67,959367887646138420),(68,1148557009912316066),(69,1139537163924963430),(71,1035927981732978729),(74,1835164),(75,115461566394155387459608638),(76,16711950389),(77,1835152),(78,136354475016277),(79,9150242665829321605160),(80,8855455086004157857844),(81,77077212070959999209316404),(83,1153061708447359121),(85,1139537160098857056),(86,9372026980363044200594),(87,1139505824017817640),(88,959348643239198744),(89,8781690634858846077128),(90,16644276344),(91,123709689569425),(92,9335174021313736401055),(94,138554572144725),(95,14362288152),(96,136901614297128),(97,1491011),(98,76473745406944149534588980),(99,968361341596360756),(101,1139543211977130070),(102,111232981829720296198225965),(103,132503030603816),(104,38387564200847579160174617),(105,1148550411231813822),(107,4685981934469159133206),(108,136353669906485),(109,111225861386506744732450857),(110,633902378396466152879324528802),(111,97318524297256),(112,1080981019094589574),(113,117107988783156),(115,968391028410204280),(116,116556286443604),(118,16174981321),(119,16644292728),(121,117658213859353),(122,8322211925),(125,2150098843603716468584700197396484),(126,138555176222816),(128,101717106917416),(129,14228070424),(130,1148557008301170740),(131,127005338427432),(132,127004801294376),(133,122060220391571),(138,968374534258720808),(139,122060220809351),(140,139103388934184),(142,16912449633),(143,11074052136),(145,1148538315798208669),(146,279806488733480985624857493553),(147,4103510000577356596776272026985329673336356905),(148,828762946682650664),(149,828759099465596967),(151,819750800901324841),(152,13577312605488242360361),(153,76473450484245343655075892),(154,9334597489634342150199),(155,959377230407311401),(156,132505445924888),(157,77078208559968937301237943),(158,1860056470931300377),(160,101717039816745),(161,8302039252440206442526),(162,15034122361),(163,124257967702056),(164,132505447014564),(165,6653244428708837631189820144926745),(166,136349106503705),(168,9408924972108479905833),(170,465547487504681314626225060976029596196889),(171,7674633752018869649448),(172,8191322759755786854549),(173,34155954825238614974472223),(177,103915459944500),(179,572017629506822169),(180,9187050567989352390708),(182,207266465112086),(183,16711606312),(185,1008885487810879513),(195,9150598490336890331256),(197,4464440867097980248089),(200,623991299749632836744430034969),(201,9408979020803176939572),(203,89464532510094128935411720),(204,77380661330763833568460990),(205,4685981958111276490793),(206,3624304664),(207,6510002228),(208,950362886475251764),(209,11073388584),(210,1135039063399112893),(211,140204712927437),(213,11074052148),(214,64080447983982726102556724),(216,72542485981398117366243380),(217,981897982155620454),(219,1017933926738911284),(220,76774980719650129266786446),(221,123158724673561),(222,15503507527),(223,1148550411634614478),(225,1153060607122743348),(227,9335052420825128099997),(230,116560447348790),(231,1153053461103435921),(232,116556622135398),(240,75264487672006191727697961),(243,1080990361453142057),(245,524947329865454849784789000217),(250,139104932773974),(251,136349911810073),(253,16980582625),(256,1130506872912248884),(261,102266259734690),(263,64381166666242057993084980),(266,42207857213996080662117167804149211144),(267,10604380185),(276,5131974554688388895184877714333721),(277,2109625638609076444636702149255176),(284,959377232085696625),(290,118211795460148),(298,136903559790678),(308,1278049),(309,12282388532),(310,12550823988),(311,12013690932),(312,1013428127752904905),(314,117108525670452),(316,702644564997996597),(317,140202833739935),(318,4686017987457581506585),(319,8744716073670656098356),(327,77380403053821106177958008),(328,846777896961998900),(329,136901614297140),(330,846774597487591476),(331,846777896022474804),(336,9335137995815453892814),(339,1121500773102043188),(341,1148544363515273416),(354,4464575984432985858073),(355,1085494518890553545),(358,140752589643935),(359,139100906020916),(361,139100905775156),(364,968391031362994228),(371,123155906297881),(372,812186592599899355134134648836),(382,851275997957562420),(392,1720444884026351671),(397,1148522919883980959),(409,7379269648765816537155),(410,99136086636478846428848196),(411,15237474523479364001817),(417,9445872477611964604468),(419,572019281995685929),(420,138555109081141),(424,14698586260),(425,712789),(427,1013428127752880263),(428,1040449725516734599),(430,954875284611965060),(436,132506654711860),(447,117112082505780),(451,14698586308),(452,4685981958110806728735),(457,16913170556),(461,7564070381167729320071),(463,1139542110049198132),(464,131955623403632),(468,170434436251703),(469,119861063336142),(470,122060220833927),(482,111225344864159681416372293),(483,34155954825249611298553864),(486,1139528367697477686),(493,15235457220),(496,14430150852),(498,17181712591),(500,932341889620869256),(501,118211594543254),(505,9408924972110023606472),(515,118211795386501),(516,631402014286158415111895785524),(535,136353737678968),(540,139102583947288),(551,16643711061),(554,86867257516055),(561,572023680109305878),(564,1139528367697264668),(566,1139543211976663092),(567,138552693669942),(569,1153060607123234868),(605,136353804877944),(606,139652204839033),(615,1720444884228038711),(618,1139527816062410804),(627,4685968447862754230310),(632,1139547059529613432),(635,959370085729984564),(648,126458065264742),(651,123159530078233),(652,4685936918815998140441),(653,210015244632123),(656,72846562344937013403631668),(667,1135039063399170220),(670,38387564205347329960124464),(671,136892821962776),(672,1130504672546816052),(673,231451358846998),(680,16711606324),(688,3800421132487614603286),(729,1139537163924217958),(733,123709488275606),(734,9372026980363044241609),(738,1153060609002537147),(744,117661972242518),(752,7859051652060552429701),(781,136905371910168),(783,34155733401264832295256072),(785,227057674412070),(786,13208440776058034905161),(790,136353669906519),(792,9445881510652964102334),(793,1080990367828746281),(794,3547417),(796,1135039062661013700),(799,140204444491935),(801,206716306792489),(803,8302039254097997709509),(809,3547433),(811,15237582624166085582921),(813,3800421132487614603289),(814,140754603188397),(818,132506655056079),(821,3547447),(822,628933990896997336276363714585),(824,138555175993429),(825,1121519466880598112),(827,3547457),(830,3252549),(835,124830962956175188397842457),(837,120410952949910),(839,14942340130748496445506),(840,139104932053016),(841,14610298737421724516418),(842,1144000075715584025),(847,77078171661973341225738360),(850,14227513368),(854,4685981958111478079561),(861,14228103192),(864,3383655),(866,3449191),(867,3481959),(869,4685981958661636284457),(878,3481969),(879,1153054010859307215),(882,80273342496792),(898,9150598493085333971064),(903,8191322759755786788996),(919,122060220833954),(924,14295867540),(931,4685981958108994789424),(977,14430150857),(978,1117012568181407864),(1004,4685909891718998056985),(1011,1661884893657489481),(1024,572008833883758614),(1030,1135039063399170237),(1052,8523395679382683246727),(1055,138548935098393),(1067,136353669947512),(1083,16644735101),(1091,572008835561480217),(1097,4685981958111276752969),(1109,959367336615452819),(1127,1720444883153903647),(1129,1720444884228038718),(1138,16846069908),(1139,16644833400),(1141,3383679),(1144,69824827285535),(1147,140204713124076),(1154,17114833145),(1158,139104396042404),(1174,1153054011731607725),(1176,14430150804),(1178,112713432350856),(1191,1153061707440586911),(1193,117112082866324),(1194,1121498015665127448),(1195,16911867928),(1199,10469777432),(1205,1294433),(1206,3449161),(1211,38387195238940657974698025),(1216,210560637919270),(1225,16912130072),(1234,3514711),(1235,2810167),(1236,3514697),(1248,139104396001444),(1254,549700692145365843257385468049),(1257,16980582641),(1268,1153061709319880894),(1270,122060220833942),(1272,227059285286982),(1287,986391683158745236),(1296,123159530176565),(1298,7674638264415529607304),(1317,13577375657532561621039),(1339,16913170553),(1341,127008760733831),(1373,13577880060690827116592),(1383,1139531116677685405),(1400,136351858475049),(1420,227053312335894),(1422,122060219670551),(1427,170432825581590),(1431,17114800369),(1434,8855446076609772716231),(1449,923341288241266833),(1457,170427993546777),(1470,139104932864184),(1484,15839584420),(1486,15839584452),(1489,118211795796118),(1495,314470925933311835585707712529),(1496,227054990180374),(1502,1540278906014588953),(1503,137454457340082),(1510,1612420065218322502),(1516,139104932864222),(1519,117111478526085),(1521,1396185709312139289),(1526,1153054010859307153),(1528,17114800353),(1533,9445881521099398504670),(1543,16643981409),(1545,9445881514501254660255),(1550,16712081633),(1551,127007888842916),(1552,170982581846071),(1555,210015244632119),(1559,206716307120201),(1563,1080990362527146057),(1564,77380661434355418943291554),(1572,1945624865596563518),(1576,9408965504507206557855),(1577,1017930077441392789),(1600,8264965591174996852832),(1603,130857387704455),(1607,138553498271829),(1611,1819524075560099884),(1616,14430150789),(1621,89464347903039054343864345),(1622,4686017987458655248425),(1634,1139543211977023664),(1640,59847953106111429574983815),(1660,59243416400319521383055493),(1687,9298240007364928577684),(1689,9150409306713055330424),(1690,9372026980363782176934),(1702,140753663434957),(1705,139104395993252),(1708,38387564200843729929641992),(1709,9445872513895646904477),(1732,8892267488468435869832),(1741,1153060604506030237),(1758,84628017435285879810891796),(1761,126458870415385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601695 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x191a05dc34701d1 0x3a06ac3e1093e 0x1c105400f8bfa 0x3ae00382fc81cb) (w 0x366a086c0071871 0x1c4e6412d800e 0x54e0038d5a829f 0xc6a0aec0070e1d)) (q (w 0x1c3974161800e 0x11e0038046830b 0x2220c4c0070811 0x1c0624089800e) (w 0x160038004818b 0x3720acc00702b1 0x1c0c940dd800e 0x328413c85ba800f))) (q (q (w 0x36647380d91262 0x24c406a811701c1 0x1664473886d085a 0x3c47340d981b2) (w 0xeaa06cc34901b2 0x63621683eb0d16 0x1cac35280e70222 0x6040b8872d02f6)) (q (w 0x56420386e481cf 0x25ac25a810b075a 0x14a0acc4bf012a 0x5c615580538bda) (w 0x2d8c078818d0f11 0xc2c624866b164e 0x7ec40a8883111e 0x222401885a50182)))) (q (q (q (w 0xc40b881fb0e86 0x3040fd8a208183 0x362060c0d901ce 0x30404141718106) (w 0xb9a060c0d901ce 0x1f422141138226 0x205408989ed0b3e 0x220c444888f068e)) (q (w 0x57203ec42d0062 0x1f42228ca101aa 0x3640738083085a 0x3540c2407d8182) (w 0x39c03e87430227 0x73c05c821680fb 0x2df40a080d90bf6 0x30403e8a2101b2))) (q (q (w 0x364073808301ce 0x288203ec07d0d4a 0x5c401882ab00a6 0x14e06c80e700fa) (w 0x6642d1813b0281 0x14c01884a10bea 0x14e06c80c100fa 0x14c07387a31441)) (q (w 0x1b92029c0d90132 0x604041407d8216 0x274c4ab409993a6 0x14e06c80530132) (w 0x8344d281550169 0x234c3128c970d92 0x1d34029887d1142 0xd6c08f8cf88133))))) (q (q (q (q (w 0x1940878d3301c2 0x2bc0a740b99156 0x26439240af8172 0x14ec28d8125175e) (w 0x124c34784950f22 0x22b43a6885b1126 0x21f44598019112e 0x210c45088b500a6)) (q (w 0x52c05780b48133 0xd8c04c870112da 0x1ec02b881f0912 0x224c24a879109e2) (w 0x225c456874d10b6 0x14c43e88b30032 0x27c43244099916a 0x2d41068197029e))) (q (q (w 0x1c9436d812701b6 0x18c1288d59003e 0x12241b180f51086 0x1ec02b881f0926) (w 0x224c24a879109e2 0x6444b874d10b6 0x264029887d1166 0xcd204cc8b5115a)) (q (w 0x1b044d486d9078a 0x1b6a057c3fb0d92 0x7e1288131003e 0x14ec04c80af09c9) (w 0x216c278807b06c6 0x22d44598019112e 0x1ee029887d115a 0x1ec029842f09e1)))) (q (q (q (w 0x224c025407b9166 0x13c444b807b0922 0x22d445688b30032 0x662cb805310fa) (w 0x1a7a025c05104f5 0x1dbc09681a70246 0x19740b08c1302ea 0xd240b587910be2)) (q (w 0x303c44580190e9a 0x66029887d0c5a 0x1ee1d8840f051d 0x1e9201bc09f006d) (w 0x1ec6a68705038e 0x13c405a80ef0bfa 0x239c02980191166 0xd8c11540198b2e))) (q (q (w 0x15c40a407b8a0e 0x27e482874e8133 0x3f2057c0b7129d 0x12fc00c80b983f6) (w 0x2e2060c0950b2e 0xd4c43540b9897e 0x36e0fa887e81b3 0x19e1c380670011)) (q (w 0xc444181810e89 0x214c0b7809881c3 0x27a204cc0e10302 0x1aa40b086c7179a) (w 0x3fc0b584570f12 0x22432e88150912 0x5bc1b184ff0bda 0x2640c08853111e)))))) (q (q (q (q (q (w 0x14c00c80db01c2 0x39e0c080fc8133 0x19a04cc0190132 0x22033c39b069e) (w 0xe9449a810f881a 0x2ef40be835f0e3e 0x122433481c7134a 0xe240688be30f12)) (q (w 0x1a40c0888f102a 0x14c06d89050472 0x264073801902de 0x26600c80c101c2) (w 0x1cf2068c0890ea1 0x55c04d40e78132 0x12dc00483cb07a6 0x17b40a988f70246))) (q (q (w 0x3443a880850b52 0x19c38440858d5a 0x1d441c4872d0306 0x27c0b782390e6e) (w 0x36c070808501ce 0x2643a180190182 0x19e04c874f00a6 0xba2042cbdf026d)) (q (w 0x1a0c34980590cfa 0x2ec424883fb0c5e 0x1404449853d078e 0x2aea02cc06306c6) (w 0x2ec428e810d0db2 0x223c2f688f70cba 0xd8c32d881500b2 0x220c28088851062)))) (q (q (q (w 0x21442940598062 0x94407a80590133 0x6407e805301b6 0x195c36c812680b3) (w 0x1224248814f041a 0x1734449853d042a 0x220c280883104a2 0x1ba04dc063070a)) (q (w 0xc8428e89e90a72 0x26c44785ed11ee 0x3f4018888306c6 0x3e440a87890132) (w 0x60402c80f101fe 0x6402980db0182 0xc43a2405980ce 0x21439e406f8032))) (q (q (w 0x21602c80670182 0x122428e87e70ad5 0xff43a8808911ee 0x1bc28080850d5a) (w 0x19c128801901b6 0x1d3c02980590e86 0x3d428b805980b2 0x10e4029801901b6)) (q (w 0x36c07a805910de 0x2222029c0530032 0x14c3a580530302 0x226a029c0190172) (w 0xccc00f40598cda 0x224c24484c907ee 0x2fc4440401f8a76 0x14e2cb805280cf))))) (q (q (q (q (w 0xb3400986df0011 0xf3423740139a9a 0x14c4e9801880df 0x20e0c080190106) (w 0x2160768c1d10a5 0x52009c5ff0025 0x56069854b125a 0x6402980830c35)) (q (w 0x226200cc5930b2e 0x6c3b240538b66 0x13438e40838ee2 0x22a2026c7630f0a) (w 0xf6289803d184e 0x62c078835f1745 0xf8406483410242 0x21fa04cc0631262))) (q (q (w 0x6f204dc8b7006a 0xd040ef818b035e 0x14944868b9d032a 0x1bc432980630a1e) (w 0xd444740638c86 0xbc410409f90e6 0x2e61ab805c805f 0x542060c6650541)) (q (w 0xfcc2078631002a 0x2ac3b440158bee 0x48c02540ab9132 0x34620c810e8097) (w 0x1d92069c0df1449 0x21c206fc773006a 0x10d413840e1801a 0x2fea056c5bd015a)))) (q (q (q (w 0x6fc20784a501ba 0x2d4c00440dd8bee 0x143c65640e7941e 0x6416985c881f3) (w 0x39400c81b6821b 0x21fc122883e821f 0x13ca08fc0190e9e 0x269429c8bbd06be)) (q (w 0x134c14f86691842 0x3b442e82c500a6 0x47c07f830b089a 0x13f423141218e9e) (w 0x21743738c2e824b 0x4940298c1f027a 0x3fc2268121115e 0x640d1874f023e))) (q (q (w 0x37416280528243 0x47444680ed10ba 0x22dc3a7811f089a 0x12c42e41258242) (w 0x5d419b87930106 0x1bc4373866b16c6 0x113444684fd0b3a 0x29ec00e404b916e)) (q (w 0x87c27b80a10212 0x51c1e78537101a 0x12c02984d31732 0x68c0908125115e) (w 0x47c226811d0e9e 0x1a1c37341098032 0x21740c88643002a 0x113408e888d01da))))))) (q (q (q (q (q (q (w 0x42414c874f023e 0x486285827c802b 0x134c1a78639008d 0x314407541258032) (w 0x5d42a082970106 0x32ac6de81950192 0x12a4029812510ba 0x1e4c09088b70096)) (q (w 0x1bc431a865302d6 0x22bc128850b0b3a 0xa640848af1002a 0x113408e888d0b36) (w 0x5600c874f023e 0x54017c001005d 0x5600c811f089a 0xb641b980690745))) (q (q (w 0x252025c019069e 0x14944e08581021a 0x1d04007c1a3001e 0x2a029c0190036) (w 0x2c74272400b8616 0x1c0433586c5053e 0x11cc04a40698e0e 0xd42cd86050107)) (q (w 0x32600c801b0e82 0x24c405880d5022d 0x6c3a0842d0192 0x5402980b18032) (w 0x13dc2df8bbe80a7 0x12c0dd40c984de 0x38c06a80048097 0x6402580059262)))) (q (q (q (w 0x64007404b80a6 0xd640058768801f 0x91403b876d0ea6 0x19ac0ba8b631262) (w 0x10b421d859d0de2 0x64064400b8032 0x1dc02d80a080ef 0x68c61b84d31732)) (q (w 0x37a02dc019085a 0x2c122807782ea 0x54007805b0036 0x2e00c80530096) (w 0x4a404380e300b9 0x641358101022a 0x12e00c819e801f 0xf8407183550171))) (q (q (w 0x12c40a89311942 0x2c0078019085a 0xb4c0d0837e8017 0xc007c01904ea) (w 0x5400c81a302ea 0x1cf2001c00b00a6 0x4cc060400b8f46 0x214a025c0190a4a)) (q (w 0x2c0c087a3000a 0x6400040058032 0x12c07c874480a7 0x67405880350ea2) (w 0xc00280150032 0x1bc431a8098806b 0x1401a850f0b3a 0x135407940058006))))) (q (q (q (q (w 0x1d042cd829915e2 0xc00280150036 0x64002802f0032 0x1600c80728007) (w 0xc459811d01f9 0xdfc0898094802b 0x354a00dc019085a 0x2d2017c0190346)) (q (w 0x68c00188b3001e 0x9fc225400f8032 0x9d41698445021a 0x135405a40358032) (w 0x3c459805315e2 0xd2001c0190006 0x3e00c827511ca 0x16843a1897712a9))) (q (q (w 0x1d1409c85f903f6 0xd600c80050062 0x1d14245819b0a7d 0xd43a580190062) (w 0x7ec3a180db000a 0xd600d80150006 0xd43a885ed0385 0x5400181fb0e86)) (q (w 0x1400140358032 0x6416785c48097 0x7ec2fc808280b7 0x5dc3ad40738032) (w 0x6428c8551001e 0x3440bf87208107 0x21541a78047070e 0x20e00c80310106)))) (q (q (q (w 0xe1c3b380d102e5 0x214c1a78047001e 0x20e00c81fb0106 0x320415383170189) (w 0x1e241358293010e 0x224c32d8495102a 0x20c0c088891106 0xd4018804b00e6)) (q (w 0xc0fd801b01b6 0x1a5200dc019002a 0x223a007c00f120a 0x6c00781fb120a) (w 0xe0018015006a 0x64107400f8b1e 0x640d585e0802b 0x2e640d284da8037))) (q (q (w 0x640d180030b6e 0x12e05b84c8806b 0xffc030824f00f5 0x1ce59a8cd080c3) (w 0x34a03dc00f0e99 0x9d4051818900ca 0x1c2041c0190952 0x594100811b009e)) (q (w 0x624191809118a2 0x6425482750146 0x2e6401a8d2e809f 0x68c00185b709a6) (w 0x1ea01ac01904ea 0x3c44580718302 0x17c067806a810f 0x1ea02fc01900aa)))))) (q (q (q (q (q (w 0x3c43e824503ee 0x1fc3c8406b8032 0xc141858309116a 0x13dc507803680ff) (w 0x55201bc01904ea 0xdc0b1829f134e 0x5f439280ef016a 0x1ac00c80ff10b6)) (q (w 0x52403f807b085e 0x6400780870346 0x16e4021838e8123 0xd7c58c86f70d06) (w 0x3ac083805f09f2 0x2fb401b856d05be 0x5f405a81750e4a 0x122424984910f22))) (q (q (w 0x22d41a0880111e2 0x2e6406e84db0a3a 0x1fc048889709a6 0x30c001843b0292) (w 0x216c45081a30532 0x3c217806b01fe 0x6404384bf00f6 0x48c0c38082806f)) (q (w 0xd444b8057116a 0x5f407780b50e4a 0x10bc035885b006e 0xd6043807b001e) (w 0x1d4022837b09f1 0x13d46c4812e806f 0xde0598c87006e 0x15242a380eb01cd)))) (q (q (q (w 0x5f43928427006e 0x9d414c816b0f22 0x222c22684d3005a 0x1ac32d889700e2) (w 0x10bc42d803500f6 0x283a016c019001e 0x1c9406b818705be 0x1734300817d051e)) (q (w 0x1e4413a80ff0b6e 0xde00c88ad02d6 0xdc45a804f0299 0xa64578816b0f22) (w 0xb432d8897089a 0x9d4038888b0e72 0x196c44b84d30006 0x216c01a807b00d6))) (q (q (w 0x7dc00c800f085e 0x207a016c00f00f6 0x64007802d0002 0x1cb41d6807c801f) (w 0x26042e988cf0912 0x25543a2830b036a 0x1d0c00c80310b4a 0x3c0028ca1183a)) (q (w 0x1d14365874a805b 0xb40f380358e6e 0x2c00780050062 0xb659787508017) (w 0x2c3a881590e85 0x17408580328017 0xce12280d5075a 0x643a08ca10016))))) (q (q (q (q (w 0x1d9c00c82448017 0x3284019818102ea 0x1400740338032 0x60460e8872806f) (w 0x19c4394043801e 0xdc02181e10302 0x3c00580331026 0x1d144bb873c8017)) (q (w 0x30743a140338062 0x21400740338066 0x23c4009878a8087 0xc4021865b1106) (w 0xdc07680330fb2 0xce185800b001e 0x10e245819b0e95 0xd3c023806d00a1))) (q (q (w 0x18cc01a40458032 0xc40218743008a 0xcc01b800b001e 0xd600780310e8a) (w 0x234c42c80451111 0x6d4151866b0e0e 0x10e3ec80ff0cb6 0x1c8413a83510095)) (q (w 0x5d40be84890ed2 0xc40218883110e 0x6418587d9001e 0xdc0058033006a) (w 0xb6016800e8067 0x161c4a9827504d1 0x16dc1a780470c72 0x1ca01ac0190006)))) (q (q (q (w 0xe41f480a5011e 0x24c25b859b0062 0x5402a801b00ba 0x1d4438484550c3e) (w 0x1ce41a880090e96 0xd8c25f81b504ea 0x1cf42b080f100c2 0xdc019802d006a)) (q (w 0x257c00c800b001e 0x1ce41f28008802b 0x3c04085f504ea 0x2bc39640098032) (w 0xbc40bc815b0e12 0x17d404080090e56 0x543a1874b0ea2 0xdc005800f0006))) (q (q (w 0xc43a28033005a 0x6040424009801e 0x2c01b80090cb6 0x1645f88dc3001e) (w 0xdc007803101da 0x5600580090066 0x18e200dc1810011 0x16dc1a7804707b6)) (q (w 0x85a001c0190006 0x214c2fa863f014e 0xc400d800300b2 0x196c00a8033001e) (w 0xe01b800b0012 0x220c0b5863f0f15 0xcc44d80090036 0xe00780310006)))))))) (q (q (q (q (q (q (w 0x4c40a40098e6e 0xc0b5877d0302 0x22009c009001e 0x7c41140158302) (w 0x203c0b5877d0c7e 0x140400a8815008a 0x205c0048013103a 0xc421d80370006)) (q (w 0x64000800b001e 0xe081874c8003 0xa004c00110ed 0x453b40038002) (w 0x3e00088568017 0x21f2009c1810005 0x21b407a88b3000e 0x1d2a003c0190002))) (q (q (w 0x56009874f13a6 0x60400a80010d75 0x6e0d68296802b 0x1d1200fc0010e7d) (w 0x400d402d82d2 0xb4348401b8032 0x165400c80310e9e 0x5600f80150026)) (q (w 0x640d1803f0035 0x5429f80128037 0x3d406d40138032 0x4e0c08012802b) (w 0xa42016c5051959 0x6414a40338032 0xde00c826c806b 0xd0a01cc01905a5)))) (q (q (q (w 0x6406340438032 0x11e00c839e808b 0x1482025c01908d9 0x641b4404f8032) (w 0x8600c802080a3 0xfa02ac019028d 0x640d1403f8032 0x17e00c81b080b3)) (q (w 0x1d3200cc0190209 0x4c3a18c1d0b22 0x272030c74b003e 0x392033c8830062) (w 0x4028804f0a92 0x1460008144809f 0x4c43189d3191d 0x2224028888b0002))) (q (q (w 0x2c459406b8026 0x2e0358c1d005e 0xbe18580f70a85 0x2c0358c1d0011) (w 0x21bc0ba804c8013 0x10c11d80e48017 0x17f402d8025198a 0x22cc02580b4804b)) (q (w 0x2262016cc1d005a 0x213a012c2c7004a 0x4437886500c6 0x2bc401680250b22) (w 0x16c0274025983a 0x225c45985250bfa 0x9660e802d004a 0xb604d804b00ed))))) (q (q (q (q (w 0x9401680071169 0x163c003cc1d089a 0x215c030806b0012 0x240038c1d0002) (w 0x8a2003c06100d6 0x12f4065802b0b22 0x453b8001001a 0x26003806100d6)) (q (w 0xe4c025817508d1 0x307442b400d8002 0x1c004800d0002 0xe84003c06100d6) (w 0x2f6405e40098002 0x1e3c2518009115a 0x1c435806b02d6 0x362004c0610002))) (q (q (w 0x1c004887b0002 0x207460e803a800f 0x1c4088013102a 0xd1c03340078002) (w 0x144002888a8013 0x24003400d8026 0x4c006800110c6 0x362c8801e8013)) (q (w 0x1d3c00681fb0e99 0x143a6858f0012 0x133c0a18068801b 0x14ec27e81670b22) (w 0x4288830b089a 0x7e0068009000e 0x141858097000d 0x2340dc4025803e)))) (q (q (q (w 0xea4032805d0082 0xe456780450042 0xbc3c880b50946 0x1c04335817d0e4a) (w 0x22cc18580250e0e 0x7c00685cd0abe 0x3c0048005000e 0xd2007c005003e)) (q (w 0xa200fc0e5006e 0x6bc31140218002 0x3ea012c53909ea 0x94066816d0622) (w 0x1bc433b830b1496 0x1bb436e86e711d6 0x30bc37388eb007a 0x113406180210a12))) (q (q (w 0xd7400b851d001a 0x402c84d9079e 0x157c00485cd015a 0x3c2698055000e) (w 0x41c08781b2801b 0x138427984f506ee 0x11c083801e802f 0x34d411d801c803f)) (q (w 0x22cc08c8017003e 0x9c6298005001a 0x16426c83cf06ba 0x242e680ad0002) (w 0x134c02a80070abe 0x40028877001e 0x341a38006801b 0x5d4055400f8e8a)))))) (q (q (q (q (q (w 0x340038013068e 0x3f4459400f801e 0x2a409f8032802f 0x4442c5815f0372) (w 0x17c05b8839011a 0x128c003855f159e 0x3c0188002803b 0x5f42c8800a8007)) (q (w 0xc004800102d6 0xe400e814c8017 0x17340b5879115e2 0x2d40048031001a) (w 0x4c001800b002e 0x163c001c00f0062 0x34000834703a2 0x2fa001c0070006))) (q (q (w 0x4430884f03d6 0x21b2004c0030b22 0x13c2002c001000a 0xc2ca8393002a) (w 0x1600480050002 0x2ea005c2490255 0x95443e400d8002 0x341a38353001f)) (q (w 0x1c00180050012 0x400185d0800b 0x2409a8a768013 0x12ec00280130002) (w 0x139a004c0030002 0x2e3a3830b0016 0x3602487450a76 0x3c29d84ff0015)))) (q (q (q (w 0x3a2005c03f0b36 0x34005835300ae 0x166c01f801b05be 0x402c80090062) (w 0x141c28003000e 0xe4c1a3808a800b 0xc00280090062 0x2ea001c001000e)) (q (w 0x1400485950b36 0xe0018001000e 0x222a002c0e110d9 0x16540024007813e) (w 0xc2c880048013 0x444c9400b8002 0x4c0038001000a 0xc00588b510fa))) (q (q (w 0x5c0008008801b 0xc00388b50032 0x340fb80130016 0x4002844f0016) (w 0x4c03c40058006 0x140448c8e800f 0x1e2425a800110c6 0x4c001888f000e)) (q (w 0x2fc40018750800f 0x19c2004c005000e 0x4438801317b2 0x240b587950946) (w 0x260038003000a 0x240028bf1000d 0x4c0008672800f 0x21c2004c007000a))))) (q (q (w 0x4c00080230ce2 0x2fc400380050006 0x1cdc001c0050012 0xc00081cc800b) (w 0x160b58004800f 0x207c2ca8bd91041 0x128c0008811000e 0xc40a80050efa)) (q (w 0xc000806f0026 0xa6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h64 h76 h108 h110 h114 h116 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601695 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),Z2030,(R Z3312 u96 96)⟩,⟨⟨Z289,Z4132,Z289,Z289⟩,Z1319,Z2351,Z3645⟩,⟨Z528,(R Z1547 u96 96),Z2654,Z3883⟩,⟨(R u32 (R u16 Z796 16) 32),Z1814,(R u121 Z2939 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4063,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z2054,Z3339⟩,⟨⟨Z395,Z4156,Z395,Z395⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2414,Z3708⟩,⟨(R (R Z589 u28 28) u44 44),Z1598,Z2768,Z3911⟩,⟨Z923,(R Z1867 u116 116),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1168 85),Z2152,Z3495⟩,⟨(R u65 Z447 65),Z1429,(R u16 Z2444 16),Z3784⟩,⟨Z703,Z1712,Z2829,(R Z3930 u76 76)⟩,⟨Z968,(R u37 Z1907 37),Z3199,Z4007⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,Z1224,(R (R Z2219 u108 108) u123 123),Z3572⟩,⟨Z492,(R u32 Z1501 32),Z2594,Z3831⟩,⟨(R Z773 u80 80),Z1770,Z2866,Z3949⟩,⟨(R Z1014 u28 28),Z1983,Z3252,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),Z2042,Z3317⟩,⟨⟨(R Z296 u69 69),Z4137,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1326,Z2382,Z3656⟩,⟨Z550,(R u32 Z1559 32),Z2664,(R Z3895 u76 76)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1825,(R u121 Z2943 121),Z3972⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z2058,Z3417⟩,⟨⟨(R Z403 u80 80),Z4160,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1370,Z2418,Z3721⟩,⟨Z647,(R Z1603 u96 96),(R u114 Z2792 114),Z3917⟩,⟨(R u114 Z927 114),(R u37 Z1878 37),(R u121 Z3132 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R (R Z2168 u110 110) u122 122),Z3508⟩,⟨Z459,(R (R Z1446 u76 76) u96 96),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3791⟩,⟨(R (R Z719 u80 80) u110 110),Z1749,Z2839,(R Z3935 u76 76)⟩,⟨Z972,(R u101 Z1932 101),(R (R Z3209 u110 110) u122 122),Z4011⟩⟩,⟨⟨⟨Z177,Z4119,Z177,Z177⟩,(R Z1234 u96 96),(R u37 Z2278 37),Z3578⟩,⟨Z504,(R u32 Z1512 32),(R (R Z2618 u49 49) u59 59),Z3860⟩,⟨(R u32 (R u16 Z780 16) 32),Z1788,(R Z2884 u64 64),Z3954⟩,⟨Z1023,(R u101 Z1988 101),(R Z3262 u123 123),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),Z2046,Z3322⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,(R Z1337 u122 122),Z2394,Z3663⟩,⟨Z556,Z1566,(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u85 (R u65 Z873 65) 85),Z1841,(R u58 (R u57 Z2949 57) 58),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u121 Z2100 121),Z3433⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1384,Z2425,Z3742⟩,⟨(R Z666 u69 69),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2797 114),(R Z3921 u76 76)⟩,⟨Z941,(R u101 Z1889 101),(R u121 Z3144 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1200 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3514⟩,⟨Z472,(R u85 Z1481 85),(R (R (R Z2487 u80 80) u108 108) u110 110),Z3820⟩,⟨(R (R Z723 u80 80) u110 110),Z1753,Z2849,(R Z3939 u76 76)⟩,⟨Z982,(R u101 Z1938 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨Z186,Z4123,Z186,Z186⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3614⟩,⟨Z512,(R u32 Z1516 32),Z2639,Z3864⟩,⟨(R u32 (R u16 Z787 16) 32),Z1799,Z2889,Z3959⟩,⟨(R Z1038 u116 116),(R u101 Z1998 101),Z3293,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),Z2050,Z3328⟩,⟨⟨Z344,Z4152,Z344,Z344⟩,Z1341,Z2409,Z3670⟩,⟨(R Z560 u76 76),Z1592,(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z897,Z1845,(R u58 (R u57 Z2956 57) 58),Z3982⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),Z2112,Z3447⟩,⟨(R u65 Z437 65),(R Z1392 u123 123),Z2429,Z3756⟩,⟨(R u16 Z674 16),(R u101 (R u65 Z1692 65) 101),Z2806,(R Z3926 u76 76)⟩,⟨Z956,(R u101 Z1895 101),(R (R Z3182 u61 61) u64 64),Z4000⟩⟩,⟨⟨⟨Z156,Z4110,Z156,Z156⟩,Z1215,(R (R Z2196 u41 41) u59 59),Z3524⟩,⟨Z480,(R u85 Z1490 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3826⟩,⟨Z765,(R u114 Z1757 114),Z2853,Z3944⟩,⟨Z989,(R u37 Z1960 37),Z3239,Z4020⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4128,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1288,Z2336,Z3620⟩,⟨Z519,Z1543,(R (R Z2645 u116 116) u123 123),Z3875⟩,⟨(R u32 (R u16 Z791 16) 32),Z1809,(R Z2908 u116 116),Z3963⟩,⟨(R u21 Z1046 21),Z2017,Z3301,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),Z2031,(R Z3314 u96 96)⟩,⟨⟨Z290,Z4134,Z290,Z290⟩,Z1320,Z2353,Z3652⟩,⟨Z531,(R Z1550 u96 96),Z2655,Z3884⟩,⟨(R u32 (R u16 Z797 16) 32),Z1817,(R u121 Z2940 121),Z3969⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4064,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2055,Z3341⟩,⟨⟨(R Z400 u80 80),Z4157,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1366 u28 28) u59 59),Z2415,Z3712⟩,⟨(R Z639 u5 5),Z1599,(R Z2778 u50 50),Z3914⟩,⟨(R u114 Z924 114),(R (R Z1868 u108 108) u116 116),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4097,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3500⟩,⟨(R u65 Z449 65),Z1435,(R (R Z2456 u44 44) u64 64),Z3786⟩,⟨Z705,Z1723,Z2832,(R Z3931 u76 76)⟩,⟨Z969,(R u37 Z1908 37),(R (R Z3205 u110 110) u122 122),Z4008⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,Z1227,(R (R Z2220 u108 108) u123 123),Z3574⟩,⟨Z495,(R u32 Z1503 32),Z2613,Z3832⟩,⟨(R Z774 u80 80),Z1773,Z2869,Z3950⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),(R Z3258 u123 123),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2043,Z3318⟩,⟨⟨(R Z298 u69 69),Z4138,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1328,Z2388,Z3658⟩,⟨Z551,(R u32 Z1560 32),Z2665,Z3896⟩,⟨(R u21 (R u1 Z842 1) 21),Z1831,(R u121 Z2944 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2060,Z3424⟩,⟨⟨(R Z404 u80 80),Z4161,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1372,Z2420,Z3722⟩,⟨Z648,(R u32 (R u16 Z1609 16) 32),Z2793,(R Z3918 u76 76)⟩,⟨(R u114 Z929 114),(R u37 Z1879 37),(R u121 Z3137 121),Z3993⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1191 32),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3509⟩,⟨Z462,(R u21 Z1449 21),(R (R (R Z2484 u80 80) u108 108) u110 110),Z3792⟩,⟨(R (R Z720 u80 80) u110 110),(R u114 Z1750 114),Z2840,(R Z3936 u76 76)⟩,⟨Z979,(R u101 Z1934 101),(R (R Z3210 u110 110) u122 122),Z4012⟩⟩,⟨⟨⟨Z179,Z4120,Z179,Z179⟩,(R u121 Z1265 121),(R (R Z2299 u41 41) u61 61),Z3579⟩,⟨Z505,(R u32 Z1513 32),(R Z2619 u59 59),Z3861⟩,⟨(R u32 (R u16 Z783 16) 32),Z1796,(R Z2885 u64 64),Z3956⟩,⟨Z1029,(R u101 Z1995 101),(R Z3263 u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),Z2047,Z3323⟩,⟨⟨Z335,Z4149,Z335,Z335⟩,(R Z1338 u122 122),Z2399,Z3665⟩,⟨Z557,Z1572,(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1842 u44 44),(R u58 (R u57 Z2950 57) 58),Z3979⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u21 Z1144 21),(R u121 Z2102 121),Z3437⟩,⟨⟨(R u1 Z417 1),Z4165,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1389 u123 123),Z2426,Z3746⟩,⟨(R Z669 u69 69),Z1659,(R u114 Z2798 114),(R Z3922 u76 76)⟩,⟨Z944,(R u101 Z1890 101),(R u121 Z3150 121),Z3997⟩⟩,⟨⟨⟨Z139,Z4105,Z139,Z139⟩,Z1201,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3515⟩,⟨Z473,(R u85 Z1482 85),(R u121 (R u114 Z2516 114) 121),Z3821⟩,⟨Z761,(R u114 Z1754 114),Z2850,Z3940⟩,⟨Z983,(R u101 Z1941 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4016⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4124,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3616⟩,⟨Z515,Z1532,(R (R Z2641 u116 116) u123 123),Z3866⟩,⟨(R u16 Z788 16),Z1800,Z2893,Z3960⟩,⟨(R Z1039 u116 116),(R u101 Z2000 101),Z3295,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),Z2051,Z3333⟩,⟨⟨Z346,Z4153,Z346,Z346⟩,Z1358,Z2411,Z3680⟩,⟨(R Z562 u76 76),Z1595,(R u101 (R u85 Z2746 85) 101),Z3906⟩,⟨(R Z908 u50 50),Z1848,Z3052,Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2117,Z3458⟩,⟨(R u65 Z440 65),(R Z1393 u123 123),Z2432,Z3758⟩,⟨(R u16 Z687 16),(R u101 (R u65 Z1698 65) 101),Z2811,(R Z3927 u76 76)⟩,⟨Z959,(R u101 Z1898 101),Z3186,Z4003⟩⟩,⟨⟨⟨Z157,Z4111,Z157,Z157⟩,Z1218,Z2211,Z3525⟩,⟨Z481,(R u85 Z1493 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3828⟩,⟨Z766,(R u114 Z1758 114),Z2855,Z3945⟩,⟨(R Z1010 u28 28),(R u37 Z1970 37),Z3240,Z4021⟩⟩,⟨⟨⟨Z284,Z4129,Z284,Z284⟩,Z1305,Z2342,Z3632⟩,⟨Z520,Z1544,(R Z2646 u123 123),Z3880⟩,⟨(R u32 (R u16 Z793 16) 32),Z1810,Z2909,Z3964⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2023,Z3302,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),Z2033,(R Z3315 u96 96)⟩,⟨⟨Z291,Z4135,Z291,Z291⟩,Z1322,Z2354,Z3653⟩,⟨Z532,Z1553,Z2656,Z3885⟩,⟨(R u16 Z799 16),Z1818,(R u121 Z2941 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2056,Z3408⟩,⟨⟨(R Z401 u80 80),Z4158,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1368,Z2416,Z3716⟩,⟨(R Z642 u5 5),(R Z1600 u96 96),(R u114 Z2790 114),Z3915⟩,⟨(R u114 Z925 114),(R (R Z1869 u108 108) u116 116),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3501⟩,⟨(R u65 Z450 65),(R (R Z1441 u76 76) u96 96),Z2469,Z3787⟩,⟨Z714,Z1727,Z2837,(R Z3933 u76 76)⟩,⟨Z970,(R u37 Z1911 37),(R Z3206 u122 122),Z4009⟩⟩,⟨⟨⟨Z173,Z4117,Z173,Z173⟩,(R Z1230 u96 96),(R (R Z2221 u108 108) u123 123),Z3575⟩,⟨Z502,(R u32 Z1504 32),(R (R Z2615 u49 49) u59 59),Z3854⟩,⟨(R Z775 u80 80),Z1774,(R Z2880 u64 64),Z3951⟩,⟨Z1017,(R u101 Z1986 101),(R Z3259 u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2044,Z3319⟩,⟨⟨Z331,Z4139,Z331,Z331⟩,Z1331,Z2389,Z3660⟩,⟨Z554,(R u32 Z1562 32),Z2666,Z3897⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1839 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3975⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,(R u121 Z2093 121),Z3430⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1373,Z2421,Z3724⟩,⟨Z651,(R u32 (R u16 Z1614 16) 32),Z2794,(R Z3919 u76 76)⟩,⟨Z930,(R u37 Z1882 37),(R u121 Z3138 121),Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1197 32),Z2170,Z3510⟩,⟨Z463,(R u21 Z1455 21),(R (R Z2485 u80 80) u110 110),Z3811⟩,⟨(R (R Z721 u80 80) u110 110),Z1751,Z2841,(R Z3937 u76 76)⟩,⟨Z980,(R u101 Z1935 101),Z3211,Z4013⟩⟩,⟨⟨⟨Z180,Z4121,Z180,Z180⟩,(R u121 Z1268 121),(R u101 Z2313 101),Z3612⟩,⟨(R Z506 u76 76),(R u32 Z1514 32),(R (R Z2620 u49 49) u59 59),Z3862⟩,⟨(R u16 Z784 16),Z1797,Z2887,Z3957⟩,⟨Z1036,(R u101 Z1996 101),Z3291,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4056,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),Z2048,Z3325⟩,⟨⟨Z336,Z4150,Z336,Z336⟩,(R Z1339 u122 122),Z2401,Z3666⟩,⟨Z558,Z1579,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z883,(R Z1843 u44 44),(R u58 (R u57 Z2952 57) 58),Z3980⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R u85 Z1156 85),(R u121 Z2106 121),Z3439⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4166,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R Z1390 u123 123),Z2427,Z3747⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2799,(R Z3923 u76 76)⟩,⟨Z945,(R u101 Z1891 101),Z3155,Z3998⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,(R u32 Z1202 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3519⟩,⟨Z474,(R u85 Z1487 85),(R u114 Z2586 114),Z3823⟩,⟨Z763,(R u114 Z1755 114),Z2851,Z3942⟩,⟨Z984,(R Z1957 u110 110),(R (R Z3236 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4126,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3618⟩,⟨Z516,Z1533,(R (R Z2642 u116 116) u123 123),Z3868⟩,⟨(R u32 (R u16 Z789 16) 32),Z1801,(R Z2906 u116 116),Z3961⟩,⟨(R Z1040 u116 116),Z2009,Z3296,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4061,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),Z2052,Z3335⟩,⟨⟨(R Z352 u69 69),Z4154,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2412,Z3690⟩,⟨(R u16 Z566 16),Z1596,Z2753,Z3907⟩,⟨Z920,(R (R Z1865 u108 108) u116 116),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2135,Z3471⟩,⟨(R u65 Z441 65),Z1422,Z2434,Z3762⟩,⟨Z696,(R u101 (R u65 Z1703 65) 101),Z2814,(R Z3928 u76 76)⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),Z3188,Z4004⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,Z1220,Z2214,Z3564⟩,⟨Z484,Z1496,(R (R u114 Z2592 114) u122 122),Z3829⟩,⟨(R Z771 u80 80),Z1760,Z2856,Z3947⟩,⟨(R Z1011 u28 28),(R u37 Z1971 37),Z3241,Z4022⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,(R (R Z1309 u25 25) u28 28),Z2347,Z3635⟩,⟨Z521,Z1545,Z2652,Z3881⟩,⟨(R u32 (R u16 Z794 16) 32),Z1811,(R Z2910 u116 116),Z3965⟩,⟨(R u85 Z1060 85),Z2028,Z3304,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),Z2035,(R Z3316 u96 96)⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,Z1325,Z2355,Z3654⟩,⟨Z533,(R u32 Z1557 32),Z2657,Z3886⟩,⟨Z830,Z1822,(R u121 Z2942 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2057,Z3412⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1369,Z2417,Z3719⟩,⟨Z645,(R Z1601 u96 96),(R u114 Z2791 114),Z3916⟩,⟨Z926,(R (R Z1870 u108 108) u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122),Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R (R Z2167 u108 108) u122 122),Z3505⟩,⟨Z455,(R (R Z1445 u76 76) u96 96),(R (R Z2482 u108 108) u110 110),Z3789⟩,⟨(R Z718 u80 80),(R Z1737 u50 50),Z2838,(R Z3934 u76 76)⟩,⟨Z971,(R u37 Z1913 37),(R (R Z3207 u110 110) u122 122),Z4010⟩⟩,⟨⟨⟨Z174,Z4118,Z174,Z174⟩,(R Z1233 u96 96),(R Z2222 u123 123),Z3577⟩,⟨Z503,(R u32 Z1511 32),(R (R Z2616 u49 49) u59 59),Z3858⟩,⟨(R u16 Z778 16),Z1785,(R Z2881 u64 64),Z3952⟩,⟨Z1020,(R u101 Z1987 101),(R Z3260 u123 123),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4053,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),Z2045,Z3321⟩,⟨⟨Z333,Z4140,Z333,Z333⟩,(R Z1336 u122 122),Z2392,Z3661⟩,⟨Z555,(R u32 Z1563 32),Z2667,Z3898⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1840 u44 44),(R u58 (R u57 Z2947 57) 58),Z3977⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u121 Z2096 121),Z3432⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,Z1375,Z2424,Z3737⟩,⟨Z654,(R u32 (R u16 Z1620 16) 32),(R u114 Z2796 114),(R Z3920 u76 76)⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R u121 Z3143 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1199 32),Z2188,Z3512⟩,⟨Z471,(R u85 Z1475 85),(R (R Z2486 u80 80) u108 108),Z3816⟩,⟨(R Z722 u110 110),(R u114 Z1752 114),Z2842,(R Z3938 u76 76)⟩,⟨Z981,(R u101 Z1937 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨Z183,Z4122,Z183,Z183⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3613⟩,⟨(R Z507 u76 76),(R u32 Z1515 32),Z2636,Z3863⟩,⟨(R u32 (R u16 Z785 16) 32),Z1798,Z2888,Z3958⟩,⟨(R Z1037 u116 116),(R u101 Z1997 101),Z3292,Z4033⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,(R u21 Z1086 21),Z2049,Z3327⟩,⟨⟨Z343,Z4151,Z343,Z343⟩,(R Z1340 u122 122),Z2404,Z3668⟩,⟨(R Z559 u76 76),Z1591,(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨Z894,(R Z1844 u44 44),(R u58 (R u57 Z2953 57) 58),Z3981⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),(R u121 Z2109 121),Z3446⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1391 u123 123),Z2428,Z3752⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2803,(R Z3924 u76 76)⟩,⟨Z946,(R u101 Z1894 101),Z3158,Z3999⟩⟩,⟨⟨⟨Z151,Z4108,Z151,Z151⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3521⟩,⟨Z475,(R u85 Z1488 85),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3825⟩,⟨Z764,Z1756,Z2852,Z3943⟩,⟨Z985,(R u37 Z1959 37),(R (R Z3237 u59 59) u61 61),Z4018⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4127,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1282,(R Z2325 u110 110),Z3619⟩,⟨Z518,Z1536,(R (R Z2644 u116 116) u123 123),Z3873⟩,⟨(R u16 Z790 16),Z1808,(R Z2907 u116 116),Z3962⟩,⟨(R Z1041 u116 116),Z2011,Z3298,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),Z2053,Z3337⟩,⟨⟨(R u16 Z371 16),Z4155,(R u16 Z371 16),(R u16 Z371 16)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2413,Z3707⟩,⟨(R u16 Z576 16),Z1597,Z2767,Z3909⟩,⟨(R u114 Z922 114),(R Z1866 u108 108),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R (R Z2139 u41 41) u44 44),Z3475⟩,⟨(R u65 Z443 65),Z1424,Z2435,Z3763⟩,⟨Z702,(R u101 (R u65 Z1704 65) 101),Z2815,(R Z3929 u76 76)⟩,⟨Z967,(R u37 Z1906 37),Z3193,Z4006⟩⟩,⟨⟨⟨Z159,Z4113,Z159,Z159⟩,Z1221,(R (R Z2217 u108 108) u123 123),Z3570⟩,⟨Z491,Z1500,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3830⟩,⟨(R Z772 u80 80),Z1765,Z2859,Z3948⟩,⟨(R Z1013 u28 28),(R u37 Z1972 37),Z3245,Z4023⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,Z1317,Z2350,Z3641⟩,⟨Z522,Z1546,Z2653,Z3882⟩,⟨(R u16 Z795 16),Z1813,(R Z2911 u116 116),Z3967⟩,⟨(R u85 Z1061 85),Z2029,Z3307,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
