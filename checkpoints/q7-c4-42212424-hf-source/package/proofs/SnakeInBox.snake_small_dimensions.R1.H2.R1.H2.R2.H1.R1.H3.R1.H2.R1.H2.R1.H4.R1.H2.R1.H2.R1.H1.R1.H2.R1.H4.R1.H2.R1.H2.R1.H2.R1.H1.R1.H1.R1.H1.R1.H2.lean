import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2074029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454038577176) (lf 57349) (lf 57349)) (lf 106113677910173) (lf 139100905971885) (lf 9076870068535266164902)) (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 101716705222793) (lf 47833655336967) (lf 549504032302579762)) (node (lf 17044108140563) (lf 35737416605713) (lf 14027448463) (lf 3162371)) (node (lf 87421711769747) (lf 9076653869361651925158) (lf 8255135771) (lf 3260741))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773776) (lf 11732412989545260630046) (lf 131957033582792)) (node (lf 96217938927759) (lf 1417261) (lf 57729259987013) (lf 974951)) (node (lf 84023517438318590189256710) (lf 106114751766673) (lf 62127843385361) (lf 3244303)) (node (lf 103914654638229) (lf 833265998702641304) (lf 8389369885) (lf 3178845))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 56628540153895) (lf 35738356260913) (lf 62129856897071)) (node (lf 1204243) (lf 15906349229) (lf 181425459019852) (lf 1702428837122097210)) (node (lf 118209782145159) (lf 12148170899) (lf 132505178546321) (lf 3227941)) (node (lf 10805829775) (lf 35738222026805) (lf 1843359) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 9445602264933595545776) (lf 508966138500743216)) (node (lf 3556974613) (lf 12819226791) (lf 15906513101) (lf 9445872513899808129212)) (node (lf 88520954912905) (lf 9002857885867424759972) (lf 1761367) (lf 3309875)) (node (lf 35736342732825) (lf 95507501207548606221221916) (lf 53332488618016) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 106113677910161) (lf 1564735) (lf 62129454243913)) (node (node (lf 86321394720901) (lf 1835104) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 12027664488512367419398) (lf 2007251)) (node (lf 30238650343447) (lf 62125695639569) (lf 16040714383) (lf 3252619)) (node (lf 981871590655615122) (lf 9076653868811560468630) (lf 1794259) (lf 3211591))) (node (node (node (lf 11074183301) (lf 117658348077086) (lf 11074183301) (lf 11074183301)) (lf 1315075283132653572) (lf 106115691372719) (lf 68727060930637)) (node (lf 26939175854089) (lf 7315267629) (lf 468418346611163204) (lf 7986798647)) (node (lf 118207768879251) (lf 132504104607913) (lf 101553901283135817486237712) (lf 3326229)) (node (lf 8117288054694580748428) (lf 4094124059) (lf 139103053766813) (lf 3318163))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (lf 10847144907794660253702) (lf 292768064666468384) (lf 132507192058031)) (node (lf 10134659219) (lf 3288719375) (lf 14631420108) (lf 2056411)) (node (lf 13745439023113) (lf 1482805) (lf 712787) (lf 3211559)) (node (lf 7010483411371519295630) (lf 68723570860085) (lf 1761487) (lf 3219847))) (node (node (node (lf 79791760605869319544422404) (lf 117660629778496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 26940786663433) (lf 9445602263833815416992) (lf 9445818464107209818288)) (node (lf 83417800140907063963435012) (lf 16040452239) (lf 15906611405) (lf 1958079)) (node (lf 6789122479188201341064) (lf 9002857885867424645268) (lf 531472590289027094) (lf 3309885)) (node (lf 53330676293661) (lf 106115557187741) (lf 1884387) (lf 131951059927056)))) (node (node (node (node (lf 872488965) (lf 109961632350236) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 35738356211743) (lf 7584161865)) (node (node (lf 112710479093893) (lf 1884262) (lf 112710479093893) (lf 112710479093893)) (lf 385069) (lf 118210990497927) (lf 2023603)) (node (lf 47832447000599) (lf 97318524493969) (lf 62128917192783) (lf 3326211)) (node (lf 33537051025429) (lf 106115288719529) (lf 8389369947) (lf 3162443))) (node (node (node (lf 1543577607) (lf 131951999451166) (lf 1543577607) (lf 1543577607)) (lf 99517145063557) (lf 12953575599) (lf 139104396091597)) (node (lf 2951695242168969052172) (lf 7315365933) (lf 7969930299079227113608) (lf 2023607)) (node (lf 100615582834823) (lf 3691421747) (lf 132506252353743) (lf 3326231)) (node (lf 1302559) (lf 8254906427) (lf 139103053652125) (lf 3178861))) (node (node (node (lf 22541129293831) (lf 126455917625396) (lf 22541129293831) (lf 22541129293831)) (lf 127005338443943) (lf 35738154827808) (lf 16040911023)) (node (lf 1220629) (lf 7449468967) (lf 7315529805) (lf 68726792364093)) (node (lf 17593863946248) (lf 33538661720085) (lf 14430134419) (lf 3162411)) (node (lf 35736342749213) (lf 68723839311925) (lf 1008926177661403294) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 131954281152576) (lf 110511187370119) (lf 110511187370119)) (lf 468400752277372964) (lf 1459208065542299652) (lf 974931)) (node (lf 86321931657349) (lf 26941189333009) (lf 5436465223) (lf 17249050817)) (node (lf 7969822190145161576584) (lf 34638307581975) (lf 9076770979996205891734) (lf 3244351)) (node (lf 53330676293649) (lf 139100906021021) (lf 61029808136231) (lf 92369177608216)))) (node (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 11732417495893935570990) (lf 132506789404873)) (node (node (lf 25840603766799) (lf 138553901154406) (lf 25840603766799) (lf 25840603766799)) (lf 1433773) (lf 1035941177416278150) (lf 1859763)) (node (lf 30238650327047) (lf 132503030849681) (lf 62128917192781) (lf 3326217)) (node (lf 51129237020685) (lf 106115288703129) (lf 6510321693) (lf 3342667))) (node (node (node (lf 4764917767) (lf 105564391079976) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 12819292335) (lf 131957301805228)) (node (lf 7674638247921714299016) (lf 15906250925) (lf 8560262142083443753096) (lf 2056315)) (node (lf 118208171532435) (lf 3691405331) (lf 132506252353741) (lf 3244321)) (node (lf 17044242358287) (lf 12685107355) (lf 15101288607) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 109963377180726) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 106115557105825) (lf 508967238281003088)) (node (lf 29139004497941) (lf 11879702695) (lf 7315628109) (lf 68726725247036)) (node (lf 119307817394327) (lf 270245118056103956) (lf 6174687300) (lf 3309867)) (node (lf 53328528793625) (lf 33538661785629) (lf 53332488618016) (lf 98965710602256))) (node (node (node (lf 92919001325701) (lf 1638472) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 47834058006599) (lf 1007667)) (node (lf 810733705035423890) (lf 62125695688721) (lf 5302181903) (lf 141304224686305)) (node (lf 50029859676187) (lf 531454995955236886) (lf 123159866687688) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 106115557073053) (lf 4353927054535982366758) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 88521357598865) (lf 139100905971869) (lf 9076870067985174806694)) (node (node (lf 110512261177481) (lf 1753174) (lf 110512261177481) (lf 110512261177481)) (lf 128105521225897) (lf 56629748359175) (lf 2023669)) (node (lf 30238247673875) (lf 62126769446957) (lf 1695943) (lf 3187075)) (node (lf 102815008792731) (lf 9076653869361651925142) (lf 549489738181656602) (lf 3293509))) (node (node (node (lf 13221568645) (lf 100066161770526) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 106115691405495) (lf 131957033582760)) (node (lf 113810124972175) (lf 3288703013) (lf 40136939708425) (lf 974935)) (node (lf 84023517546408279781031942) (lf 132504104607917) (lf 62128917192721) (lf 3293455)) (node (lf 121506840682645) (lf 864792845361676440) (lf 105181121531399715726917660) (lf 3195229))) (node (node (node (lf 11208351879) (lf 131952670539816) (lf 11208351879) (lf 11208351879)) (lf 56627600613383) (lf 35738356260897) (lf 1648379043718676558)) (node (lf 1543675923) (lf 15906218125) (lf 1695949) (lf 2072827)) (node (lf 7895918115861830975622) (lf 12550856883) (lf 132506252353681) (lf 3309861)) (node (lf 10671579279) (lf 35738222026781) (lf 1794263) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 131953610063926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663461) (lf 9445602264933595545760) (lf 132507192107185)) (node (lf 1946329093) (lf 11745419407) (lf 14832738501) (lf 9335178535360133824700)) (node (lf 101715631349909) (lf 9002857885867424759956) (lf 64877025181766) (lf 3178813)) (node (lf 53328528777241) (lf 95509714830349899919622172) (lf 15101305049) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 35738356244535) (lf 62129454243881)) (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 8560118005452542083208) (lf 12027736546106405347334) (lf 2007219)) (node (lf 47830836387863) (lf 62126769446929) (lf 1712209) (lf 3260675)) (node (lf 981886983952629915) (lf 106115288719541) (lf 1794203) (lf 3227975))) (node (node (node (lf 13221666949) (lf 123155906297886) (lf 13221666949) (lf 13221666949)) (lf 1315079681447600132) (lf 106115691372703) (lf 68727060930605)) (node (lf 26940249612297) (lf 4094009381) (lf 468418346611163144) (lf 7986667575)) (node (lf 87421443301511) (lf 132503030800529) (lf 101553901350691461298487312) (lf 3227927)) (node (lf 8117414157133615939732) (lf 8254890043) (lf 139103322218701) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 109963242962996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144912193109417990) (lf 35738289143856) (lf 16175194319)) (node (lf 10403111059) (lf 7449485359) (lf 1679437) (lf 2056379)) (node (lf 18143619751945) (lf 33538661834789) (lf 745555) (lf 3227943)) (node (lf 1318945) (lf 68723570860061) (lf 14430101663) (lf 3277179))) (node (node (node (lf 84122371432583) (lf 123158187999296) (lf 84122371432583) (lf 84122371432583)) (lf 57727649128487) (lf 1613893) (lf 9445818464106941382832)) (node (lf 86321931657363) (lf 8781505959783715618958) (lf 14832738445) (lf 1153058960071049406)) (node (lf 7969714099905612644488) (lf 1499191) (lf 64877025083414) (lf 3326269)) (node (lf 35736342700049) (lf 139101174472891) (lf 1892455) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 35738356146207) (lf 7584161833)) (node (node (lf 112711552966797) (lf 1966192) (lf 112711552966797) (lf 112711552966797)) (lf 483373) (lf 127007083520135) (lf 2056419)) (node (lf 30238650327059) (lf 132503030849705) (lf 53331750412305) (lf 3350935)) (node (lf 51129237069845) (lf 106115288719513) (lf 6241869853) (lf 3244363))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (lf 99517413499013) (lf 12953575583) (lf 139104396091565)) (node (lf 2951695242168969035784) (lf 3984766962290204639244) (lf 8560226109437932765320) (lf 16577781975)) (node (lf 118207768879239) (lf 3959857203) (lf 123709085556937) (lf 3162395)) (node (lf 18144022454295) (lf 8254873627) (lf 1135030266232520908) (lf 3195245))) (node (node (node (lf 22541666164743) (lf 131953475846196) (lf 22541666164743) (lf 22541666164743)) (lf 100616656707719) (lf 106115691421873) (lf 1080995317645164718)) (node (lf 1677893651) (lf 4228243471) (lf 6241755205) (lf 68727664902236)) (node (lf 17593863929864) (lf 32988906012708) (lf 6241804357) (lf 3195179)) (node (lf 53328528793629) (lf 35738221912093) (lf 1843297) (lf 85771570872336))) (node (node (node (lf 110512261111943) (lf 138551351017536) (lf 110512261111943) (lf 110512261111943)) (lf 468396903785332744) (lf 112713432342661) (lf 974899)) (node (lf 99516339658901) (lf 62125695688745) (lf 7449747535) (lf 17248952545)) (node (lf 7969822190145161560200) (lf 279253416822489110) (lf 123709622509721) (lf 3277119)) (node (lf 87045020344130017658339344) (lf 106115557138605) (lf 4353927054535982596166) (lf 98966247473176)))) (node (node (node (node (lf 4630683653) (lf 131951865233436) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 11732417495893935570974) (lf 132506789404841)) (node (node (lf 9961593105863934074886) (lf 138554572243056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532077) (lf 1035945575865442438) (lf 1728691)) (node (lf 47832447049751) (lf 106114751766697) (lf 53331750395921) (lf 3178765)) (node (lf 51131384569877) (lf 101716973658265) (lf 68725987057693) (lf 3178833))) (node (node (node (lf 4765048839) (lf 109962437656616) (lf 4765048839) (lf 4765048839)) (lf 30239724216359) (lf 12819292319) (lf 138554371571884)) (node (lf 7674638256168252850316) (lf 12684992677) (lf 647245) (lf 8389615707)) (node (lf 118209782145171) (lf 11289668611578937106450) (lf 123709085556881) (lf 3277089)) (node (lf 279240771163602958) (lf 12819325083) (lf 1843415) (lf 3342701))) (node (node (node (lf 40133852209157) (lf 117659958689846) (lf 40133852209157) (lf 40133852209157)) (lf 127005875298439) (lf 141300197728433) (lf 508967238281003056)) (node (lf 1946361877) (lf 12819243183) (lf 6241755149) (lf 9445872513900345131228)) (node (lf 101715094462601) (lf 32988905898004) (lf 6174687252) (lf 3326251)) (node (lf 35736342749201) (lf 68723570810925) (lf 6510313504) (lf 100065222246416))) (node (node (node (lf 110511187370117) (lf 126457259802696) (lf 110511187370117) (lf 110511187370117)) (lf 128104447402149) (lf 56630151028807) (lf 811091)) (node (lf 810733704834072708) (lf 35737416605737) (lf 495439944778039310) (lf 141304224686273)) (node (lf 10404369013426501156891) (lf 531458844581478422) (lf 123159866687640) (lf 3178821)) (node (lf 87046201075363972919787536) (lf 139101174472877) (lf 9076870068535266394310) (lf 117657945423896))))) (node (node (node (node (node (lf 141838207991812) (lf 138548666662936) (lf 141838207991812) (lf 141838207991812)) (lf 106113677910169) (lf 139100905906333) (lf 1908841)) (node (node (lf 110512261243017) (lf 126458199326806) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 56630687948871) (lf 2056437)) (node (lf 47830433718291) (lf 35737416572945) (lf 13893165199) (lf 3195139)) (node (lf 120407194837147) (lf 9076626847213796245654) (lf 1810651) (lf 3342661))) (node (node (node (lf 10000375941) (lf 105563719991326) (lf 10000375941) (lf 10000375941)) (lf 29140078370853) (lf 106115691405471) (lf 131957033337000)) (node (lf 927837191354310790) (lf 4094042157) (lf 44535120453641) (lf 974903)) (node (lf 87421443301523) (lf 132503030833297) (lf 101553901350691461298487368) (lf 3326223)) (node (lf 121508719730837) (lf 4228358203) (lf 139103322218715) (lf 3277149))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 35738356162593) (lf 1648379043718479918)) (node (lf 3422740499) (lf 3288719399) (lf 1794253) (lf 16980599003)) (node (lf 1253401) (lf 12282388627) (lf 8265082710607389065360) (lf 3326245)) (node (lf 105014031999119) (lf 68723839311931) (lf 14698602655) (lf 3162491))) (node (node (node (lf 79791760533807327459983364) (lf 138550679928886) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 9445602264933595480224) (lf 9445818464107210014928)) (node (lf 3557007381) (lf 16040452263) (lf 15906480325) (lf 9445872510601273245884)) (node (lf 101715094446217) (lf 9002839869819446395028) (lf 47834259308566) (lf 3244349)) (node (lf 35736342732817) (lf 95509714816837451367415836) (lf 9445746396616225063072) (lf 1179664)))) (node (node (node (node (lf 9798992004) (lf 100066027552796) (lf 9798992004) (lf 9798992004)) (lf 88521223381137) (lf 35738356244511) (lf 7047274569)) (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 118211393167559) (lf 2023651)) (node (lf 30238247673863) (lf 91882494649641645491191824) (lf 53331750412361) (lf 3293443)) (node (lf 981886983952621714) (lf 101717107974313) (lf 1810525) (lf 3293511))) (node (node (node (lf 13221798021) (lf 1294366) (lf 13221798021) (lf 13221798021)) (lf 99517413531813) (lf 12953575607) (lf 1639371844329504812)) (node (lf 2951623176328392572936) (lf 3020201997) (lf 468418346611146760) (lf 2023655)) (node (lf 100615985504407) (lf 132504104607889) (lf 132505178595529) (lf 3277079)) (node (lf 8117414157133615939724) (lf 4228341811) (lf 123709890863261) (lf 3309923))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 35738289143840) (lf 16175194287)) (node (lf 12013723795) (lf 4228243495) (lf 5436448837) (lf 2072701)) (node (lf 17593863946260) (lf 33538661834773) (lf 679955) (lf 3309863)) (node (lf 18144022470681) (lf 35738221977645) (lf 1761439) (lf 3309947))) (node (node (node (lf 110510650499207) (lf 1572928) (lf 110510650499207) (lf 110510650499207)) (lf 26940786647049) (lf 5167980613) (lf 9445818463007429755056)) (node (lf 99516071190675) (lf 1450033) (lf 15906480269) (lf 17249050865)) (node (lf 7969822190145161576596) (lf 34638307680279) (lf 14564384919) (lf 3162431)) (node (lf 53328528744465) (lf 103916399665309) (lf 61029808365639) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 34638576148511) (lf 62129453998121)) (node (node (lf 918828891648401540) (lf 2064508) (lf 918828891648401540) (lf 918828891648401540)) (lf 483375) (lf 127008023044231) (lf 2056371)) (node (lf 47830836371475) (lf 106114751783057) (lf 53331750395977) (lf 3178761)) (node (lf 33537319477269) (lf 101717107875993) (lf 6510321741) (lf 3260747))) (node (node (node (lf 4764803079) (lf 98967321215016) (lf 4764803079) (lf 4764803079)) (lf 94569275629700) (lf 12819325111) (lf 132507057627309)) (node (lf 6493974569610265067656) (lf 11879686309) (lf 8560262138234951729288) (lf 16577781943)) (node (lf 118209782161559) (lf 3557187603) (lf 132505178579145) (lf 3244315)) (node (lf 18144022421519) (lf 4501284810151336230938) (lf 1008927827197264028) (lf 3244397))) (node (node (node (lf 40133852209159) (lf 138550545711156) (lf 40133852209159) (lf 40133852209159)) (lf 127005875314855) (lf 141300197744829) (lf 1974385)) (node (lf 1946329107) (lf 7449600047) (lf 7315497029) (lf 68727664902204)) (node (lf 88520954929301) (lf 32988906012692) (lf 6241804309) (lf 3244331)) (node (lf 18144022437905) (lf 68723839311917) (lf 53332555735073) (lf 86871082516496))) (node (node (node (lf 84122371432581) (lf 117661166649416) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277372936) (lf 13691822212) (lf 1007715)) (node (lf 99516071190661) (lf 35737416622097) (lf 5436465167) (lf 17248952513)) (node (lf 1269787) (lf 531458844581576742) (lf 119311441666201) (lf 3309887)) (node (lf 87046200935750735069642768) (lf 106115557138589) (lf 4353927054535982596134) (lf 100065759117336)))) (node (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 11732417495893935505438) (lf 128108608430249)) (node (lf 9961593105864873598982) (lf 1532079) (lf 1646665) (lf 9224480056518695862450)) (node (lf 47832446984199) (lf 97318390276241) (lf 62128917192777) (lf 3244301)) (node (lf 3394471143134332141580) (lf 106115288604825) (lf 8389369933) (lf 3293521))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (lf 56628003282983) (lf 12819226783) (lf 1957999)) (node (lf 7674638256168252850312) (lf 11611185293) (lf 745549) (lf 8389615675)) (node (lf 100615985488007) (lf 12282405043) (lf 132505178579089) (lf 3293473)) (node (lf 88521357615255) (lf 9224227824150620029082) (lf 1843407) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 123157516910646) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 141300197728417) (lf 4169459615997977296944)) (node (lf 29138736029701) (lf 11879702671) (lf 14027432133) (lf 9445872513900345131196)) (node (lf 119307280507017) (lf 103915996881045) (lf 5503483924) (lf 3178801)) (node (lf 53328528793617) (lf 68723570810909) (lf 53332488618016) (lf 105562780467216))) (node (node (node (lf 110512261111941) (lf 131954818023496) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824393) (lf 43435608825863) (lf 811059)) (node (lf 810733705035423876) (lf 26941055115281) (lf 14027448519) (lf 141304224555201)) (node (lf 10404369013426366930962) (lf 105015642742935) (lf 8255152219) (lf 3195205)) (node (lf 88521357631641) (lf 139101174472861) (lf 9076870068535266394278) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 86871887822876) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 9298010295745849426076) (lf 7584161895)) (node (node (lf 9887797121271134789636) (lf 131955757547606) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118009301034123428) (lf 56630151012359) (lf 2007267)) (node (lf 17044108140551) (lf 62126769446953) (lf 1958095) (lf 3227907)) (node (lf 102814874558611) (lf 9076653869361651826838) (lf 14832853147) (lf 3162439))) (node (node (node (lf 11074117765) (lf 109961766567966) (lf 11074117765) (lf 11074117765)) (lf 29139809902597) (lf 12953575611) (lf 1941613)) (node (lf 1187857) (lf 3288702989) (lf 44535120437257) (lf 7986798679)) (node (lf 100615582834835) (lf 106114751733905) (lf 101553310987325458780586000) (lf 3178773)) (node (lf 6936696433977169445004) (lf 4094124083) (lf 123709890977949) (lf 3342685))) (node (node (node (lf 13355901063) (lf 100067638165556) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 35738221944865) (lf 16175194343)) (node (lf 3025491222364862709779) (lf 4228259887) (lf 1794255) (lf 16980598971)) (node (lf 18143619768341) (lf 12550824083) (lf 1728595) (lf 3162407)) (node (lf 12819095695) (lf 33539064504349) (lf 1794207) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 109964048269376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727112241189) (lf 9445602264933327044768) (lf 9445818464107210014896)) (node (lf 3556941829) (lf 12819226767) (lf 13758931085) (lf 2105535)) (node (lf 119307817394313) (lf 9002857884217955877012) (lf 64877025181718) (lf 3277117)) (node (lf 53328528777233) (lf 106115557187765) (lf 23757373539) (lf 126453501706256)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 35738356211759) (lf 7047274537)) (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034107016) (lf 127008023060679) (lf 2023635)) (node (lf 47830433718279) (lf 106114751783081) (lf 62127843434569) (lf 3318163)) (node (lf 1286173) (lf 101717107974297) (lf 6510321755) (lf 3342663))) (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 106115691307167) (lf 1639378441399271468)) (node (lf 2951695233922430500872) (lf 7315234853) (lf 8560262142083443769540) (lf 2023639)) (node (lf 118208171548823) (lf 1466419) (lf 114912858284177) (lf 3293463)) (node (lf 8117414157133615890572) (lf 4228341787) (lf 139103322218653) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 1474612) (lf 13745036271623) (lf 13745036271623)) (lf 96218610196615) (lf 35738289045536) (lf 16040911055)) (node (lf 7748434236364146507923) (lf 3154436111) (lf 6241787981) (lf 68727731888189)) (node (lf 13745371906056) (lf 29140480991253) (lf 5839151123) (lf 3326247)) (node (lf 18144022470673) (lf 35738221977629) (lf 1695903) (lf 3342715))) (node (node (node (lf 92919001325703) (lf 126456722931776) (lf 92919001325703) (lf 92919001325703)) (lf 216195324652584968) (lf 4899512325) (lf 1007735)) (node (lf 99516339626131) (lf 35737416622121) (lf 1695823) (lf 17249050849)) (node (lf 7969822186296669536392) (lf 30239992635415) (lf 14430036119) (lf 3211583)) (node (lf 53330676293657) (lf 139100906021045) (lf 56631493189671) (lf 86871619387416)))) (node (node (node (node (lf 4630585349) (lf 1277980) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 34638307647519) (lf 7047028777)) (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 163831125229612) (lf 963883583378350214) (lf 1859795)) (node (lf 47832446984211) (lf 132504104607919) (lf 62127843418185) (lf 3211529)) (node (lf 51129505521685) (lf 106115288703145) (lf 8389402717) (lf 3293515))) (node (node (node (lf 2617434119) (lf 100066832859176) (lf 2617434119) (lf 2617434119)) (lf 98967590576260) (lf 12819325087) (lf 139104127393965)) (node (lf 7674566190327676371080) (lf 12685025453) (lf 8560262142083443769480) (lf 16577650871)) (node (lf 100615985488019) (lf 3959873587) (lf 114912724066449) (lf 3211553)) (node (lf 34636831121431) (lf 12819341499) (lf 1843419) (lf 3260781))) (node (node (node (lf 40134925950983) (lf 105565330604086) (lf 40134925950983) (lf 40134925950983)) (lf 127004935774343) (lf 141300197744817) (lf 62129722499121)) (node (lf 3556941843) (lf 4058562945784431820814) (lf 5167947789) (lf 68727664771132)) (node (lf 101715094462613) (lf 29140413874196) (lf 6241689621) (lf 3260715)) (node (lf 35736342749209) (lf 68723839311901) (lf 6510313552) (lf 92368640737296))) (node (node (node (lf 110510650499205) (lf 123158724870216) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277356552) (lf 1630279) (lf 1007699)) (node (lf 99516339626117) (lf 62126769446959) (lf 7449731143) (lf 17248821441)) (node (lf 32437673631771) (lf 531458844581576726) (lf 123709622395033) (lf 3326271)) (node (lf 87046201075363972919820312) (lf 139101174472885) (lf 4353900032388126785574) (lf 105563317338136)))) (node (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 11732417495893667069982) (lf 132506789159081)) (node (lf 87420906365063) (lf 12483674284) (lf 44535120453701) (lf 16980549813)) (node (lf 84022336846697872777953286) (lf 132503030833321) (lf 53331750363153) (lf 3211535)) (node (lf 3394471143134332092428) (lf 864792845495992488) (lf 6241755165) (lf 3342673))) (node (node (node (lf 11208302727) (lf 1376296) (lf 11208302727) (lf 11208302727)) (lf 30239321546759) (lf 1581121) (lf 62129856897103)) (node (lf 7674638256168252833928) (lf 15906218149) (lf 745551) (lf 8255135803)) (node (lf 118209782210711) (lf 12550840499) (lf 132506252353737) (lf 3178789)) (node (lf 10805829783) (lf 1548349) (lf 15101190303) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 1490998) (lf 40134926016521) (lf 40134926016521)) (lf 1035927981531652230) (lf 7121298999747529801888) (lf 508967238012370992)) (node (lf 1677893637) (lf 16040468655) (lf 14832771277) (lf 9445872513900345000124)) (node (lf 119309428007063) (lf 6936804533563976614036) (lf 6174572564) (lf 3244337)) (node (lf 53330676293663) (lf 68723570745373) (lf 6510215200) (lf 109960827043856))) (node (node (node (lf 92919001391241) (lf 138551887888456) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 56630687899719) (lf 679987)) (node (lf 1237015) (lf 62125695672361) (lf 1712335) (lf 1157563658807279808)) (node (lf 10404369013426501148690) (lf 7010591510958326464662) (lf 6241869851) (lf 3227973)) (node (lf 88521357631633) (lf 103915996946589) (lf 9076843046387410583718) (lf 1245208))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158a44ec4110899 0x12142b1489f88fe 0x218430388629143 0xdfc34883869147) (w 0xd7c345836886ff 0x3dc11983ff06bf 0x229619e8382870f 0x229e07b823106bd)) (q (w 0x69a454c5490acd 0x1562455c2bb057a 0xa7a456c6d30cee 0x1592457c4270862) (w 0x1b822b2c56b0ce2 0xd522b5c6e50d0a 0x1b86198868581c2 0x1b962fb867d06f1))) (q (q (w 0xe22458c0e10299 0xa7c21c86eb05ca 0x22ce2b583f1080a 0x22d634886990bf9) (w 0x6a40d783b90319 0x16fc2dc84c88773 0x19cc33f85668b73 0x22e62db84c8916f)) (q (w 0xcc41bb48bb8b7a 0x3245fc11b117b 0x32460c0ed01ea 0x5c2461c1250256) (w 0xe6441c48c5840e 0x10bc14f48c78736 0x8140b84425884a 0x1b0c37886de9193)))) (q (q (q (w 0xbae32682ea9197 0x1b7a3dbc7bf0f6d 0x1a7c46548cd8d86 0x100436f48cf87ee) (w 0xa7a468c6ef0d86 0x10ec1bf48d3887a 0x1ac421d838291ab 0x20e41ca885691af)) (q (w 0xe4c1ce883691b3 0xe443fb48d991b2 0x236e46c87f50fe2 0x16062c083b302fd) (w 0x15c246ec8d710ad 0x15dc43548df891e 0x1b0c36e48e190ce 0x239637788cc91c7))) (q (q (w 0x722473c20f100d 0x8b414f48e983fa 0x23b6348836291d7 0x2022477c31b053d) (w 0xdd2478c80f073a 0x11a2479c2d3059e 0x14fc2f248f58652 0x20442bb881491ef)) (q (w 0x23ee198835691f3 0x23f62c686270dc5 0x20d2387c70f0e5d 0x1cbe4638849073a) (w 0x13043ac87a90f2d 0xd041b148c7852e 0x2406194846091ff 0xd7a481c4910019))))) (q (q (q (q (w 0x10cc2334905845a 0x1c4c3ad4907840a 0x1ac41c1475b852e 0x100c34f86de9213) (w 0x10e4319829e9217 0x1b1c14f490d886a 0x2446204844e921f 0x211a395c7c30e55)) (q (w 0x20da489c835072a 0x244e489839b071e 0x245640483951019 0x137625a84dd096d) (w 0xa7a398c7130e61 0x18c42b54917856a 0xd1400649198b62 0x247620183629237))) (q (q (w 0x21aa48fc435053d 0x20aa490c211041e 0x15aa491c21103fa 0x15242ae49258c4e) (w 0x1a3c34d8384924f 0x24ae35883849253 0xa5a496c67f0ab9 0x95c14647598eb2)) (q (w 0x16bc485492f8c3a 0x124c48d83849263 0x1b6a48dc2550d6a 0x22ce45989338d16) (w 0x24d618d822d051d 0x19b6319831f0cd9 0x24de09981290019 0x24e610780f302e5)))) (q (q (q (w 0x24ee49b88c31051 0x247249ec6b70709 0x3248ec33d0d3e 0x11a249fc131024e) (w 0x5aa4a0c20f07fa 0x2040b849438102 0x3fc068816e928b 0x25260788172928f)) (q (w 0x1fba4a5c67f06a9 0x1f0c383494d83be 0x25460028755129f 0x254e1f78401053d) (w 0x1304002894f0f25 0x25561988352929f 0xdd24abc7c30f25 0x101414f49598662))) (q (q (w 0x1c4c38843f187e2 0x1c4e1a1869c8e23 0x247247fc0ef11fd 0xd0c14f495b81de) (w 0x257e07b891c92bb 0x25862cc80e50ab5 0x11924b1c42308c5 0x259e0e58965877e)) (q (w 0x13224b4c51d0bc1 0x19ac33384fd0c6a 0x25ae2a4855a89fb 0x25b633582b90cc9) (w 0xa7a45fc6ab117d 0x18ac36a496f8d96 0x25ce29185de92e3 0x124bac0db1015)))))) (q (q (q (q (q (w 0x1182383c7090e0e 0x156a384c2e105b2 0x18ea4bbc3570cfe 0x25e6333866b09c2) (w 0x1b5a4bdc3bf0dad 0x3fc0a6497d87a2 0x260626a86d292ff 0x260e12c895d0705)) (q (w 0xa7a4c2c33d06c1 0x1854255498784a2 0x38447d49898a3a 0x25464a882969317) (w 0x25f41e8867906a9 0xa5a4c6c0e112fb 0x19f41ba47558eaa 0x156c33b86d2931f))) (q (q (w 0x1e4e3c984c09323 0xa7a4c9c3e7053d 0x1b5a1f6c3ff07da 0x265e2ac89958cee) (w 0xd8a4ccc92d06ad 0x3841ab499b8576 0x25d60708974933b 0x267e28e85230fbd)) (q (w 0x26860f781e3101d 0x124d1c5950ab1 0x156a380c7030e02 0x16642ed47038b32) (w 0x269e0868150934b 0xdca4d4c6c30dd5 0x20321b9c37b0ce6 0x42c411437b8b32)))) (q (q (q (w 0x26ae33f83788ce7 0x2fa4d6c0dd02a5 0x2ea4d7c08d063a 0x19e436b49b1811a) (w 0x1cca4dac3551367 0x60406747338f8e 0x26e60728354936f 0x1b524ddc41112b1)) (q (w 0x2d2315c62b07b6 0x2140b949bd85c6 0x27061828450937f 0x199a4c9c3f31325) (w 0x2924e1c66b09c2 0x18413a49c585c6 0x11a419088ae938f 0xad41b049c988c6))) (q (q (w 0x272e15c86dd0d2a 0x231a4e6c5a10ab5 0xa7a0bcc17702f2 0xfa414f49cf8ca2) (w 0x27462338463056e 0x1adc09d85510ae1 0x11a415a835e93a7 0xfa41fc829e93ab)) (q (w 0x237646e882493af 0x23723bec7c90ef9 0xd8246ec0ff0216 0x276614d833f046a) (w 0x276e02380490709 0xe0c4ed82e104b9 0x277609a8571070a 0x275a4efc31708cd))))) (q (q (q (q (w 0x278623384690852 0xc5c14f89d712c5 0x17924b1c9e10646 0x972299c5ab0a66) (w 0xe041c182d90262 0x279603d894893c7 0x279e0b8801f02d9 0x119a4f4c0f306bd)) (q (w 0x1a541b149eb85b2 0x15742c680d10dbe 0xae423449ed8ab2 0xc8c14f49ef8c72) (w 0x118c23484230852 0x27ce12c838093e3 0xe024fac1830779 0x324fbc6b1085a))) (q (q (w 0x841af49db93b6 0x1ac445249f9803e 0x27f637b846293f7 0x27fe30b860f10f5) (w 0x24c2500c57302e1 0xb6c48b4a038dfa 0xd8c1b4833f122f 0x1a8c454436988d2)) (q (w 0x1a1c34c8360940b 0x148629084ac940f 0x2826343869906c9 0x119c505c2df0dd5) (w 0x13842f24a0d915e 0x1c4638880048bcb 0x283e1df840908c5 0xe02508c3171325)))) (q (q (q (w 0x224a4f5c42913d6 0x96c1c24a138c26 0x119c2148992942b 0x46c4184a1788d2) (w 0x27c05e4a1990c6 0x247e21c891e9437 0x10e437582e50701 0xe1250ec6b10d86)) (q (w 0x287e19e88a505c2 0x22924f9c6b513e5 0x266c1b24a218d6a 0xc1c18287e89337) (w 0x289616c837e9447 0x289e358891f1149 0x254a4fdc42d13f5 0x1baa514c33d143a))) (q (q (w 0xc2444d4a2b92de 0x15244e64a2d8fd6 0x28c635889a8945f 0x28ce1fd83eb053d) (w 0x101a51ac0e51399 0x26a2203c299053a 0x1baa51bca3305be 0x28942334a398d2a)) (q (w 0x10ac1bf4a258852 0x1f7418488709477 0x13044ab877e947b 0x28fe314895788e2) (w 0x290630b861310f9 0x290e19e812d11ad 0x2916419811b10c9 0x27c650b8a1113e1))))))) (q (q (q (q (q (q (w 0x28461f9832308d1 0xda61fb836908c5 0x285e01382bd0469 0x27ea021c0431389) (w 0xe3c52149c58716 0x234634f88d093f7 0x24ba49cc3991271 0xe5c49a492f80e6)) (q (w 0x227e353889e926b 0x272a450c6a71141 0x1ad44c149cb8802 0x237608888dc9307) (w 0x22ca51bc45b146d 0x1a7c4f648b38d86 0x1c36386800493db 0x12382c7050009))) (q (q (w 0x1d4414b40058e16 0x1d463a982968e17 0xcea14bc757052d 0x1e44260433b8ec2) (w 0x1d5e3ca84c08ea7 0x13023b0c7970981 0x1ebc2f344c18f32 0x1e563d685e68f23)) (q (w 0x1b022f3c7ab0bcd 0x1f3c36047978f96 0x1eae3e686c08f33 0x1db2360c7c50d81) (w 0x1f1c3a3476d8f8e 0x1e1e3e387868e8f 0x1d4a385c7c70e15 0x1f1c2f347538f8e)))) (q (q (q (w 0x1b063e386c08bcf 0x1eca3d1c7c90f45 0x1f2438247ad8f92 0x1d463e487508e0b) (w 0x1d2a3a0c7c30e81 0x1f0c3bf474b8f86 0x1e2e3e1878a8eff 0x123c0c7bf0f01)) (q (w 0x1efc14b40058f7e 0x1d5e3df8756852f 0x1cf2391c7a90e45 0x1ea43c1473d8f52) (w 0x1e363d4878c8f07 0x1c323cec7a90f39 0x1ea43b0470d8f52 0x1dde3bc87768ec3))) (q (q (w 0x1d12392c7790e49 0x1de43a747458ef2 0x1c663bc87188e9f 0x1daa394c7790e51) (w 0x1a7c4e5476b8ef2 0x1ea64c1837e8ef3 0x2772229c453146d 0x1ac445947af8d6e)) (q (w 0x1efe30b88788f67 0x1f0e19a833312a1 0x1f16208811b06ed 0x1f1e12a86b50bfd) (w 0x24bc14582b5046d 0xd523e4c2570c3a 0x247c48447cb8662 0x1f3e1e784508f9b))))) (q (q (q (q (w 0x22ce29f861f096d 0x2146425847f10a1 0x24be30d86470ccd 0x15942a784810e0d) (w 0xc2c227454f8ace 0xd9611883649307 0x21e24e5c69f067a 0x94c00649dd8c22)) (q (w 0x209c2088858946f 0x191c12a85fc9487 0x29262188466948f 0x119a229ca3308a6) (w 0x114c2314a4b8852 0x2936197837688a7 0x2fa527c1ef12d1 0xa41b04a518a16))) (q (q (w 0x27664ec833f0053 0x294e1af8a17035d 0x29562a6854b129d 0x18e252bc51d0959) (w 0x14c52a4a59857e 0x29662748a5894b7 0x243a496c92d06a9 0x243e2b586df0572)) (q (w 0x297611e824312a1 0x26a4313863d0cb5 0x27641b14a5f91c6 0xc5414f49d9867e) (w 0x40c3834a618642 0x144428c84c094c7 0x178447e866094cb 0x299e19f89f491fb)))) (q (q (q (w 0x11945308a698d8e 0x29b61b8827494d7 0x114252fc6af14bd 0x29542ad4a6f860e) (w 0x29c62ea85110a32 0x52e02c80530296 0xd042a88139019d 0x1f6a09cc0ef0302)) (q (w 0x143964a7394c2 0xdc091c12314eb 0x54413a80df01a6 0x16452d4a7782a6) (w 0x166406d81530ab6 0x1f6c109880c94f3 0x29341b34a7994f2 0x18ba526c0d1028e))) (q (q (w 0x157a53dc7610f72 0x4343884a7d89aa 0x54c0a880df01a6 0x40c069814c94ff) (w 0x16402987109503 0xdda53fca8114fe 0xe0a541c1030672 0xcf41c5813f0856)) (q (w 0x41c3884a858d6e 0x2a2606f80d3150f 0x29de0a9815114ee 0x29cc4068a691045) (w 0x7b423184650716 0x29a60e581e303b2 0x20b2539c24b04e1 0x2a360ec8a8b8b9a)))))) (q (q (q (q (q (w 0x2994547c58f0bb5 0x19842c689249523 0x29fc54849258bc2 0x2a5631388e29527) (w 0x106e20d8295083d 0x1c44069814d0202 0x1ddc53b805900a6 0x2a344928a911526)) (q (w 0x1a7c52f441f887e 0x29c400e855e8eef 0x9d4111823f149a 0x52e2ea814b04ee) (w 0x1a7c0a58a950cc1 0x156406f84708297 0x2492526c54b0ab6 0x52e352814b1526))) (q (q (w 0x297e21684331045 0x532534c1d914d2 0x1c44538c0d30202 0x299453b805900a6) (w 0x1ddc52f8a77951e 0x107c0a58a69124a 0x52e30986f11106 0x53220fc4e90c71)) (q (w 0x7bc43647778212 0x23f453b8a8a924b 0x29a634f86c3124a 0x2a56068822306cd) (w 0x220a54bc5cd1049 0x249447e8a9314d2 0x184c0a5869f0d86 0x1d9e14b87668297)))) (q (q (q (w 0x7fc40748fd87ca 0x2a4e1e9845094d3 0x17da534ca690fb9 0x13a436f4a998482) (w 0xefc228886c9537 0x52c1fb84031342 0x2a7611f83788297 0x2a7e0448077017d)) (q (w 0x119250dc06d1435 0xe2c22f4aa18866 0x132429780be9547 0xe0a552c08900ee) (w 0x2a144064aa78716 0x217a4d0c1e31342 0x220a554c86d150a 0x10ac5514aab951a))) (q (q (w 0x2ab628c85e09547 0x11a2557c58d1195 0xbb442f838b0de2 0x14c08381509563) (w 0xc1c558886c9567 0x2ad607f89c49563 0xe2c1b180d1029a 0x144428c8a79067a)) (q (w 0x1a7c1848aaf0bc2 0x29e61838ab110da 0x29e453f8a910bbd 0x296a53ccaab0296) (w 0x157c00884d70a22 0x67c2f081530ab6 0x100c407859901b6 0x2aac53c83bf07ee))))) (q (q (q (q (w 0x298a008c14b060e 0x8043ea414b821a 0x6340d6419f8426 0x7644d0880694b7) (w 0x165c2f049a183c6 0x1c2c3b183e094c7 0x117c1c5885e94f3 0x2a460e581d914be)) (q (w 0x2072555c42d08bd 0x1b4a516ca2d0426 0x165c35e85e10cae 0x34c3838755145a) (w 0x53402c805301b6 0xbfc179865502a2 0xe2c555885f156a 0x441768a9110be))) (q (q (w 0x36c4bf8a1e945b 0xe2c1fa881d1326 0x178432b86d89523 0x217c35b8a910b2e) (w 0x28b41fa89a1077e 0x27c00649a18022 0x1b4c35d8a64945b 0x22542cb85e10cae)) (q (w 0x205a32bca8d14fe 0x269440b4a9183c6 0x2682558ca91155f 0xc1c43680110cae) (w 0x268614b87728caf 0x2ade1d28ab5883a 0x20b255cca650bbd 0x2ae253bcaa914ee)))) (q (q (q (w 0x29dc53f8785149a 0x165c2f0851d0a32 0x195c0088a8d112a 0x176a32bc43f0c26) (w 0x2254492c597124a 0x1b5a008c0110cae 0xf2e1e586578d7a 0x220a526c70d0e85)) (q (w 0x1bc447140118022 0x156c33f837494ef 0x54401b827294ff 0x18cc4574a8d80a6) (w 0x2aee1008aa09553 0x2a8255ec5cd104d 0x1c2c3ae4aa18dea 0x1d4c3cd475d861a))) (q (q (w 0xd8a560c529157f 0x32561c33d0716 0x2b1e0a08ac58276 0x2b2616382c506e5) (w 0x1b62565c2c706e9 0xf1432b4acd854a 0x2b461048aa0959f 0x17da569c2011541)) (q (w 0x37c0a94ad58072 0xfd440e4ad780b2 0xdc56a4ad987ee 0x2b6e2e6883295ab) (w 0x261256ec6470cd5 0x2b7e1c5869f07ee 0x1182570c5c90991 0x18cc2124ae3885a)))))))) (q (q (q (q (q (q (q (w 0x2b9e3ad87ba95cb 0x2ba637686f110e1 0x2ba444d86f510e5 0x186424785fa95d3) (w 0x10ec4194aeb8c8e 0x2bbe2e6882295db 0x103422683a90375 0xea655987070eaa)) (q (w 0x177a553c33d154d 0x48c26083a909ea 0x3227ac1ef0e22 0x18cc11a402d805a) (w 0x28b405e4ab38ad6 0x20b402681ff153e 0x304069810102a6 0x2a3454a8152945b))) (q (q (w 0x15045164a8d80a6 0x34c0a9806110f2 0x20b227acad709ea 0x2e40ff80970752) (w 0xd9c2a08a17017e 0x18406880d310f2 0x13d40a8814d009a 0xbec3f28ad7151a)) (q (w 0xbb4130830505de 0x100c2c785950d3e 0xcf444a8599102e 0x257c559409790be) (w 0x21b41c58adf0df6 0x1634130885f012e 0x22542cc88170806 0x1e542aa8680812f)))) (q (q (q (w 0xeac134824102a6 0x102c19b844d06ea 0x9a617d82ef0eb2 0x9a21b3c053134d) (w 0x2a041b3870d0d4a 0x232c436426995ae 0x205c201809704d2 0x225434f858d0b32)) (q (w 0x15ac5728a6a812f 0x20b43f284030df6 0x7640f6881710da 0x25c0e581e303de) (w 0x224c2c68597112a 0x7bc2ed40978022 0xd9e1548acc84d3 0x2a821d4c5c30991))) (q (q (w 0x76440b882d07ea 0x21b42ed81cb03c6 0xbb4449809704d2 0x1adc55340978022) (w 0x1abc323860089eb 0x269e37a84648aab 0x238a516c413089d 0x29ae34f84010c66)) (q (w 0x7bc540c5970bb5 0x233637688cc951b 0x2a3444a4a958d3e 0x7bc22883bf152a) (w 0x2ace2c685da954f 0x7bc0088893154e 0x22b204bc86d012e 0x2252553c4cd09a2))))) (q (q (q (q (w 0x2acc4678acd9502 0x1d843dc862c95bf 0x2bc63c5879295cb 0x150454f8a1b0019) (w 0xfd41968aa09437 0x7b440b882d0fca 0x2b7c0e581e303b2 0x460088893012e)) (q (w 0x2a544d482e112a5 0x191c54088950dda 0x284c30286b30aaa 0x1efc3078891091e) (w 0x7fc50d40978022 0x25e55980968aab 0x1f9409c832d1435 0x7b440b886d105a))) (q (q (w 0x72c0f181ef03b2 0x4450987bf012e 0xbbc17d87588023 0x192412c85fc812f) (w 0x286e3768a6a8273 0x1082008c0111105 0x8e413947738ee6 0x2b7e0c885829543)) (q (w 0x28aa579c54b0ab1 0x1bd41918317115e 0x186432389c29457 0x2bd637a86471456) (w 0x235a324c6490c01 0xc5c14f4af7827e 0x29ac4574af98646 0x2bee109846894d7)))) (q (q (q (w 0x132257ec59710c9 0x1aa454c448d891a 0x2bfe53285e09533 0x2c0626e84750969) (w 0x8e25b8023095d 0x12c2014c02906c5 0x11ce03b84730a6e 0x6ba581c33d15ed)) (q (w 0x10f43754b05811e 0x1ae44bd4b078c9a 0xbd617a8a2c92f7 0x542516c0db1399) (w 0xc4c14f4b09894a 0x10441bb4b0b863e 0x1e0c3dc4b0d8212 0x6c587c62d08e2))) (q (q (w 0xdd2588c55b0562 0x2c4e354840f048a 0x52c58ac24706f1 0x2c5e3ac87550e1a) (w 0x177c27984f10be5 0x2c6e12683809633 0x291a575c6af15d5 0x1aa458b4a478c36)) (q (w 0x140c2b78496962f 0x1cb408f4b1d808e 0x147c2ef4b1f800a 0x7a44d24b2183da) (w 0x2c9607983629647 0x5ca593c0710019 0x2752594c07b01ea 0x275637b88af07e6)))))) (q (q (q (q (q (w 0x114a1b4c69f06d1 0x1bf4229c42d0d62 0x1ad450a4b2b843a 0x2cb609a816c942b) (w 0x1bdc2168a2513a1 0x1ab43238a2a93a3 0x11843318a76944b 0x198e4d4864d1466)) (q (w 0x26a2229c6f108a5 0x14742ef4b2f8de2 0x4d449485709663 0xfe450689d69253) (w 0x18fc23d85f2941b 0x2cd607f816e9667 0x284459bc8af08c5 0x2cee08d8a049673))) (q (q (w 0xf60b6803d02e5 0x2cf6380877b08e1 0xe0a59fc08d017d 0x1bc42314b41885a) (w 0x202421683fd041e 0xfe422f4b43908a 0x2d1e3088842968b 0x177a11ac23506bd)) (q (w 0x4f40064b4983be 0x3bc0064b4b826e 0x1a9e35388a8969b 0x27da331ca6b0cc5) (w 0x96612c86511472 0x1c4251cc04504b9 0x153c5a7c105021e 0x11822a7c7930982)))) (q (q (q (w 0x1d043c94b518572 0x2d5616c825c96a7 0x11425a6c0f71699 0x15a25abc3d506ce) (w 0xe5c47a4b598222 0x118c1dd891691eb 0x1a941bb43bb88d2 0x3640a64b5b8662)) (q (w 0x2d760f7814c81b3 0x2d7e06d85990abd 0x176a5b0c1dd12e5 0x2441dc4b6383a6) (w 0x2d9635985708123 0x5b25b3c3fd0ad5 0x237a5b4c39d040a 0xeec1af48df8d66))) (q (q (w 0x2dae36189308777 0x15c2583c6c3160d 0x80c4a14b6d8a06 0x2dc603f816896df) (w 0x77c2ed4b738406 0x2dde182844e96eb 0x2de620881df089d 0x25ca5bdc3cf06a9)) (q (w 0x19e41bb4b7d83da 0x109422f4b7f8d4a 0x17962f2856a9703 0x33a5c1c3310d01) (w 0x4a407683410aa2 0x2e1e16d8668970b 0x12c25c4c0d102d5 0x123c3004b8b80f6))))) (q (q (q (q (w 0xf544b846b38d66 0x2e36183865e92e3 0x2fa5c7c55111bd 0x19aa29ec53d011e) (w 0x1bb4583452d8a5a 0x83c07981aa960f 0x2e4e12b828a9723 0x12e25cac23904e9)) (q (w 0x9541454b978a7e 0x2e6e03881709733 0x10b41bf4b9d8262 0x2e8612a8384973f) (w 0x1adc01f80411251 0x2e9619783549747 0x5c25a8cb5111c5 0x2ea62bb8ba7810a))) (q (q (w 0x1e76295879d0e99 0x2eae358843b0711 0xef25d6c38d06c5 0x139423a4187830e) (w 0x299a011c4af0046 0xa7c4b783ed086e 0xc66192831914cf 0xc962d6808f0351)) (q (w 0xde420580c312a1 0x23ba5d7c3751626 0x1ad41c048ef861e 0x2ece35685fa9763) (w 0x1802389c6b50e25 0x2ed632386018d5a 0x2cca5dbc403101d 0x77c3ea46098c12)))) (q (q (q (w 0x7bc4a64b3383e2 0x35c0738710929b 0x2eee2cb89969773 0x2ef63068611112d) (w 0xa7a518c91f1461 0x1b7c36d82c1076e 0x3660e680d8977f 0x177a3e1c7c306a9)) (q (w 0x15e25e0c51f03ba 0x2f0e0b4816d0102 0x1344278849f1581 0x1b642b185d70d76) (w 0x1a8c2cb89970dae 0x7458f4bc58a92 0xd541ad8331066a 0x2a741144bc78aae))) (q (q (w 0x1d543868741023a 0xabc36c4bc98eb2 0xba428486529797 0xf6c5e5835285d3) (w 0x283434a89ea8a13 0x10b437b846313ae 0x15a24f5c6b10726 0x283608e83790076)) (q (w 0x2c6a5e5c4f10915 0x7442264b1b8852 0xe3407a89ca979b 0x8c400f828a9397) (w 0x94c0658142803f 0x17602e8152979f 0x1b725d1cba302e1 0x26a25e8c5ab0c72))))))) (q (q (q (q (q (q (w 0x1925e9c6470d5a 0xefc3714bd58e32 0x1984228858d0c4e 0xc2c29181f10bc2) (w 0x2f661f988ae97af 0x2dca5edc62d0da9 0x165c4b54b738736 0x2f7e28f85e097bb)) (q (w 0x2e02324c2510c91 0x127c2eb4b81840a 0x264c45789de97c3 0x5a24efcb391422) (w 0x14b2508c13100de 0x124c2ff452d8c96 0xd0c1c0464b84ae 0x23de2bb88f69673))) (q (q (w 0x6bc27682c30c71 0x26fa5f2c56b17c7 0x2142bc49bf8aee 0x2ab25f3c16d02d2) (w 0xefc2304aad8b2a 0x2fae3268a3297d3 0x27d25f6c08502d5 0x10b459749f58686)) (q (w 0x11dc25a4bef8d62 0x2fce2cb89b497e3 0x2fd61ce807902e5 0x28c25c7c129171d) (w 0x237a5fbc6330c8e 0x16ac2f248df8aea 0x2fe61fe89188bcb 0x2e3a5e9c6ed17a5)))) (q (q (q (w 0x1bec5fc4b8f8aea 0xcb61968ad097f3 0x2e42523c6ad148d 0x8541924ad187ea) (w 0x192630d8648864b 0x1f12508c3951421 0x1adc49447c58d56 0xbd60ed82f49253)) (q (w 0x27c25acc6ab16b1 0x1c3e449f18716 0x2bd63568af48f93 0x29aa4efc6f513bd) (w 0x1ad412c4a6b8dea 0x27ae10789ea84b3 0x2742506c6ab1419 0x1bd433149d1842e))) (q (q (w 0x3e400480fc8cc7 0x3f603987c881f3 0x2a9a12cc43904b1 0x1a7c33147c98b3a) (w 0x12d40158b008cc7 0x2a9e30788908057 0x2c062c785950981 0x15aa5c8c5af101d)) (q (w 0xe9c1ba4bfb89ca 0x263c2fa4bfd874a 0x2ffe16582c7131f 0x1a72600c111029d) (w 0x132234ec6c30d62 0x22e22d2c5a50b56 0x16f42d286db0c62 0x1bc45b345ab8d86))))) (q (q (q (q (w 0x300e33d855a96cf 0x201443289fb1065 0xe6c5924c0590aa 0x1bc129828a964b) (w 0x30262708638980f 0x2e005800701f5 0x158c0828485129d 0x16442ac46a78d4e)) (q (w 0x1c4459e8c0b8982 0x45c19c8378981b 0x16744c08558981f 0x1c0439380e89303) (w 0x30461cd8be68e4f 0x5b2609c2a30455 0x224a60ac12901da 0x166c3f54c1793ba))) (q (q (w 0x4940064c198fa6 0x1f540f388069837 0x74c0ee87d2983b 0x273c3014c1d983a) (w 0x147c43e4c1f8d5a 0x4743934c218a46 0x2952611c111022e 0x18a42ad855f08de)) (q (w 0xb4432f4c258da2 0x14cc45c4c27858a 0xe4412a89f68a67 0x2eb619e8bac9173) (w 0xddc1ba80370241 0x1c443c7848a9853 0x1a1619986849857 0x30b62ef84cf0bb5)))) (q (q (q (w 0x922617c5850ba1 0x2192618c70d0e9a 0x6ea619c805072a 0x147443a4c358136) (w 0x30e645a8384986f 0x19c61dc7010e29 0x29365268228987b 0x30fe106807f02e1)) (q (w 0x1a02620c51d0cbd 0x14d433247978f2e 0x16a42644c438c62 0x25a623c5b1188b) (w 0x312622684510816 0x10cc3fa88bf0fdd 0x2fea45fc409085a 0x2fac5974bfb89c6))) (q (q (w 0xa34010828697d7 0x24ce34a89329897 0x1a64348861d0bf9 0xb0c16081ae8d23) (w 0x31364c386008583 0xe0a50fc38f143d 0x1a6c34781350726 0xd5400c8a4c989f)) (q (w 0x22c05a4c5186a6 0x2ca2629c07514c2 0x2ee43c84c558732 0x53262bc47f0902) (w 0x261262cc1d70216 0x15d44a14c5b871a 0x317e061872698bb 0xdfc3e6824d12b9)))))) (q (q (q (q (q (w 0x168407289b498c3 0x31961e789b898c7 0x354633c46d129d 0x1524517855901c6) (w 0x2e82634c48108f2 0x4441bb4ba18d6a 0x17ea635c3310d56 0x122a636c5fd0092)) (q (w 0xe123c5c7930f16 0x3240b94c6f826a 0x9044ac4c7182e2 0x31d629185e098e7) (w 0x9d263bc0e1029d 0x28e41c14c798482 0x1ab43754a398702 0xde433f8b5898f7))) (q (q (w 0x31fe078816898fb 0x2cb2640c6ad165d 0x4d40b84b2d8726 0x3216075800c9907) (w 0x8340b58c8781e2 0x322e19e83809913 0x32361e083cd0eb5 0x12da647c68b0701)) (q (w 0x1c443c74c918102 0x15d46484c938912 0x325611382769923 0x1b4a61dcc3b00c9) (w 0x2e2264bc6bb0b22 0x1524502855b01fe 0x326609a837e9713 0x97264dca5d04e1)))) (q (q (q (w 0x126213ec03f04fa 0x190446340498092 0x26362cb898c8933 0x1c1a295cabf0a55) (w 0x112a55fc755047e 0x51c4b54c9d860e 0xe344524c9f940a 0x328e181844a9943)) (q (w 0xaa632f82a90cb1 0x1782652c3330769 0xcc63e4ca78b2a 0x1d2263ec111006a) (w 0x2602654c2490ea2 0xa8c1a94cab8a92 0x32be0798c10995b 0x2c62658c6750be9))) (q (q (w 0x22dc3e24cb38cf6 0x47438348b78236 0x32de1318958996b 0x32e616682d50be9) (w 0x32ee4ac826306a5 0x29d46144cbd8896 0x32fe158866094eb 0x26da5d3c575174d)) (q (w 0x7c45bb49b7868a 0x319433f896096ef 0x330e2ba8bec9983 0x3316204823912b1) (w 0x2d6a663c0e70e0d 0xec13a4cc98822 0x317a665c48b006a 0x28142b18ccd8072))))) (q (q (q (q (w 0x112a667c5490d46 0x1562668c44f032a 0x2eac4034cd3967a 0x1a7c2d54cd5901a) (w 0x22a22d5c889112a 0x1a041d6844d028e 0x1c343ac86bd078a 0x335e06980df0a92)) (q (w 0x302e3c284711815 0x1a0266ccbab1055 0x1e942d14cdb8afa 0x27c24d47578eae) (w 0x2f625980bd0a0a 0x158a259c4bf0b45 0x1aec36b45059796 0x163c3c94cdd8b22))) (q (q (w 0x158c61685db09e2 0x30b62a486a30bbe 0x10ac1bf82ed1729 0x20cc1c58ad91546) (w 0x2eda215c86510e6 0x27144074aa387ee 0x8042154b95901a 0x10ae4398833103a)) (q (w 0x21ac5dbc5c11049 0x337c1fb88ca99bf 0xeb419d4ce18d3e 0x9dc162824a875b) (w 0x16b42644ce384e6 0x1b0c50145a78b4e 0x337c561880d10ba 0x53a501c69f1546)))) (q (q (q (w 0x14e5a7871100a6 0xcea551c7a10b45 0x338c340822b0526 0x153c3a487430afa) (w 0x1c343c8806108f2 0x4445a78b3d0e0a 0x134c2b1810f020a 0xcf44728cd89587)) (q (w 0x100c66a4cd98d3e 0x8e442f833d19b2 0x2b5c13981ef03c2 0x11fc59e8017003a) (w 0x12fc0f085a299bf 0x1d343d1878d0916 0x2b5c67181ef0e92 0x2b0c2378017003a))) (q (q (w 0x158c1a486cd19be 0x41408880ff0a92 0x134c2c6810b021e 0x2f6e35e8bda99bf) (w 0x16443a988c70f62 0x20cc19e8baa99cb 0xbec6728ce790ca 0x111c11c823d060e)) (q (w 0x7456b827304ee 0x11fc2428b3d002e 0x1af436a4ce989a6 0x1d4425f85a30dab) (w 0x1eb43c6862d0916 0x1d3418382fb0f46 0x78422382c50e92 0x9cc671827703de))))))))) (q (q (q (q (q (q (q (q (w 0x11bc00b801d15ae 0x21b466f8ce91586 0xd242ad855d09a6 0x3fc2a486a30ac6) (w 0x42c08781050222 0xa44125478d940a 0x338c609822b04ea 0xaac210844899bf)) (q (w 0x304c11582930522 0x2eac2d7882a99d3 0xcf466a840319b2 0x335c6734cd590be) (w 0x8f42f782fb19aa 0x33a413982770472 0x1d0c66f886d185a 0x1c3438387490ede))) (q (q (w 0x37c0a381490e0a 0x3fc1a4878d01b6 0x42c08781050222 0x15243518563140a) (w 0x33562c688ce8f1b 0x2cf266bc5490ab6 0x43c0828ac308fe 0x2172561c4d30ac6)) (q (w 0x119422f86f70716 0x2e5452f83f519b3 0x339e21f842b0b2e 0x2194419838b1475) (w 0x33ae3a78ce29477 0xbb451d8a2f19cd 0x9cc13b81cb0472 0x2b0c00b801d15ae)))) (q (q (q (w 0xd242ad855d19ae 0x2814085811101fe 0x280a51dc5490d46 0x156459e84cd0bb2) (w 0x337c23f843f19aa 0x1c143a4870d0e86 0x152435185630692 0x197419688629407)) (q (w 0xe2c2f887db1046 0x304c1af82750166 0x3362059c3490446 0xbb404e80ad033e) (w 0x2cc1398277058a 0x17645ca8a5f07ea 0x156426684d509ae 0x280c2158c0d0b3a))) (q (q (w 0x1d0c66f847f090a 0x1c14386871f0e92 0x36c06f81470292 0x1e3421f8a3b01a2) (w 0x444082810f0216 0x1a8c502856301fe 0x2a8a059c3490a92 0x2f6a196c75319ca)) (q (w 0x85c415442b878a 0xbb4232471f8402 0x280e26a85588f1b 0x337a51dc7ab0d01) (w 0x1c1438687490e86 0x2f6e34f88949547 0x90463c8c1304e5 0x33563868c2b0e86))))) (q (q (q (q (w 0x27f266bc8cf10c9 0xfd41c58217085a 0x27f640b885f1112 0x33661398c1304e9) (w 0x2cf2672c46d0981 0x54a673c0170946 0xa4420e4ced802e 0x1c343b7876907c2)) (q (w 0x2cc41f4cef8e0a 0x8e4495885e8167 0xccc4368097138e 0x168c2be8681065e) (w 0x63c02987a701fe 0x2cf423f870d0f2a 0x134c2b1810f020a 0x15742ad8ac30222))) (q (q (w 0x14e3518549140a 0x11e402985910a9d 0x28140878105167a 0x157426986a30ac6) (w 0x2132029c5490ab6 0x20524e3c8210b82 0x153a678c8070b82 0x158c23c8cf38b26)) (q (w 0x14c59e8cf10a92 0x2814085810f020a 0x156c2ae84d30d46 0x1d9c1f140538a92) (w 0x215c46a88248ecf 0x111c1ad89c699eb 0x9cc13b823919ea 0x14c00b801d15ae)))) (q (q (q (w 0x44407f85490aba 0x271a029ca050216 0xe8c0298cf581c2 0x5140598a050216) (w 0x9d416780ae80a7 0x1a04199875905e2 0x168c04381f90afa 0x1e54671822519e6)) (q (w 0x54c23f849f08f2 0x4445618ce7167a 0x1e9c386843f0216 0x1c143a48737169e) (w 0x158c08287010e36 0x134c502810f0d46 0x7e62a4855b0aba 0x164459e84790a9d))) (q (q (w 0x156c2ae84d303f2 0x158c502810f020a 0x42c67a85490d46 0x1ac41c441f9940a) (w 0x297c22f83a10747 0x26741ad832f077e 0x9dc11c82ed138e 0x15740e5801d04e6)) (q (w 0x7e406f805915ae 0x3fc088810b00a6 0x5140598549140a 0x166070884e80a7) (w 0x13020fcc4cd1679 0x4145a78b3d08f2 0xb143b343a1821e 0x9cc13b8333054a)))))) (q (q (q (q (q (w 0xe8400e899d06b6 0x165c673815303de 0x156c2ae858f0b2a 0x43c427896101c2) (w 0x1a8c5028563020a 0x20fc05980530a92 0x2ca45ce800c80a7 0x215c412838f040e)) (q (w 0x2ce0608117022a 0x1fb440286ef16d5 0x209a1d0c7f30ffa 0x27ec415454f8b82) (w 0x2344513471b90ba 0x2b0e4398857071e 0x20345b5c38f144d 0x1bbc36188d11262))) (q (q (w 0x20ba5cec58d01fe 0x14fc10384af0c32 0x2862257c57711ee 0x1bbc2578cf38b82) (w 0x1bcc2574cf58a9e 0x33de1ff8a52895f 0x33e643384af10e1 0x1fba67dc4af0a9d)) (q (w 0x1fd459d8cfd8b82 0x33fe3f987fd138a 0x340607983f514a5 0x17044034d038732) (w 0x8746818b951676 0x24846804b95887e 0x10fc1cc8b95102a 0x1cfc3a58cde972b)))) (q (q (q (w 0x337a680c7530f26 0x1d143a78711022e 0x23840594d058982 0x2472059cb3d10ce) (w 0x3362683c0f3071e 0x1d0c684c68106de 0x45c388870d0f22 0x164c4078d0710ae)) (q (w 0x341442485490afa 0x2cc23c84a308fe 0xe4269884910e6 0x1cfc3a78cde8167) (w 0x21aa682c5e70f22 0xe3c46240b38166 0x100c026880d100e 0x1a042f788e519b2))) (q (q (w 0x12144ab857d0b26 0x1e143a2858d0a92 0x15dc34f84d308e2 0xa545394d0b8a9e) (w 0xc140f286c119d2 0x12fc0328681173a 0x342c2458cdf0f2a 0x1e0c06280ff0a92)) (q (w 0x45c08a8c05138e 0x1d1c3b68039167a 0x1c643a2877b0f0e 0x1c6c26984710f0a) (w 0x2cf408b8115138e 0x3402245c03909a6 0x31468286810afa 0x15f468446c19546))))) (q (q (q (q (w 0x130438cc7910e86 0x1b0408b87110e1a 0x122c23c84a308fe 0xe426985490166) (w 0x2edc08d8ac28167 0x122e07f884910d6 0x217c3c3c38f1255 0x24ae2be8681065e)) (q (w 0x7440bc840d0375 0x1c942d1811f0136 0x130446387a10e56 0x1e4204dc7530f26) (w 0x5e613985ef19d6 0x74420681770375 0x1d4438785a3023e 0x338c3a4874d0f46))) (q (q (w 0x24ac04d84f9090a 0xe407f854902f2 0xc141398239058a 0x33d204dc27705f6) (w 0x12bc44d4725860e 0x2224183872510fe 0x26c1b58b3b0482 0x9dc139848b109e)) (q (w 0xc2378017003a 0x11ac2c68a050166 0x1a8c2b1847709a6 0x8ac138409b8a92) (w 0x108414882cd0167 0x1af436780970896 0x1db42f387450d02 0x4543bd87850f06)))) (q (q (q (w 0x2cf42388485018a 0x108601c84d312ae 0x164446383c50659 0x1eb42158750865b) (w 0xcb42428ce30e92 0x9cc16282fb060e 0x134c00b801d04ee 0x128c23f86c0865b)) (q (w 0x21b4196842108f2 0xe426985490d46 0x74139432d8b22 0x339c23f8241167a) (w 0x13dc51e865e8843 0x33e42578b6f09e2 0x11dc43388e10f16 0x253a215c82510d6))) (q (q (w 0x10aa245c46f08f2 0x10ae424880f01e6 0x3cc257c57716dd 0x206c43e8a231432) (w 0x214a392c0ff19f6 0x2e34444872519f6 0x13c427b82770856 0x122c59e878b003a)) (q (w 0x2cec08b8ce70842 0x28bc2c8832d06d6 0x11ac2c680ff0136 0x11dc2ad855d09a6) (w 0x152435185630072 0x26e02987ff140a 0x1c62196c3090a4d 0x11bc24587110e1a))))))) (q (q (q (q (q (q (w 0x45c2108ce70a92 0x335a215c4d30072 0xe4c5cf4527938a 0x149e29388470e33) (w 0x4546028ce1138d 0x74609873f0e02 0x1c9601c827504e6 0x45460288cf138d)) (q (w 0x149c11c872519ce 0xe4269858d01fe 0x1bf42344725887e 0x1bdc483472b87ee) (w 0xe6410e872b1066 0x1d34467888e8e9b 0x1eb62e088208f47 0x9dc17687a3138d))) (q (q (w 0x10ac6738b3d003a 0x16343928b3b022e 0x1a8c2b1803909a6 0x2742392ca050a92) (w 0x2134423880b0726 0x2f6423347a393fa 0x2e544e3492b88d2 0x3fc3d18b3b13a3)) (q (w 0x1c945178a050b1a 0x157402987ff0136 0x215a04dc5490ab6 0x1c96439880f1a0e) (w 0x8f6242823d118d 0x47a4fec3ab0d01 0x2c044ab87310006 0x128c21586c09447)))) (q (q (q (w 0x152444f846f08f2 0x288a215c03909a6 0x14a2360c58f09a6 0x2d2413b8305060e) (w 0x1b043cd8017003a 0x163c269875312ae 0x27ec68388068a53 0x13c45a48c0510be)) (q (w 0x16642cb80390a52 0x1bb448588168f37 0x288e44988950d86 0x1e2c27884f7171a) (w 0x16343cd81170842 0x165c2c7803909a6 0x1ffc436884f0b32 0x1a8c2b180530856))) (q (q (w 0x340a210ca050a92 0x1e6e40e842b841e 0x207251ec3931681 0x1cea215c42b119e) (w 0x19640f9862f0f6e 0x165c2c6842a8e77 0x10843ff884f0b32 0x156c2ae809b00a6)) (q (w 0x1c943fb409b8a92 0x108c214829e8843 0x253a215c3830853 0x1c9607185930b3e) (w 0x1ede009801904ed 0x1e1c00980191541 0x215c2d0833d199e 0x281407f858d1586))))) (q (q (q (q (w 0x2cec5db494f8fee 0x24c24a7c86b129e 0x1b0c42e880d0dde 0x2a8619e878694e7) (w 0xe8636683a114e6 0x1ba448f82c10cd1 0x150c10a86f30712 0x1f44401833d0d62)) (q (w 0x8563fe87f50fda 0x2a822a1caa110c9 0x14ac2564a738472 0x23dc42c852b88f2) (w 0x203443182110de6 0x16742c88a7310ba 0x8e41d082150a86 0x9cc1768305060e))) (q (q (w 0x333c00980190f6e 0x3fc2ab858d01a2 0x15243518563140a 0x9d40588064842b) (w 0x104c206824b012e 0x13e423c84850376 0x1c5c3a4872509e2 0x64c58f87050e1a)) (q (w 0x85407181970332 0x1a8c2b180390186 0x223210aca050a92 0x33c420188e5152a) (w 0x33f43fe43a18d3e 0x20cc2e0888e94e7 0x1bcc47b854e9587 0x2864257887c91ef)))) (q (q (q (w 0x3fc10888f70fd2 0x23de30c8bb4895f 0x12bc445888d10ee 0x2b0c2ce85910a56) (w 0x9041d08a7319e2 0x9cc18283070472 0x333c00980190f6e 0x28142ab858d01a2)) (q (w 0x1524351856308ee 0xe8610a8b3b06d6 0x1a0439284850f21 0x1124205836d0f56) (w 0x164c0cd81970a92 0x38c38687110b42 0x31221b6c0390186 0x38c386819b032e))) (q (q (w 0x15242b180390186 0x8541d086a3140a 0x66e04d8053129e 0x12be27884f70cb1) (w 0x13425188e11711 0x152435185630ab2 0x1eae17887548a57 0x23861cc821d0e55)) (q (w 0x5a41198b270af1 0x20ac1028b8102da 0xd8c1a0835f11c2 0x8ce34f83f70732) (w 0x238611283cd06b5 0x29ce11282a506b5 0x217a551c01b1545 0x2b0e10e81690726)))))) (q (q (q (q (q (w 0x2d06251847f19c5 0x9dc5b7c0b11875 0x38c0e98b1e9703 0x21225cac0c3134a) (w 0x1d2c67144218842 0x8f61398755047a 0x1d2e450889f12ad 0x1e6e42a879b1009)) (q (w 0x22444498bf70f65 0x197244fc85f102e 0x2e76179827505a2 0x20b25cfcb411679) (w 0x2fde4448bd98b82 0x14c629885390991 0x1d5404b84130895 0x15f434083330696))) (q (q (w 0x2cf423f848b0f2a 0x89c58f87070e1a 0x14e601c84d30a92 0xbd45a08c3b04ed) (w 0x1c343aa8749012e 0xe458f87070e0a 0x15fc61a811e980b 0x8f4391870f097e)) (q (w 0x25c1828441088e 0x5c1398277058a 0xd5c1ad8333180a 0xe426988e10a72) (w 0x11063588a3c823f 0x227c432880510e6 0xccc3aa8b9d15d2 0x1644340862f065e)))) (q (q (q (w 0x127c3ca857d0b26 0x2cf43dd847f0916 0x1c44383870d19ce 0x16342a48227044a) (w 0x1d245cf44bf89a6 0x156c2ae84d30e0a 0x152435185630072 0x16441f14539940a)) (q (w 0x1c2c11e87630b26 0x9cc13b8a73058a 0xd6c1998539002e 0x3fc08f84bf06ae) (w 0xe42ad855d09a6 0x28142a486a30ac6 0x1e0423c8470897f 0x168c3d087a50ea6))) (q (q (w 0x1d843ca453989a6 0x179a391c47908fe 0x11c44ab877b090a 0x14e436786810e46) (w 0x1494058453989a6 0x19613a865b00ca 0x11e439187611475 0x1d8e3ca86808ea7)) (q (w 0x281425f811517ed 0x112225fc0530136 0x9d42098c3b03b6 0x1c3438380970eaa) (w 0x1e8420683b48f43 0x1a0462b87950bde 0x1c342a4857d0afe 0xd3c11280e701ae))))) (q (q (q (q (w 0x29743d047a586a2 0xf042be87988f43 0x215a44fc3530d02 0x5b251dc80d07fa) (w 0x13643174a3d8726 0x16742c88792973b 0xbf617e87aa973f 0xd3404b82b30f41)) (q (w 0x21b2159c70d0666 0x13444487ff1586 0x2b0e5c8886a8f57 0x1ffc40b89eb10d9) (w 0x1fda5c8c85f1112 0x30ec139452b8a56 0x1c1c3aa82fd058a 0x335e61d8ce2986b))) (q (q (w 0x1d520cdc19b109d 0x9d266fc40d0826 0x6ec04c82cf1876 0x11241e181910eaa) (w 0x2663838cdf03a2 0x64c39284f90375 0x128c5514191832e 0x253c424419388fe)) (q (w 0x1e8e3d18cfe8893 0x112c267826d0959 0xd443d28cdf0b46 0x2ee43d380e5044a) (w 0x104c125494f8aae 0xd3404b82710896 0x253c44f8aa38666 0x315c23f8bb90a92)))) (q (q (q (w 0x191465883b4913f 0x25c0d98c2b076b 0x113425d826305de 0x1e9466f85a30896) (w 0x1c1c112834f06a2 0x1f0406180e70e1a 0x39401c8bb90f4e 0x12ce25d84b28f4b)) (q (w 0x76c340834d08a1 0x9dc1388c3b0bde 0x337c1e08ca4869b 0x15fc1a682fb012e) (w 0xd3638687070afa 0xf341e080971935 0x136c26c82b306a6 0x30ac386834d0b46))) (q (q (w 0x337c64e434d8966 0xd3411283510f4a 0x3943518549113e 0x1e9c3868707163e) (w 0x39c38287491772 0x25a1a6c0c30072 0x337c316844b0daa 0x894551835289b3)) (q (w 0x13dc2428b8d09b2 0x33742ce84c109e2 0x1c1c58f834d07a2 0x1d245dc87bb0e1a) (w 0x30c01c80e70e0a 0x1afc04b844a869b 0xd44340848b19be 0x11b45a08225069e)))))))) (q (q (q (q (q (q (q (w 0x1c34383854918ae 0x136607387050e92 0x98c18381b30769 0x1e84225844d052a) (w 0x8941a7835119be 0x30120d9c0c30e0e 0xacc1a983cd0782 0x135426b8c2b0366)) (q (w 0x2c7c26c8b3d0976 0x2ee43e080c301ce 0x15241a685590072 0xb3c0dd41b38d46) (w 0xb1c0dd42b3859a 0xace15982710592 0xb2629280ad0619 0xb26164832d0cb1))) (q (q (w 0x9c2167cb6f04e9 0x2e42196ca5d186a 0x152435185630366 0x12fc02980e5140a) (w 0xc1c267879c8367 0x1edc2568ce3060a 0x1c9466780130032 0x11e423f81930ab2)) (q (w 0xf0c226434d8a92 0x1c1c04c8cdf012e 0x2a4a04cc1d10e1a 0x2c7c0e8809905f6) (w 0x158c01c80c3199e 0x26650285490d46 0x1f642bb821b1285 0x85442687f31096)))) (q (q (q (w 0x6c3db8559060a 0x344029834d0132 0xe425f80c301fe 0x28142a486a30ac6) (w 0x1c942ac40998366 0x152423c8193042b 0xed632c830c869b 0xec43b144d9815a)) (q (w 0x8e416782c70832 0x13e424283ad0a4e 0x1c940c887ff09e2 0x11242d08199032e) (w 0x1c3458f80ff0b1a 0x333c1a687070ee2 0x1a8c2a485630072 0x6720c8ca050186))) (q (q (w 0x30ec0e780b10372 0x1e6434085ef04ea 0x133419d86d91856 0xabc15684bb097a) (w 0x8ac59e82930556 0x1c343a18711163e 0x9da058c5490072 0x2c605880ff0f56)) (q (w 0x6e638687431825 0x30ec3cc81790d01 0xcec61a82fd06ce 0xcee38687070e22) (w 0xc3466c85f10cb1 0x1d0c383875f1876 0x2a40bc43ad8e1a 0xe9c1d581bb0d02))))) (q (q (q (q (w 0xeb40e7819d074a 0xcec149829502ee 0x133426a84d71856 0x6e459e84bb097a) (w 0xd340c885590162 0x30c0688ccf163e 0x152435185630072 0x1d3c12540a9940a)) (q (w 0x2c623c847f0982 0x6c2ac87a30891 0x12fc02980a901c6 0x6cc502854901fe) (w 0x1e5466d40998132 0x156c2ae84d30916 0x11fc35185490662 0x5de13284ac8153))) (q (q (w 0x102c267817992b2 0x1a042be87990b46 0x1e9c198854918ae 0x8ec3aa41918aae) (w 0xb5a0dcc2710367 0x103c11d826591e6 0x122c35f8bc9012e 0x315c2ac868108da)) (q (w 0x11fc32180a90322 0x1c34351854908f2 0xcc463287110f82 0x134c59e42d7844a) (w 0x2eba19dc55b0aba 0x12cc669434d8482 0xeac3cc43ad8976 0xff423244b38afa)))) (q (q (q (w 0x39c11388fa897f 0x1524054833a8a4b 0x29b2054c5250e1a 0xc1c2ac844b0946) (w 0x1a8c16b83510322 0x39429287110a92 0x64608b811d0152 0xf341e080970371)) (q (w 0x13020dcc33106a6 0x33745cf86d91406 0x15240dc83510322 0x149438687070e22) (w 0x11e408b811d0152 0x133c1d881788323 0x155c2be85a30f32 0x9d20bcc0e50f4e))) (q (q (w 0x2f2411d8959058e 0x128c23684c10d7e 0x152411281790ab2 0x9da0bcc4790662) (w 0xf8c2ac82a50946 0x5e41a983ab0966 0x5e607283310a92 0x2e7c35d8ce50ab1)) (q (w 0xcc462b868102f2 0x64423c87650a92 0x149438387110d46 0x5e608b811d0152) (w 0x64638887a70759 0xb3a032c08700c9 0x19416bc4db099e 0x1c443cf88f305aa)))))) (q (q (q (q (q (w 0x1c1438b87070e3a 0x1a042f68064875b 0x2f2404e83b105ae 0x1c74388879f075a) (w 0x1c1438b87070e42 0xb22032cc2b0482 0x133c26c42c9810e 0x1a042f682c909b6)) (q (w 0x9b45e4809d0762 0x1e7c5ce806517fe 0x1c8438e87110f76 0x7dc61582410ebe) (w 0x272032c7070e72 0x17b432c42c985a6 0x2b41d8830d0d02 0xb3c5ff826d1792))) (q (q (w 0x2cf426684d509ae 0xd340fb80650ab2 0x1d7c39c8331044a 0x30ac63982c90482) (w 0x1c842a480e50322 0x2ff461a40658e0e 0x1941388353054a 0xcc40c88c2b0482)) (q (w 0x1d52032c0e50a92 0x1a0422583b1081e 0xd340fa8795060a 0x6e41e882251892) (w 0xb3a056c7390662 0x1a0404386bd0366 0x2f2c3ca84bb09f2 0x1c443c7870d1856)))) (q (q (q (w 0x1b62043c7070e3a 0x2e7c606855909aa 0xb1c3aa41918e0e 0x1a0413186bd12b2) (w 0x6442428795010e 0x1524198822506a2 0x6ce072870d0e0e 0xf6c61a832d010d)) (q (w 0x7dc0d983530792 0x1c342a48331015a 0x19407287070e72 0x1a8c29280a902f2) (w 0x47408d811700a6 0x9dc251821480cb 0x30ec0f2819c810f 0x12ec25e8cd502fe))) (q (q (w 0x1a8c1b68559167a 0x1c1c39a811b0a92 0x2142056c11d022e 0x2e241cc884d0aee) (w 0x72c29587ff02d2 0x156459e84cd059e 0x1c942f58241009a 0x3fc6158cd5013a)) (q (w 0x152435185630236 0x1c1c3908ccf01a2 0x5e6502811d022e 0x5fe1ba83b10d01) (w 0x21ac4268233111d 0x16040ce41b38ffa 0xdbc225868103f6 0x127c66c80af06e2))))) (q (q (q (q (w 0x27439285590946 0x8ac15582ad0522 0x1ce439a8721010e 0x21e38687430e0e) (w 0x1a0404b86bf0915 0x128c2368cd906de 0x1d0c21f819b0ab2 0x1c3423f8795010e)) (q (w 0x19404d8ccf08f2 0x45c08d811d0ac6 0x15240298099140a 0x7ec0ce41f78d46) (w 0x1d5417e82a5054e 0xdbc34085810d7e 0x11b42458cd90476 0x7dc39285590946))) (q (q (w 0x11e423f8795010e 0x19404d8ccf0236 0x1cd42a486a30ac6 0x1c343a187070e72) (w 0x281408e8053022e 0xaac05640878132 0x2cf4138875509ae 0x15641b8840f0816)) (q (w 0x1524351836d19a2 0x2b608e81170e0e 0x5e412082910165 0x2cf425d84d71856) (w 0x1d0c2a486a30ac6 0x281408e81170e1a 0x1a04149879882f3 0x2e043ca836f0456)))) (q (q (q (w 0x13c427c8485059e 0x6642c981970e4a 0x158c05681790ab2 0x1c4466785490d46) (w 0x47408b870d0e86 0x12ec59e40ad940a 0x30ec0cd8cd50ab2 0x47408b843f060a)) (q (w 0x19404d8087015a 0x28142a486a30ac6 0x6720bcc0530132 0xcdc5fe8375075e) (w 0x90461d80ab05fa 0x12ec26b8c2b19aa 0x2ae3838557167a 0x11243ff874d0f59))) (q (q (w 0x5e40d980ab0ab2 0x158404380ad05da 0x47408d811701fe 0x26c0298ccf01a2) (w 0x1524351856300ca 0x2b7a043c099140a 0x16842a48cdd0d76 0x9041ef80b2815b)) (q (w 0x2ac25d8ccb0322 0x15640568c69167a 0x26c66780870b42 0x1524351856300ca) (w 0x1c343a187110f1e 0x281408e8053022e 0x19e436940878132 0x2b61d089c68157))))))) (q (q (q (q (q (q (w 0x2b422489d119fd 0x38c08d80ff00a6 0x21c00d85590b1a 0x1a8c2b180650136) (w 0x1962a48099140a 0x2f1c1a583c10ea5 0x9dc5a485d70b1e 0xe4251849f08da)) (q (w 0x2c02043c5490ac6 0x156404cc55d1772 0x281401c8087015b 0x1524351856308f2) (w 0xcd414a8752810f 0x11b42a4848b0162 0x2c408b848a8163 0x1ffa058c46d0072))) (q (q (w 0x2ce436885f147a 0x1a0435f87550476 0x315c1a781cb0e0e 0x156c2ec80d10186) (w 0x9dc11280b10b1e 0x11bc251849f04ea 0x1a8c2b1803901fe 0x12742bc8549140a)) (q (w 0x2b404385610ba6 0x158c23c8a050072 0x2f1a043c5490d46 0x127c5a485df088e) (w 0xe42a480990072 0x2f842ac409988f2 0x2662a48099015b 0xcd43a989fd06a9)))) (q (q (q (w 0x15742a487230916 0x163c2ca8b011772 0x2ca058c4790a92 0x2ce0e580d101fe) (w 0x1a040f986bf05f9 0x1cdc05983310236 0x122c38287070bb2 0x39c62b849f08da)) (q (w 0x2c42ad85590186 0xe44b080870132 0x152450286a30ac6 0x15842e9849d0af2) (w 0x21c2cb80ac810f 0x21e2a486a30ac6 0x1e041e085e70f2d 0x228423883550ef6))) (q (q (w 0x47c2948003066a 0x152435185630072 0x155c2ca858f140a 0xe408b80a88133) (w 0x1a8c2b18a050132 0x2662ab80870a92 0x2a659e8ce71929 0xeac340874b0f29)) (q (w 0x1e0c112876b07c6 0x11c41aa83570f0a 0x8f2056c003066a 0xd5c1398333058a) (w 0x2a4113852514e6 0x2640568b3d19ce 0x158c01c89610aae 0x21c50285490d46))))) (q (q (q (q (w 0x112a04cc5950b1e 0x6e413a835106e2 0x77c0f88b1f1876 0x39c3868707185a) (w 0x1a8c2b180390186 0x2c7a054ca050a92 0x77c2228353196e 0x25c61683330782)) (q (w 0x30c073870d0e0e 0x152435185630072 0x15740438a050152 0x92a054c5490132) (w 0xd3c0be82710566 0xec40dd40ad8666 0x2b434087990766 0xd3c14a8796815b))) (q (q (w 0x30ec13a82770496 0x1458f80ad03ba 0x1c143a487070e6a 0x23dc44840ad8186) (w 0x8e432e889310f2 0xec41498959173a 0x2b419886810f32 0x13c427b84f90f2a)) (q (w 0x1eec38684771142 0x1a8c2b180390186 0xd3c17e8cd6815b 0x1c143a487070666) (w 0x2e740ee83b48167 0xec414982950376 0x2cc34087990766 0x1c1c3af87bb163e)))) (q (q (q (w 0x2ce061870d0f2a 0x1e6425983b11975 0x1e5405983310d02 0x13c427b84f9015a) (w 0x1c340548b011142 0x157406180e71772 0xe44b0858f0132 0x28142a486a30ac6)) (q (w 0x173c2644099810e 0x2cf426685d68153 0x1a8c2b1803901ce 0x28142ad80c3010e) (w 0x19404c85490ab2 0x1334605409980a6 0x175c0738bb909e2 0x2642cb855b0ab2))) (q (q (w 0x28142b18039010e 0x19402985490d46 0xc1c511884e810f 0x333c009801904ee) (w 0x16642cb858d00a6 0x266043809b00ca 0x1e6c056c8cf109d 0x83c40e40b38842)) (q (w 0x1ffc1cc846913da 0x2ba4427886d15b2 0x6413b82ed0a92 0x177a08fcccf0026) (w 0x1e2c27884f70e76 0x47c17f830914ae 0x158c059811b0482 0x4c00c827704e6)))))) (q (q (q (w 0x1a8c5028ccf0002 0x16542c780530a92 0x264043809b0aae 0x1942cc85970b1a) (w 0x6c0f48cce8003 0x14c2a485590bb6 0x74c26685d88133 0x30c0c98b1f167a)) (q (w 0x213a059c0390036 0x1ffc0b6811f8732 0x72c07f80d110da 0x127424f85790bb2) (w 0x158c04c85d30ac2 0x28142a485590d46 0x194043809b0002 0x79c61d409980a6))) (q (q (w 0x12ec2668cd50bb2 0x333c0598099167a 0x15642b1801b0072 0x15243518a050186) (w 0x21c04d806500a6 0x6c66640018002 0x1a8c50285590ac6 0xe45ca40658a92)) (q (w 0x15243518a050ac6 0x2660ef8b1e810f 0x19204dc39906bd 0x1bb44464087810e) (w 0xb38dde 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,92365956767785),(2,220453289377796),(5,98966516703367),(8,815204864639705113),(15,70124486754712069675851909),(17,8744801644813093511366),(20,9002857885867424759941),(21,8560262138234951344264),(22,108312969494662),(30,7969822190145161560199),(33,113260906135695),(36,1035941177416278183),(41,92365956767769),(44,12079800341),(46,184665178586120209),(50,3394592751319320297493),(67,29319845718407177929162773),(72,4462669916623847844076646281920645),(75,1819489987478298665),(76,1967554680081035288564015598452740),(77,7121289988698641997972),(84,14631403679),(85,68726725247027),(86,139102986444852),(88,2515310974021961094220107336818694),(89,141304223629408),(94,315820256148460409418912161102249963167880),(108,238707824627228694),(124,98966516727957),(126,8523301086746065051783),(143,106115288473652),(145,25993897505195122300600324),(156,74357830281905344559374511),(165,1787959290313760772),(187,31435023117832311015792677),(191,35666927609797616454746150),(195,75564874335441879278264467),(207,869283249304879120),(252,2988696837048477204484),(282,56826302738952798155735172),(300,9445773403368434622639),(306,292187097019033137788999819302),(308,53332488495129),(318,1035925232752582793),(331,220455974060076),(340,508967238012370989),(352,8744747577974843482260),(372,131957436235919),(373,8892186424225972928654),(378,35737282273297),(396,8892145892378008592529),(402,8301958157414907936913),(413,3025590298257861427204),(431,846777897163456660),(434,73751264213560905203613829),(435,68725651152941),(436,77380587377133459514589332),(441,34088551759894),(445,819740900598718518),(447,855785096552431766),(451,828761848849604741),(465,855784546461073558),(468,14430093516),(476,544759509646406076895413289100),(477,633883637721715640168799756436),(485,68725651234845),(502,103915996954781),(504,139100905914525),(515,1135011022027219100),(525,1432179870104207390),(527,131957301944492),(530,106115691282591),(532,106115691372716),(533,74356059178275094828253334),(544,869295345343078550),(553,1139516820946346144),(569,7969916788280344584325),(581,222855504012178968680335556614),(582,981902929958609095),(588,279808000370424894123485380652),(599,508966138500735047),(601,1837536825943236669),(607,77380587377136757713928349),(608,224306412503116),(622,8560262140434176327816),(634,7932969250889076744342),(638,633898146676441616215547707565),(642,807172572689274220084625735686),(644,563000534513369133),(656,4169432575156343152648),(658,30240126869509),(662,9445818460806728720560),(664,132506252427473),(665,77380587521266241454547104),(668,1315874650596305489010905421487127566255095812),(670,72845344589573134576918664),(673,76169005104757981714546742),(679,123708480487454),(682,72845197015619995144700049),(690,5839044630),(693,1153060608667254972),(722,139103322218702),(723,123709890871453),(725,1153054007905714272),(732,15101165727),(754,77380587521266241387331744),(768,1071984270166769830),(772,4353940564784773193801),(789,563017031214342189),(804,9076883578782177681577),(805,74357498236005667703169159),(811,68725651243067),(817,9335160519309470924981),(822,77380587593332631719485609),(825,6715326459403781218327),(834,32989308690457),(840,8781690621112601616550),(846,9335151503865019818162),(851,2393579376083030942497339328217092),(857,8781695141207319584934),(864,16118775906125653903474366955758215174),(880,32989040255001),(882,35667149065308140458000406),(896,213856219611140),(897,53331817111572),(898,216055242866692),(899,218254266122244),(900,9445602263833815408807),(901,213858904293420),(902,222652312633348),(903,3318039),(904,224851335888900),(905,75566866777478066511241399),(908,869295344537772182),(909,8264956580673515601950),(911,869283249305419806),(914,3431445694425239535622),(915,15717068780756244143063044),(916,3350805),(917,76472859994754359898800288),(919,833250047998459944),(920,3350807),(921,3186971),(926,3318049),(928,3252517),(930,3350821),(931,3186983),(936,216057927548972),(938,217707194990636),(939,37480242601799905253621788),(940,222105241501740),(941,224854020571180),(942,33852284393686771224117264),(944,222657145061452),(947,37479061866046405432672284),(950,3187007),(953,14757679017633627095070),(955,247715573772001300),(956,9445872477612233072813),(958,3219781),(959,3252549),(961,3318085),(963,6752323580377926148246),(966,9445602264933595349041),(968,27381252195),(969,217709342736460),(970,27112816739),(972,1837536825943212090),(980,8523251547150365327510),(983,4665489063924366747346849066451097),(985,77380587570808034835013782),(987,468400752277233669),(991,13422633001),(993,18135842856281024290144260),(994,391848905400533023),(995,8560329705973257527465),(996,8389271629),(997,32989040254996),(998,828762948696899734),(999,292763116058705949),(1102,292766964819165215),(1104,56630687973455),(1105,1080990366620786742),(1106,9076653869361651949718),(1107,6936804533563372576901),(1108,7919558678),(1109,6383316631413488566420),(1110,68726725247044),(1111,12953575596),(1112,29139205824534),(1113,72846082639502610793832584),(1114,1071984270166614182),(1115,47833118335007),(1116,1040437629077045417),(1117,1843404),(1118,531458844581601302),(1119,7121303483549437304856),(1120,99516071190662),(1121,87421443301508),(1122,68010047175512486482985096),(1123,3320765255823988736044),(1124,65289115531152180200521864),(1125,1139544860908855484),(1126,1139544862318362812),(1127,139102986444981),(1128,1139534415548293293),(1129,105015844110495),(1130,828762947891486870),(1131,828762948696793238),(1132,833250047998476328),(1133,833201119059836952),(1134,58035228545009892223819799),(1135,8523364151435908554902),(1136,292763115857453076),(1137,1153060609204256956),(1138,1139544861244620988),(1139,7121168378863580069916),(1140,57429843203460139597349006),(1141,837769048171552933),(1142,9113790554088039424148),(1143,106115355779241),(1144,6825997952931338715164),(1145,531454995955310607),(1146,77380144655277889508679840),(1147,1085494517279801510),(1148,8006589573650897764380),(1149,30240126828564),(1150,37478951172067865758367772),(1151,9002857885867424587923),(1152,77380144655278989490192553),(1153,968384434159108228),(1154,6936804533563641110676),(1155,9445602261634255151257),(1156,855785096552530070),(1157,9445872513898734067869),(1158,1139543212782248119),(1159,77380587606836832189685934),(1160,105007722922016),(1161,833250047327371304),(1162,6825997952930667626524),(1163,105015844151461),(1164,9445872508949925167261),(1165,571989054014914226403918659716),(1166,9334881264245931221140),(1167,12819292332),(1168,725165861937872960),(1169,725165861937872926),(1170,105561505669145),(1171,5839028244),(1172,65289927250955564112724121),(1173,9445602261634590834848),(1174,37387422310420),(1175,9445818463007362384041),(1176,9445872513899069612189),(1177,1153060608667254963),(1178,8560158544446727987336),(1179,118207768879236),(1180,7969862734086948462728),(1181,689133764974657566),(1182,7932928714643804045462),(1183,100615582834820),(1184,77380587377133459179020441),(1185,65289410570967669760229521),(1186,65289410679057909309161617),(1187,7969822186295728988181),(1188,65288783381671362859958405),(1189,45633759518740),(1190,711652310518341665),(1192,2140029502323630850052),(1193,139100905971886),(1194,32989040255012),(1195,3320765255824928448516),(1196,531458844581601318),(1197,9334881264245931221139),(1198,100617327853740),(1199,9334881264245931221125),(1200,53331817308189),(1201,77380144655275690619568285),(1202,9445602264932790042685),(1203,9445602264932789231649),(1204,508960090381426720),(1205,6174728212),(1206,9445818464106941382829),(1207,16845750444),(1208,563017031214440493),(1209,62128916791313),(1210,98966515687445),(1211,50581091942420),(1212,77380550699847784445903020),(1213,138001393885276),(1214,563000535318700052),(1215,83015275585556),(1216,68727664689229),(1217,508942496181780497),(1218,9002857885867559002276),(1219,1040433780048076967),(1220,4169401049959085973512),(1221,30240126828569),(1222,563003284097769497),(1223,35667370430758767011749926),(1224,68726725246996),(1225,106115557138606),(1226,68725651431484),(1227,68725651308604),(1228,37386952409108),(1229,9002839869819446468756),(1230,29140413874201),(1231,900799097895395409),(1232,175375997321260),(1233,53331817504836),(1234,6509821981),(1235,8892199942722308931744),(1236,1153060609338491070),(1237,531470389453570070),(1238,238708374114467845),(1239,62870525954606529082695816),(1240,62870636653085369849487502),(1241,68725651243059),(1242,563000534983155732),(1243,63475357754257671850197139),(1244,32988906012701),(1245,4353724365611360108575),(1246,53199193175658590463164552),(1247,68009493773195773224362132),(1248,292766963879641105),(1249,9445818464106941358256),(1250,106115154485398),(1251,98962489376798),(1252,9445602263833815285905),(1253,9334876759545986883717),(1254,68724979900436),(1255,131407143190700),(1257,972895730301067411),(1258,68009198656824039009681556),(1259,106115557081245),(1260,9002857887516893552808),(1261,74356280539203979342659716),(1262,13422698601),(1263,1085473625417883808),(1264,77378373727311667630702749),(1265,4990042272347147856988088550359193),(1266,65289410679057909577621637),(1267,7969822190145161576581),(1268,6936804533563037032601),(1269,1013416031312650393),(1271,633897844407967109876635074720),(1272,9445818439364641202336),(1273,8523251547150365376687),(1274,75564874335441879613825181),(1275,869295895434641574),(1276,846777897163235461),(1277,100617461948569),(1278,4353872999243007352882),(1279,126457259827241),(1280,68010010282024888819695752),(1282,712726),(1283,1022420481855627428),(1284,1022418282630906004),(1285,9445859000898815402159),(1286,391858251249369095),(1287,9445602261633180622909),(1288,6752269527285920596103),(1289,16106987561),(1290,8523224525002509566087),(1291,11275640973),(1292,8855256897381701705751),(1293,139104395632813),(1294,9445872477612367298735),(1295,9076622342514455814294),(1296,8523251547150365401238),(1298,132506654875825),(1299,828762948898226326),(1300,9445872480361213518005),(1301,1108018015457779889),(1302,68724979900441),(1303,68725315444756),(1304,1153060608801169580),(1305,139101174472878),(1306,68724980097053),(1307,824251651749724292),(1308,609136019573626447386241253544),(1309,9334903781686459678748),(1311,309519165997544756919897989124),(1312,131954817966121),(1313,7379517371482253041727),(1314,9297978755151536250903),(1315,1085494518957400233),(1316,9445602261634255282336),(1317,77378373727311667630825632),(1318,1623493642813708484612),(1319,4169401060404647960601),(1320,6493974569610130817105),(1321,544750443588306271554210341012),(1322,373841655125557252),(1323,4169432588350818648072),(1324,131957301944485),(1325,4462669911486872350414054800638092),(1326,31131979875570177766735876),(1327,106115690315806),(1328,106115355779217),(1329,68725986951200),(1330,1837530776884428881),(1331,815247201609703581),(1332,7084274891259944075280),(1333,1139543209829458101),(1335,508942496047636512),(1336,17594266624019),(1338,19607857378574612615203997396513112068),(1339,1139544861982597308),(1340,19345063877848428137775132),(1341,4575283472122610548780),(1342,59929558360084),(1343,4353845966649724026900),(1344,8389402656),(1345,531458844581371923),(1346,968380035039142047),(1347,15089576277628300705796),(1348,1841989291702673429),(1349,1761310),(1350,68725986828313),(1351,6510305312),(1352,85768416796697),(1353,292760367078309917),(1354,1139543211641372853),(1355,118210385412126),(1356,3837386691973973729321),(1357,77380587633871627382005948),(1358,4353679326865501896711),(1359,62871559003799854209179781),(1360,824258248752439446),(1362,539803519761609985081052635269),(1363,15435898921),(1364,1139543212782264511),(1365,7121289990349184696480),(1366,62128917159968),(1367,10469777440),(1368,10469777433),(1369,14831853600),(1370,2361467000100271521822),(1371,2361467001749538963486),(1372,1837530776884428832),(1373,9445602263833278406813),(1374,118210922348574),(1375,143617668984422448746939432964),(1376,33853243727977340482420752),(1377,9335047902374241239068),(1378,968374535333134468),(1379,118209782145156),(1380,30239858483222),(1381,4353679326866038972454),(1382,16912228384),(1383,68725651284027),(1384,8117436686676624883865),(1385,8892199941621991858333),(1386,4353900032388126400519),(1387,22542136057861),(1389,138552894521374),(1390,9445818460808339390640),(1392,14631493836),(1393,9445602263833815474352),(1394,4132561614353581309996),(1395,200664764760108),(1396,141295566585920),(1397,1085494518957662409),(1398,1135012121739755550),(1399,118209714241566),(1400,179776191578188),(1401,6174761028),(1402,1085494517548261569),(1403,968375087236792479),(1404,132504104681649),(1405,77378373745326615895974033),(1406,1135007168165814326),(1407,15053052124237375684640),(1408,224306882388046),(1409,968375087236817055),(1410,66498484090639526938181777),(1411,1139545961829621919),(1412,2988701341748555882518),(1413,132503634845865),(1414,4353724365611158724633),(1415,33853944681730844303654916),(1416,277331515423079926740690706493),(1417,463906499438460975),(1418,4353895502396998729735),(1419,2089231806845254059076751080964100),(1420,35667149065323536439697440),(1421,74356059178275094828277929),(1422,13423403159),(1423,16321605477540953080250372),(1424,53331213099025),(1425,6510092317),(1426,73751411787513494880100505),(1427,905307647540011140),(1428,65289410679069454651039877),(1429,9335065917328413089945),(1430,65289927228437014676447380),(1431,1139545961628442814),(1432,62128917127200),(1433,711647912471830561),(1434,7969822186296535220247),(1435,9445602263833815384224),(1436,9076653871010986516646),(1437,5838921759),(1438,2804229396311381688324),(1439,62870636653085369849487496),(1441,477900472504124078889153921052),(1442,58337681387912967379746973),(1443,1080956276592681000),(1444,53331683188767),(1445,100615985488004),(1446,99516339626118),(1447,1842020078028251140),(1448,633901773675085733208218075309),(1449,161084493905996),(1450,1035925232349929606),(1451,563000535318634528),(1452,391858252256043033),(1453,34088551882774),(1454,436884899660742676),(1455,53330877587481),(1456,62128916783121),(1457,53332488216605),(1458,8523368657784919343254),(1459,1139540462862344349),(1460,65289115463598185789964436),(1461,824258249155092630),(1462,9076770979996205965462),(1464,55616823422429918951276689),(1465,54710129053215347442876561),(1466,53332488495135),(1467,436884902143926289),(1468,436884901674221599),(1469,292763116192899092),(1470,62128916733969),(1471,67624126308374),(1473,4501537032622733451317),(1474,968373436022988947),(1475,77380144857966262831538351),(1477,65289669010057028514816133),(1479,1040449724912705683),(1480,432380752223764504),(1481,70126220762165797121491079),(1483,72846340934460285912645768),(1484,70126220762173494038659208),(1485,65289410679057909309161607),(1487,217711691669582),(1488,8523224525002509721750),(1489,534855083523314630902685024391),(1490,98410317651988),(1491,64987179224159200287596694),(1492,68009493773195773224362134),(1493,824256599485046934),(1494,9002857885317668872340),(1496,8523251547150365376678),(1497,1071984270166999238),(1498,1085495069048881318),(1499,123707943551006),(1500,224853684822022),(1501,68725986852924),(1502,131956831232073),(1503,77380587633871626241040558),(1504,53331213148177),(1505,554661821920322225003855773841),(1506,4612190474917806309392),(1507,230277703491317079604182835206),(1509,12027736547755672788998),(1510,292768064666329117),(1511,529893651406141811864989008023),(1512,5192923331761572848959509426045100),(1513,139104396042430),(1514,123615321494837635043082244),(1515,626473226744648405331644784657),(1516,1843230),(1517,16443154556),(1518,68725987008532),(1519,436899746289025041),(1521,72544293924463971663061140),(1522,633901773527633376707089768596),(1523,554661821920362761248994148500),(1524,9445602264933327044669),(1525,9335160519309470974141),(1526,65289410611503914898604180),(1527,139104194404535),(1528,8560262138234817019975),(1529,563003283762225172),(1530,65289115463598735545761925),(1531,786462),(1532,1139543210634780829),(1533,1153060606586691772),(1534,531458295094239270),(1535,35667149065299893718212646),(1536,391843405828882440),(1537,6644531220),(1539,70124486763719268796407943),(1540,131957301846188),(1542,309509795678681557276859351044),(1543,531472588476825619),(1544,554661821809682296806736838804),(1546,65289927187903518518485139),(1547,16107765865),(1548,9297861653862831333392),(1549,716156463525970052),(1550,711654512695975969),(1551,8523413684433733386406),(1552,1080973868241920017),(1553,26296165952668867930267652),(1554,309519165997490710974851874822),(1555,508963937866604583),(1556,5638802049658628493307348600946706),(1557,30830486416546749686530052),(1558,217709812572192),(1559,1008927826928844958),(1560,30829305680793252013326340),(1561,9297992271997732044824),(1563,7896107245602079424593),(1564,609138438975003848568770707606),(1566,21762140573662811898560516),(1567,65288783422203759506407569),(1568,4169459613798484222000),(1569,77380587593335931865243849),(1570,1139532215585702045),(1571,139103053660317),(1573,8560118009301034123397),(1574,71939646596761015184359593),(1575,7933050317332106633369),(1576,18135842874295424141901830),(1577,477901076598062975933941399685),(1578,65289410719601851297374341),(1579,3652847179899012030485),(1580,391848903789715476),(1581,9002857885317668872356),(1582,64987179116064012466552977),(1583,15717068780757343856017412),(1584,7010591510957923836054),(1585,68723503702045),(1586,35737685082141),(1587,27203708962205362278154244),(1589,391847256133115929),(1590,9076870068535266394247),(1591,74356870835014338048475289),(1592,7969822190145161552008),(1593,4353895506245625225257),(1594,508960090381090833),(1595,29138736037896),(1596,3837386668332997222408),(1597,1153058959534121150),(1598,4353823444801282973703),(1599,55616491367525793297137797),(1600,1139541563112169662),(1601,65289927187904618030112904),(1602,707149264137011332),(1603,86321931657350),(1604,65287787225962336325009542),(1605,9076653869361651949734),(1606,1842007985816510510),(1607,9076901570639759335590),(1608,70125630574459423940616337),(1609,25994783138088232987705348),(1611,8389492827),(1612,7932955736791659626649),(1614,508942496182009897),(1615,50583373619225),(1616,9076653868811761819798),(1617,508942496182009901),(1619,53331683287072),(1620,30829748429675369062522886),(1621,68727664730189),(1622,270245118056210477),(1623,554661821809682296807005298838),(1624,4538430527368699109414),(1625,35667149065322985744359456),(1626,14647106637931078631428),(1628,4353900032388126728239),(1630,292173496603584993958035865641),(1631,4169432579004164341805),(1632,53330676457501),(1633,64987179156600257604927636),(1634,860279345967980597),(1635,1787958190533656582),(1636,292764215905869846),(1646,8389353532),(1647,1783461190794838047),(1651,2804224892711754342406),(1654,310765968152494085),(1655,10635101909130573174264477868785451012),(1657,8855450565359818170391),(1659,544749234551770163685759361172),(1667,1139511323186667673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074029,get4 s2074029 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074029 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e623684810915 0x21b20bec207100d 0x27ac40e4191843a 0x21cc4028865111e) (w 0x1bc4377886a8327 0x6663238c7a832f 0x1d0a0cdc2410bf1 0x1ff20cec4710f06)) (q (w 0x35439241b38e36 0x1fdc4fd88248373 0x8744ea84628377 0xcdc34041f78732) (w 0x5fe19b817e83f7 0x27f210ac1e70bc1 0x9840004233866e 0x8f62cb85588003))) (q (q (w 0x7ea125c0c3163d 0x6ec42b41fb8d7a 0x83c10e88148377 0x6ce0d9884c84c7) (w 0x1d62136c3070cc1 0x6e42ae4295881e 0x13b416086388373 0xa9e0d78a950dc6)) (q (w 0xace41185bf0991 0x100c361869f054d 0x1fc2153c0f303fa 0x1f4a029c00100a6) (w 0x82653482090402 0xb2637b86f51119 0x954167c61b1769 0xb5e23b856885a7)))) (q (q (q (w 0x1fdc17ec0e10ab5 0xc3c4eb43059092 0x1bdc23384630613 0x85c186c391085a) (w 0xd2e1988a0c865b 0x264c59b434d9772 0xd3e495830f0636 0xdb6042861f172d)) (q (w 0x1c7c40a820b100d 0xdc637b834e86df 0x118c234831b115d 0x16602c87fe8743) (w 0x31421d5c001107d 0x1e400643ad8a12 0xec617c81f2875f 0x1d521d9c42d10bd))) (q (q (w 0x117a1d8c7390762 0x23ba1dac42511de 0x81448383a107d6 0x1086535890087c7) (w 0x112645788ef08cd 0x1bc41d083fb07d6 0xfdc37884208903 0x128e10e84808843)) (q (w 0x120425dc20511cd 0x1b1c5e844d9873a 0xc3c3bc88ef121e 0x1a7c1fb872b11ea) (w 0x118c21188ee89b7 0x23bc525442388d2 0x149e21183eb1466 0x14a634f8a291759))))) (q (q (q (q (w 0x1fd2295c68311d9 0x2f3a2bfc84701c2 0xd0c1de8381037a 0x6f63588c61053e) (w 0x20822c0c0e10ffd 0xd322d1c7ef01c2 0xcc41d6434d8a92 0xeb61e8834b01ae)) (q (w 0x15a22ecc3d10db1 0x2d3c0a88711006a 0x1a8c2a481ef01a6 0x17be33c83528bcf) (w 0x17c61c7838d00a5 0xeb62a483ad0ab5 0x112a31cc57717d9 0x190e1a98c510546))) (q (q (w 0x19761e083cd0eb1 0x1afe3fe80e11099 0x229a2f7c5ef0dad 0x1b1e126800d07da) (w 0x235c1c0813d026e 0x4f619e86b10876 0x1b562bb80851165 0x214a1b6c57706d9)) (q (w 0x1fca38dc80301c2 0x1c764ba87ed01ca 0x3fc0af8bf10ad1 0x248c0be881482bf) (w 0x7f410187d282fb 0x201c10687d48407 0x260c3e942038406 0x1c7e0e582110436)))) (q (q (q (w 0x20c22f3c0df0bcd 0x83454a87d517ae 0x1a7c361840303fa 0x20cc09e881c8e47) (w 0x341298380827b 0x257c62d822d123e 0x1ac419e840312b6 0x85c1a747258d3e)) (q (w 0x20f2395c3970dee 0x24fc51347359822 0x159239dc22d0462 0xfb4482474381fe) (w 0x1f423a5c439123e 0x49c363474d83b6 0xcf43a58ca10702 0x84450880f30d62))) (q (q (w 0x1e1a363c5f101e6 0x15dc0b7474f84a6 0xfe42244753810a 0xfa637b83a107d2) (w 0x1a8c224c1111151 0x12ec0fe88248ebf 0x2340c1829e8ec7 0x1dae1f881af0356)) (q (w 0x1de640e84d9101d 0x8a2186c30d10d9 0x82c41147818e7e 0x1e0e0e6814c8417) (w 0x20dc40683e910ad 0x20244f588388f0f 0x203449087868f17 0x203a3c3c8d90ba6)))))) (q (q (q (q (q (w 0x1e2a3cbc21d0422 0x2192186c787061a 0xfa23cdc8570902 0x2044433879d873a) (w 0x4f609e88648f3f 0x215a3d0c0ff1409 0xc123d1c5f1072e 0x15243d188470722)) (q (w 0x42c50247a580a6 0x1eae0e585da8f4f 0x2f745408c9f010d 0x4f63d3813c810f) (w 0x3fc3d3c9c511b9 0x1eb63cd833d140a 0x1eb4182848110a9 0x14c2a487a50ffe))) (q (q (w 0x262043c0870f56 0x176c00d8039193e 0x25ac06185590ac6 0x1a8c2a48087140a) (w 0x215c392880e810f 0x1634029813d119e 0x194a04cc5990b2e 0x1a2c18783291172)) (q (w 0x2cbc46584610a0e 0x1ac421686f107fa 0x211c42488551016 0x16642c680530132) (w 0x26604385970ffe 0x1e8c42383911091 0x2660298099027b 0x1e8e3fa87250fd9)))) (q (q (q (w 0x179c5a78ced0ab9 0x17c43d145e78a92 0x14c3f987f5100a 0x177c2788b008f47) (w 0x1e8c0f785e78bce 0x166404c8a050ac6 0x1a8c2a480870b2e 0x26618d8b44810f)) (q (w 0x3fc46d842d18c2 0x38438e857f0396 0x45ee8a81140a 0x6f22bfc34900a6) (w 0x10b4230830f0636 0xfec3d08c60837b 0x10b436186f1037a 0x12042b087f5100a))) (q (q (w 0x15fc17e88db100a 0x14c0008549060a 0xff40de43058692 0x1fb436184530de2) (w 0x15fe3fa87f7100a 0x1a9c3c78bcb0bbd 0x72c0a98017169e 0x1a8c2b1810f0916)) (q (w 0x20723d1c1050a92 0x120463088ef168a 0x1e9652f89090686 0x2674437801d0d4d) (w 0x237446a832f04aa 0x1e8c3cd87a5104a 0x3fc085810f0aba 0x15842bf80e1140a))))) (q (q (q (q (w 0x163c02986a30a92 0xc142ca85990b2e 0x339c0a9457f810e 0x236c082810f0396) (w 0x1a9e2a486a30ac6 0xa0c140802b17c9 0xff437884650652 0xe44406886510b2)) (q (w 0x11dc353886d14be 0x4142ae856302f2 0x236c50280e10216 0x165c2cc85950afe) (w 0x1524182858d0b1e 0x15ec02980010d46 0xa0604385d30ac2 0x2c2182c0e70495))) (q (q (w 0x179c17e457b8d46 0x28142b187ff03de 0x1a8c2a480870502 0xa063af87fe810f) (w 0x2fac2304087810e 0x206c358842d0652 0x2f9a17ec80d103a 0x25ac06885db0396)) (q (w 0x31822bfc5d30ac2 0x15fc1d545e7923e 0x446d8a0501fe 0x2d0c41c46a7828a) (w 0x1e8e0a288db106e 0x10b42f3820f0131 0x1f4a04cc865103a 0x8642ef82fd0a46)))) (q (q (q (w 0x1bc424081cb041e 0x236c50280ff0132 0x26600087a3028a 0x1f7217ec6330f65) (w 0x72c10685df0a46 0x166404c886c8f4b 0x15fa04cc6a70b2e 0x15fe1ce8a0501fe)) (q (w 0x1574353c01d0675 0x5a406887ad91f6 0x21fa3e0c49d010a 0x32bc42a87c10162) (w 0x136425d8563103a 0x3fc08d8117023a 0x1a8c2a48561140a 0x16642cb839d0ba6))) (q (q (w 0x21c04c83ab0afe 0x2c62e380a88133 0x19a204cc09910d9 0xfbc4a98b0b0c9a) (w 0x18c436d86dd09be 0x15ea1f7c69f0d86 0x127c59e44d98b2e 0x1564061801b099a)) (q (w 0x158c01c896b0bae 0x127e50285490d46 0x3cc2bdc74b1941 0x219440e88550d62) (w 0x20d22bfc913108a 0x1f0641b88091a0e 0x218c2ef85230fb5 0x32bc37681cb041a))))))) (q (q (q (q (q (q (w 0x174c2b087251216 0x1bb417e47258d86 0x3fc392884e85fb 0x10041168c5a8e4b) (w 0x20344058a270d3e 0x244c2bf87c10e4a 0x7f4657457f81fe 0x2114522881d10aa)) (q (w 0x207a392c0ff0ac2 0xa9e4048835054e 0x213c2e98723195d 0x174c1b58725054e) (w 0x15fc08d856101fe 0x127c2c685970b32 0x21c04c8a050002 0x15fe1f780b0854f))) (q (q (w 0xa9c40b47238dda 0x2562153c49f0b32 0x197c17b84450492 0x127c2cb8894888b) (w 0x1f060f889728e4b 0xc1438381df1859 0x158c01c80c301ce 0x224a3ecc5490d46)) (q (w 0x217c1ca85e705fa 0xc441f847f181fe 0x14dc04780bf035e 0x202c2e384c89017) (w 0x20d60428a190fd2 0x212647b8cc517a5 0x2a7c23a80bd105d 0x1f9c19585411016)))) (q (q (q (w 0x21441a861f1092 0x20d608d836b0ac2 0x15e43ef807f02d5 0x22840e581f1106a) (w 0x1c1c5808c2d09de 0x1eb406880e71772 0x174c2b087f1022e 0x13642c6847701fe)) (q (w 0x1a8c2b18a050072 0x26424f82a70a92 0x1c961d58725010e 0x111c32f84f70d81) (w 0xe40ef85d5178e 0x26bc2f345d58aba 0x217c1ca87e5041a 0x1b062ef850b010a))) (q (q (w 0x15e43ef8395187d 0x1f642ea86c110b2 0x136407f85d30ac2 0x15242b18a050072) (w 0x21c0a2849f054e 0x1a8c39287c10756 0x13dc22240878132 0x299461687491142)) (q (w 0x2ee438387051602 0x21c08b87ad01ce 0x13642c780010e4a 0x1a8c2b18a050072) (w 0x26424f82a70a92 0x21e24f8599102e 0x26607f833d0f4d 0x211c1b8810b0415))))) (q (q (q (q (w 0x82e42e87f510ae 0x3fc4e280990fed 0xa9e08589c68133 0x281410580990fe6) (w 0xa040298087027a 0x222410e83708133 0xeac000872f10da 0x26642780870132)) (q (w 0x42c19e88d71055 0x4f607f87fd10ba 0x201c105c6b10af5 0x3fc032810b1046) (w 0xdc64b580d1140a 0x235c1b880db0ffd 0x25ac029885f067a 0x28121b8ca0501fe))) (q (q (w 0x42c402413d827a 0x3442ad44459066 0x1fb40858806893f 0xcf446b88a50e96) (w 0x3fc029885f0d62 0x2d343f644d9940a 0x42c5a688068af7 0x235c1c282530af6)) (q (w 0x136442f86b1067a 0x168450280ff00a6 0x42c2e0882289b3 0x2344222457b8fea) (w 0x15ec19e85e711ae 0x14c50280ff09b2 0x21c1b8858d027a 0x1fcc1538a0480a7)))) (q (q (q (w 0x160a029c08700a6 0x17c442f413d8d76 0x2cf2029c053109e 0xa0402942a789aa) (w 0x1aec2458b3c80a7 0xf5c36c86d709aa 0x1564061806501c6 0x158c01c81450ab6)) (q (w 0x19650285490d46 0x248c59d820b10b9 0x20541cd80f3195e 0x2062105c561107a) (w 0x1b1c5d0881108fe 0x84467b4281867a 0x20dc4048a2701e6 0x1d4c140885e86e3))) (q (q (w 0x1d3a140c00106e2 0x20340068445867a 0xa0407980ed01ea 0x3fc000891306e2) (w 0x207a140c5a10b1a 0x136600083718b82 0x2ecc5da82791411 0x1704417861b0c8e)) (q (w 0x11dc679854f08fe 0x9e607f81690ea6 0x153a2bdc07f0fc9 0x155c13c857b0a42) (w 0x3fc0b4804d0ea6 0x1574245854e84f3 0x3fc2a4875304f2 0xdac2c8859d0072)))))) (q (q (q (q (q (w 0x9e614081170236 0x122c03788f91189 0x3d42ae8807001a 0x9e406880f301da) (w 0xe407f854909b2 0x5f408b85910b3a 0x9e62d082810236 0xdc226cc2ed1221)) (q (w 0xa0408d82790736 0x158c07f80010416 0x168450285490d46 0x15dc462406580ca) (w 0x196032884e84f3 0x289c39d840106c1 0xa0634f839b067a 0x20ac059857f1119))) (q (q (w 0x102c54987548167 0x2cc1858983081e 0x2dcc38381cb0fc6 0x82c068801b0e6a) (w 0x474415855b0ab2 0xa0442e811b022e 0x20f44478a0501fe 0x2ce00085490ac2)) (q (w 0xcf45138bdb1335 0x448980ff10be 0x82e5028549093e 0x82c140c11b17b1) (w 0x14c03280b3140a 0x2ce42780870132 0x82e29f861f0cd5 0x1bbc1d5852910bd)))) (q (q (q (w 0x2640328889112a 0x40298913010e 0x219451b854286c3 0x148623b8562893f) (w 0x93c14282dd0096 0xd744a9800d00de 0x3d424f869f11ca 0x281407f836101da)) (q (w 0x1a8c2a489130756 0x2cc444858d0002 0x21c04c805300ca 0x11e424581b88097) (w 0x201c413859f0b26 0xe6c2a487530b82 0x6e637786c31262 0x201c413859302f1))) (q (q (w 0x24c41b6872306c3 0xdb623586ef0d86 0x2142bb8c090961 0x122c2e083608917) (w 0x3442ae846b06da 0x234436d89310372 0x2254361869f0dde 0x4742b1847706e2)) (q (w 0x281407f811b022e 0x1a8c2a488890096 0x26402980650002 0x213c059858d010e) (w 0x14e04388888097 0x158c00e85910a71 0xd5451a855b0aba 0x5e419d406591f6))))) (q (q (q (q (w 0x157419a8099803a 0x33742a4835506b6 0x157435383568167 0x31441e087588373) (w 0x28140858bf68677 0x2e421b0c0870ffe 0x12c0728087028a 0x1e5c3cf436d86c2)) (q (w 0x315c35d86808917 0x11e45cf855902f2 0x158c1b886390916 0x281438380ff0236) (w 0x15241b683310696 0x35c06880010d46 0x12c072879701ce 0x2e821b6c05306c2))) (q (q (w 0x24449f448b868a 0xb042f34091824e 0x16dc26480910f66 0x1704561880f0b7a) (w 0x1e1c0c98453032e 0x1e5c0a287a311b2 0x1e5c3ce8bb68123 0x281408d83710ef2)) (q (w 0x344072836d0122 0x14c02580870002 0x1e5c186409186c2 0x10b418d84668327) (w 0x64c407430d8dee 0x1e2c3d085e7061a 0x446c87970f0e 0x14c0258549146a)))) (q (q (q (w 0xcc4032419386c2 0x21c35185490326 0x2112032c0910096 0x236441c88371656) (w 0x15dc2de85328327 0x179c186886c86db 0x6443cd8a0501fe 0x64600088d90326)) (q (w 0x157400e82ab1499 0x281408b88fb06aa 0x1940c883310696 0x12c00085490122) (w 0x1562032c36100a6 0x152423c8179173e 0x11341808cde8123 0x250a0c8c1db08a2))) (q (q (w 0x20ec3eb82110aee 0x86c3e941939012 0xe545b8421b8422 0x86c31c88590fbe) (w 0x51412581910326 0x7d20c9c0d101fe 0xab41518451015e 0x2e7c27884f918a2)) (q (w 0xcc408d83ad06a6 0x1cdc04880690326 0x39c38287070e2e 0xf4466e80b301ae) (w 0x5140008549146a 0xb4c40d40918072 0x337c23f871f1032 0x179c3a982a11022)))))))) (q (q (q (q (q (q (q (w 0x11dc1088915101a 0xbd432e81908167 0x16bc16087b28323 0x6443f541938dde) (w 0xd145d088188323 0x64c408800d08fe 0x5a403c807f0322 0x217c1ca8a110bce)) (q (w 0x92c41f80b30c72 0x34404880ff0002 0x39c383870d01ca 0x2ce0a280d70072) (w 0x186c323831f0ccd 0x158c14080b28323 0x281402985490d46 0xd84043804b00ca))) (q (q (w 0x7d6353835a8167 0xd6a108c211102d 0xf3c2c983350132 0x156c01c821118ca) (w 0x20ca04cc5490aba 0xe54159421b8b82 0x15dc2f281710b6e 0x86c377854f010a)) (q (w 0x3fc0a28bc7077e 0x30cc5d4887e8437 0x1bbc1b6424b828a 0x16dc0758a5a8503) (w 0x1ecc0c984050586 0x6e41978383086a 0x157410d81b1022a 0xe542f386b10dde)))) (q (q (q (w 0x1634125828110b2 0x204407f85490ab6 0x64e07f824b0502 0x217c1ca8ba11121) (w 0x1c343ca8681065e 0x1d5c2be8bf7022a 0x64c23f847908de 0x156c269803901fe)) (q (w 0x21ea08ac5490aba 0x216424283951742 0x92c38382810f26 0xcd41ad8179003a) (w 0x31941e78593065e 0x3fc04c83ab022a 0x1a8c2b180910072 0x21c0298361140a))) (q (q (w 0x2cc2ae855b09a6 0x14e02580650a92 0xd5400e83cd1499 0x14c198811711f6) (w 0x158c01c80b30aba 0x15240258065140a 0x2e82000c0010d46 0xbdc227404b867a)) (q (w 0x1a643e34053881e 0x922032c61d1742 0x9545d84087859a 0x2660c183b48123) (w 0xc9c04a40b38356 0x2cc0d3845f09d6 0x136a04cc099084a 0x4ac0b440b38dfa))))) (q (q (q (q (w 0x1bc142411580de 0x1ad450f412b849e 0x60e2378c6682f3 0x64e06980df0e21) (w 0x86e44a891d102d 0x5a2124c08504f1 0x92e06880e502fa 0x8de6258237050d)) (q (w 0x177a032c91b00c9 0xaac114424f8a16 0xa061528cac84f3 0xace211830913c1) (w 0xe0414282b7123d 0x2c6c4c942c18d62 0x241404c42d3867a 0x178204cc3f5114e))) (q (q (w 0x4440f78b591612 0xc3620189e88613 0x2ca1b0c61d1725 0x124c01540b3843a) (w 0x84c22f436d8c3a 0x3cc1f6835e86e3 0xd8603983608757 0xd8c1af833f11d5)) (q (w 0xed62cb855a875b 0x17d2211c1d90bb5 0x3223cc641048a 0x30c223fc9e518e2) (w 0x85c1594485984e 0x127e2c285b48567 0x19344bc44db89d2 0x13e602a814e89e3)))) (q (q (q (w 0x24b224bc64f092d 0xb6412f4529803a 0x16742c888c68a67 0x150e1668ab68a73) (w 0x31d22a7cae70c59 0x1c1c66f457b83da 0x141628285d68afb 0x1f12159c3910565)) (q (w 0x134125457f8662 0xfa610b83e88497 0x11a21d0c9d70741 0xe822c1c20f13ae) (w 0xc3c23343a1841e 0xe8610783a10862 0x22d22c9c24712a1 0x167e5d88343139e))) (q (q (w 0x163c0bd87330e7d 0x31c1e683c10452 0xd5c2ad8003022e 0x258419881b906aa) (w 0xf3411440c78a92 0x2e620bdc35506ae 0x16c440545af8c3a 0xa5620582948bab)) (q (w 0x1d9a0fac1f51259 0x1b0c0de45e58556 0x1d5a0dec3910a4e 0x3845ae45178a2e) (w 0x141c37545278222 0x46c41045f18d86 0x1760f6805c8c9f 0x1a061c087091471)))))) (q (q (q (q (q (w 0x238c23182b9115d 0x1a9e1fe820f1282 0x2f4a35dc2e50ca5 0x2aa447146c1921a) (w 0x3cc1b446c797a6 0x2aa43334369841e 0x1bbe512864717a6 0x156c2828bb90f1d)) (q (w 0x20ea282c6a30a92 0xff440b46fd8f7e 0x1c7e509883e8e13 0xa32392ca411075) (w 0x1814377472f91de 0x320239ac71f0e67 0x258440b47378ca2 0x87444485490e77))) (q (q (w 0x1d261ce83a10902 0x1cd23a7c6510bf9 0x258444547498e92 0xe842408819043a) (w 0x1d245538841073a 0x120600085490ffe 0x1d2639a8aa71081 0xda446784db11c5)) (q (w 0xe74427869f0166 0x212c042828c8167 0xfac1fb88ef130e 0xe7444880b307f6) (w 0x181424087ff0e92 0x1ccc60b40b38002 0x4059849d1122 0xda64c3872e8167)))) (q (q (q (w 0xda2059c6f10165 0x194a1b4c39d010a 0x88c47d448185be 0x213c42f828f01ca) (w 0x205c535842d010a 0xca44a0846110f2 0x1ffc41f8893073a 0x181c57480010c0a)) (q (w 0x2cc36680010c1e 0x1cce47887ec89b7 0x1cbc172820b1111 0xe7441f420b810a) (w 0x1de619889b88eaf 0xff41df88db0e66 0x2cc000860f09b6 0x1e1e2a489608e67))) (q (q (w 0x1e1c10584a310ed 0x183c3028af9107e 0x2864502420b8002 0x2141f1872f049a) (w 0x28cc105887d1086 0x181c307860507d6 0x1ccc3ff87090002 0xfdc42780b309b6)) (q (w 0x43038ae909b6 0x2105c0b30d9a 0x2ce059820b0c1a 0x28cc1fd88af0e6d) (w 0x98439a8aa68417 0x112442f43e38002 0x1a8c0a28561037a 0x10861cb8420837b))))) (q (q (q (q (w 0x1b820dec1bd107d 0x6f213cc98b04f2 0x205a0dec0b307c6 0x93411b44498e06) (w 0x213a11bc85f0722 0xefc1fb84a38dc2 0x28c4326884289b7 0x1c0e3a488370c0e)) (q (w 0x136c38188ef046d 0xf8c00086051466 0x6f41fb83eb07f6 0x181c44840b38166) (w 0x1bc405941bd9126 0x18cc0c840b390da 0xa7c4c3874e8323 0x1cc1b642378d5a))) (q (q (w 0xf8e35a8c3886db 0x10ec58389f5053d 0x193451843eb8d86 0x2052202c3f1080a) (w 0x16a437144db83c2 0x10dc46945a98d8a 0x1c0e29780b68d8b 0x26a2384c73b1111)) (q (w 0x4b40b847338ca6 0x1cde386865c8e6b 0x15aa399c5f10e65 0x18de1f8829f0c6e) (w 0x262239dc33118c9 0xbdc32e474980ae 0x126631f84988e9f 0x6323c3c22506a5)))) (q (q (q (w 0x15c13a458b8b16 0x9f616c827c8f17 0x12a259c6cf0965 0x63c3b1404b871a) (w 0x1d8e1ca8c068d9f 0x4e23c7c6ab181d 0x183c63c41398d6a 0x1e6e3548c728f2f)) (q (w 0xb4a0cdc6a90335 0xe5c1a742d3872e 0xfbe37683ee869f 0x11e2182c0e10609) (w 0xe741d044798d52 0x1bbe37a86ee8743 0x10121b4c61d06d1 0x1bdc0fb44058dda))) (q (q (w 0x1bde1c6874a83ef 0x1a9a04cc3970131 0x9145ff46a78de2 0x1e763558c7c8e97) (w 0x24822eac0830ba9 0xe94677479f8f4a 0x56e0ad815e8f47 0x23fa0afca551819)) (q (w 0x339a3d2c69f0806 0xe4c22947a7806a 0x1ece10c8c528f5b 0x2623e0c3dd18c5) (w 0x1aa43a540998402 0x1e7e107879e8e97 0x1b723e3c6ab1151 0x2a6c47147d793de))))))) (q (q (q (q (q (q (w 0x182e30582708fb3 0x8b434c833f046d 0x1a7c201830d164a 0x1fce11383568fe3) (w 0x20260f481ef0fd9 0x1c0a405c241112d 0x39440647038146 0x2a7c23a80bc903f)) (q (w 0x15040ff80830baa 0xc0c17b875a817b 0xeb64a983ac88eb 0x222a2eacaa7107d) (w 0x20fa410c83d0c1e 0x1efc41f48358c2e 0x29045a38724906f 0x20e62908bb28e4b))) (q (q (w 0x30c0f481470e4d 0x156c28285db0036 0x1a1c5df858d0ab2 0xe447b8bb305c2) (w 0x15242b3856308ee 0x17ac05986050d46 0x191c5e988350dfa 0x42ea86c30dda)) (q (w 0x51c45d8888828f 0x181437686471886 0x441a86fd0baa 0x1a3434c8382828f) (w 0x40a3871e85c3 0x2f4c0c8891e828f 0x191c41c41918dda 0x1a8c00086050a92)))) (q (q (q (w 0xa7c319892e8dfb 0x2f4c58384371616 0x1bf434681470dda 0x6c2778c2a886f) (w 0x15642e880c30942 0x2efc2c685850ab6 0x158c23b80390c92 0x10dc3768bd30ace)) (q (w 0x1bf434686930d0e 0x51c00085490ac2 0x2efa21bc6a30bd6 0x2ecc32486870b4a) (w 0x1ab42de856308ee 0x1be43618bd30c8e 0x18143518549086e 0xfaa21bc1470002))) (q (q (w 0x163438482fd080a 0xdac0d883050ab6 0x158c01c80ff0d62 0xc1635185490ace) (w 0x2bc3f2832b0179 0x2cf415182ad099a 0x156404e835300d2 0x1c8419d865d0e2a)) (q (w 0x1c1c38687011602 0x34406b80e71772 0xcc443c80c71626 0x183445085270696) (w 0x2244444885f0e12 0x15242b081b1060a 0x213c0a382610c0a 0x2760598001086e))))) (q (q (q (q (w 0x217a05ec3950bcd 0x19b43ff80bd116e 0x159c28580ff0216 0x274444882d1692) (w 0x51c30286a30a92 0x27605980010dda 0x2f43ff42ad8b82 0x19b42b380ff0216)) (q (w 0x2fdc30688790a7e 0x181435185491122 0x174c00086ed028e 0x20b42bf885e817b) (w 0x10dc42782ad017a 0x132204ec09d0166 0xfbc51885070b12 0x17a434e8a1b0dda))) (q (q (w 0x2f634f833d0322 0x201a0c8c69f0759 0x16342cc890b0e46 0x7e2156c6ed0d86) (w 0xc240a885e1006a 0x34c0f7811116b2 0x15242ad85590036 0x19ac28585d683f3)) (q (w 0xe6c0c883130c9a 0x156c06881f90ffe 0x222442f88b7055a 0x18142a480bd0dda) (w 0x2740a380b30002 0x27436685aa817b 0x27605e86f90ba6 0x2f643c860d1121)))) (q (q (q (w 0x43c08280171679 0x156c269814d02a6 0x305c24e85490aba 0x86a082c1ef0002) (w 0x217c42781f9871a 0x1d7c06880e101b6 0x51c05986cd020a 0x2fda082c09d0ffe)) (q (w 0x2cc3ff810518b2 0x86e3af885e820b 0x36c06886cd03f1 0x86c3ff80e1109e) (w 0x4160a387ff020a 0x247c1ab832f1761 0xa3415a8223109e 0x305c04286051732))) (q (q (w 0xe5404e81bd04aa 0x7e60a38001020a 0x7e402589cb127d 0x404e81bd028e) (w 0xd2c06341f9820a 0x31e19885490f8a 0x6e425a811705ad 0x1524493834b08d6)) (q (w 0x127400086050d46 0x31c44485770662 0x21424e8261109e 0x217c0828147182e) (w 0x2cc000809d03f2 0x15243f88448818f 0xe6c04e81bd0c0a 0x40a38105018e)))))) (q (q (q (q (q (w 0x46c124882c8373 0x2fc2124cc1701fe 0x1814493856508d6 0x22242bb82490002) (w 0x217c063839b0372 0x305c082808503f2 0x31e0a3809d0002 0x2ec434c8343046d)) (q (w 0xa3415a8255123e 0x181412a83950516 0x460b8085037a 0x17ac24e85048373) (w 0x2740008c17037a 0x1e641498c5083f3 0x2e0c0fc858f0966 0x22241a5834d0f22))) (q (q (w 0x98435185490d9a 0x31c06b81bd0bd6 0x4140dc885f0662 0x274000884f028e) (w 0x5f407f863883f3 0x7e42e987c50f8e 0x3940dc885f0662 0x305c0a380b3109e)) (q (w 0x3440828001013a 0x72c608417d818e 0x15842b2845101fe 0x6e412485648373) (w 0x2ec41b1885f077e 0xb7c626869108ee 0xa2c14682ed122e 0x64414c829d04a2)))) (q (q (q (w 0x3440be869f0736 0x6f40828085018e 0x430280b3182e 0x21ea04ec09d028e) (w 0x17c2059c87d0c0e 0xf0404b40c7885a 0x11343a7844e820b 0x5f614b8772828f)) (q (w 0x1d620c8c2db053d 0xe220dcc3c307a6 0xccc1aa41f98686 0xaac1d28ca88493) (w 0x30043e582cd0f3a 0xcc447d8c6b06f2 0x1142128c1110d56 0xa5e1e6835b0546))) (q (q (w 0x246214ec3311619 0x44433942a3880a 0x130c26285d0855b 0xb6e0ff876a85af) (w 0xc161ca81270915 0x2a72184c09f016d 0xe7408a411d823a 0xcee21487a8822b)) (q (w 0x1b1a063c6b1018d 0x284175434d8416 0xcc4120837885d7 0xca41ce8460875b) (w 0x1a3c34d83808787 0xca41cb846087a7 0xfec4578bea87d7 0x2ce5de80b287df))))) (q (q (q (q (w 0x101640c81e31001 0x114422683030529 0xcbc07f8908852b 0xa5402981b8886f) (w 0x45c65a41b98ec2 0xa5632e8450822f 0x1126431861110b1 0x122e40086071005)) (q (w 0x322a250c3cf1799 0x12ce12a838d0d6a 0xeac18889bd0509 0x1fc10680890462) (w 0x4d446f43118736 0x17ec27e829e89a7 0x1a4c36486cb0272 0x1bd43238a2518f6))) (q (q (w 0x1ba43004139885a 0x13f64a5855a89df 0x3102282c23b157d 0x135431645078c2a) (w 0x158e0f885de8a4f 0x2a1a2b2c09d1105 0x7d22b3c4c10202 0x1f520fac67f066a)) (q (w 0x1f720f5c1eb03ae 0x7ae0f5882503aa 0x15fe31983fb0ad5 0x5322d2c683191d) (w 0x21c22d5c1510026 0x1746433886b1662 0x1e1a2f3c6c30dc5 0x5c52a45e987b6)))) (q (q (q (w 0x54c2af855b0062 0x4ec06745f1829a 0x113a306c551068a 0xcc4a846159592) (w 0xdcc2d58151066e 0x1a94541861506ee 0x185604e885a8b57 0x2be2324c00110d1)) (q (w 0x3240a1466d8686 0xa2c3b183ae8287 0xc16182839504aa 0xea21d7c3d106a5) (w 0x5fc3a846738b92 0x5fe2448a550f12 0x1ef41bc83370ea1 0x1a940bf864515aa))) (q (q (w 0x314649417f8002 0x1e5c1b98375006a 0x904352874b1972 0x19161e8844a818b) (w 0x1b8a341c1df0899 0x1a362d888cd17c6 0xcc406b80e714e9 0x5b4661839e8d1f)) (q (w 0x1b1e06b8cc68d23 0x156a364c54d0ab5 0x18a445646f9932a 0x2bc424446fd88da) (w 0x1c2609f8baa8913 0x1bf2390ca8f15fd 0x37c386459d8b3a 0x18463b46fd81a6))))))))) (q (q (q (q (q (q (q (q (w 0x118c48b84688e47 0x1d3e0ec88b088c7 0x23a8c5970bad 0x181400047638c26) (w 0x17ec12a86248ed7 0x1144fb45fb8c06 0x189619e838b138a 0xd4c1aa80e70451)) (q (w 0x1112199c3c10666 0x1b418444458262 0xd664d983588613 0x2d23b9c1f11381) (w 0x182a3c3c0bf0a02 0xc1c322460b860e 0x10ae4ae842a8c8b 0x70605c81c1017d))) (q (q (w 0x95439783430121 0x32c0d340918722 0x161c0c6472f8192 0x1e261e48504831b) (w 0x2f7a1d7c331075d 0x2e8a0f3c1e70b36 0x143c28b47998726 0x1e763798adc8a2f)) (q (w 0x1ea62cb87c90bc1 0x13fc3dec4df0991 0x1f1e078816a8f8b 0x1206375848108c1) (w 0x11823f8c3370a09 0x29242c1466d8cda 0x3140bf4583841e 0x33e1a380ce818b)))) (q (q (q (w 0x15602d80550e0d 0xde202dc4c70b65 0x5fe33f854d0a0a 0x1322263cad51629) (w 0x12c22e5c5c50b96 0x642ae483580e2 0x268a237c22b08de 0x12545b2483988da)) (q (w 0xd1409d83849077 0x1ad409c483d8d6e 0x2106152844e8273 0x292421c50d0bbd) (w 0x8145f342e785ce 0x4bc4644845873a 0xedc15b8190908f 0x25c433c85e88323))) (q (q (w 0x37400a88fa876f 0x14dc1844849935a 0x180458e83888613 0x1ad430d8255116a) (w 0x404083857c8c03 0x40408387068afb 0x212e0988a148203 0xe22426c09d0ff5)) (q (w 0x20aa301c6030dd2 0x149a428c7e303b6 0x164409e48538f76 0xd0c48b413d8a96) (w 0x2e841bf828d113f 0x18741828395010a 0x1344463430584aa 0x114422686d9058e))))) (q (q (q (q (w 0x8da268cb57159e 0xde2459c6930d96 0x31a043c377010e 0xa6c3d940c78de2) (w 0x45610281148f67 0x18da1a6c6f10699 0x1aac08e46378b62 0x1aae0988798823b)) (q (w 0x17ea346c6c30d19 0x1aa426345fb8d6a 0x1a462ba8690898f 0x2fc05b82dd0149) (w 0x3ee1f480fa8f33 0x22544278a35102d 0x31c40b980fb01e2 0x152404e8085073a))) (q (q (w 0x438f821d0aee 0xe7638f800081f7 0x31c40de836d0019 0x31541ce8085137e) (w 0x15dc10e80fb0732 0x28b440b40fb8002 0x2743ff88950e56 0x226210ec0fb0a92)) (q (w 0xfa407c436d8c0e 0x1ffa07cc21d01f6 0x3e41c8821b8436 0x3ec10d40f981f6) (w 0x201407088548437 0xcb6196871c87d3 0x85c15984550355 0x3406580cd1762)))) (q (q (q (w 0x3f40328255102e 0xe4444a81bd145e 0x86c196855b0b1a 0x27407d821d01f2) (w 0x10a2032c5490002 0x6f42d78091045e 0x86c1c8806500fa 0x438f80010c0a)) (q (w 0xe743d0863880cb 0x3361b6889a8123 0x11ac25a84930379 0x3ac0788927001a) (w 0x4302809101a2 0x2461ce80850aee 0x26fc31c846b02b5 0x28bc2d080d10ab2))) (q (q (w 0x1a8c00086050a92 0x24444a8817073a 0x193c4894091813a 0x15a407f87530736) (w 0x156423584b508ee 0x1f0451785a101a2 0x1a8c00086050a92 0xe74042857704c2)) (q (w 0x84444a8091040e 0x2252048c09d0122 0x43c50240f9813a 0xf44070835503ea) (w 0x3e424e886d0ffe 0x217a032c0650122 0x6f407f81110096 0x43ff884f140a)))))) (q (q (q (q (q (w 0x196032839d0122 0x337464b8b1115e5 0x2462a484bd0b22 0x2f6207dc91f1671) (w 0x1b5207eca050216 0x152407e87ff0a42 0x1a8c00085d500ca 0x1994290802281fb)) (q (w 0x1ffc2bb86470de6 0x430285490d46 0x8e07e80650a7e 0x1a4c4b782d90bf9) (w 0xab4502410b8d5a 0x42c63d85c1123e 0x181432386f30f3a 0x8c032853f0002))) (q (q (w 0x1bcc4b6402381fa 0x14fc07e80230c8e 0x8e000860500ca 0x191c2db853112d9) (w 0x19605e86f30c0a 0x2f43238601106d 0x40118065123e 0x3f605e800080cb)) (q (w 0x17044168b3b10bd 0x1844418406580ca 0x19460b410b904e 0x1b5a011c0230002) (w 0x145465340658b2e 0x4b41c78bc2821f 0xe2c21483808223 0x56e5658270825b)))) (q (q (q (w 0x320d5c0f517e9 0xe941bb41f58266 0x23c1844207874e 0x275c04681ac8423) (w 0x221210bc42f084a 0xefc48c421b813a 0xab61e88450843b 0xace16682d50bf1)) (q (w 0xcc41bb8a0f06a9 0xc2603d87c685b3 0xcb619e838d06c9 0xd960d685850b65) (w 0x5321b6c6f515b9 0x1044341439d83b2 0x3d407689da874f 0x15340c14425867a))) (q (q (w 0x10a62af855b0a96 0x10be09985751735 0x3222ac33d1279 0x305400640218042) (w 0xe6462a8477885e 0xfec5a844bd8aea 0xb0c276863a87f7 0x148c0ee85e08587)) (q (w 0x15d4217847e89db 0x148610c894488ff 0x3222298c4a704e9 0x16a248c4910102) (w 0x1d6c429405b8986 0x13043168c968a7f 0x123c27745698f76 0xa7c4b7871289df))))) (q (q (q (q (w 0x54c54481508aef 0x29c4260879300aa 0x156547810f1086 0x17e2268c4d10bc1) (w 0x22d7c2c50596 0x23c05d45f98c1e 0x103c38546018a6e 0x5c00e82768c5b)) (q (w 0xe8637a83a08c73 0x3202ac1d900a9 0x43427c4025804a 0x10440ed898289f3) (w 0x1a7c4ec8af88c9f 0x56a332c32907ee 0xe644ef415b8476 0x264c4274399909e))) (q (q (w 0x1a4e1fb884e8d07 0x307a36ac103162d 0x1fc1cf4495892a 0x1f942b9816b02da) (w 0x72c0ef81db1112 0x220c3ff889d087e 0xdac07f811b0212 0x46e3e580d10692)) (q (w 0xdda379c0231105 0xcc435284110236 0x185c59e411b9516 0x220c0008a0d18a2) (w 0x14242ec84d50236 0x165c03286770ab2 0x222419880d701ce 0x614054411b8f96)))) (q (q (q (w 0x2a604788c311d2 0x8d20c2c1ef08a1 0x1641c583f50132 0xed444a405981a2) (w 0x222404cc549013a 0x23c2e588830b72 0x1d7c42f814500b2 0x22404785cb1106)) (q (w 0x27444a8925011a 0x16e444485cb1106 0x3cc0884059811e 0xc1438f411183fe) (w 0x2f1432a89dd037a 0x4088884f07a2 0x27444a8889014e 0x2a43ff41119106))) (q (q (w 0x33a054c08900b2 0xa7c006858901d6 0x28404f81c30992 0x230c047808d0146) (w 0x16604480590ffe 0x23402c86c50151 0x2634219886c80b3 0x1f1405d409f909e)) (q (w 0x69c0d481910b0a 0x172c2b283648153 0x33e0ff80590b72 0x16c4444809f1129) (w 0x2a40d280cf0b5a 0xfc204fc1ff00b2 0x33e4c68895087a 0x33c444853b0b71))))))) (q (q (q (q (q (q (w 0x85c0c8886d0176 0x1ffc427809f035a 0x71c05480eb01de 0x27e0c0805903fe) (w 0x169a054c58d04d1 0x6a405488890b7e 0x7fc46180c90ffe 0x442054c18100b2)) (q (w 0x1ffc08d885f0c1a 0x6942d38889131a 0xfb442780a3077e 0x72405083f1112a) (w 0x2222051c1ff0302 0x3ac3ff898d0b82 0x213c44a80a30352 0x72405083ed07e2))) (q (q (w 0x60402c81ff0152 0x16143de40a3813e 0x2ec06484ff0352 0x275c05083150392) (w 0x1640ff80a310da 0x220a04fc09f0302 0x163406885cd12d6 0x60404f81ad034e)) (q (w 0x20ea04fc05903fe 0xce43f840a18266 0x2a60708bf28147 0x157a067c0e117b9) (w 0xf2432b40ef8a4e 0x46e2a383b48223 0xddc10382cd0bc9 0x1354587418186f2)))) (q (q (q (w 0x156428486d9034b 0x1944da867701ce 0x2cf20d4c3310b2e 0x153426a801d005e) (w 0xed44c8855f001a 0x34407580f111f6 0x7458741ad8b2e 0x70e47d89910abe)) (q (w 0x2e3c24788350019 0xb342c941c78aea 0xcc435288bd06f2 0xc24593816a8393) (w 0x8d65948476842f 0x8c442281151835 0x78c4d242698136 0x22bc4b783bc83c7))) (q (q (w 0x29641af4305853e 0xc261fb8a77119e 0x1eba18ac1d91501 0x341a28b8f0aa2) (w 0x15d42178ba713ce 0x19b43404365826a 0x1a8c3508884887b 0x14ee2dd86f288ef)) (q (w 0x204a2c2c0e112ed 0x27c442745898046 0xfac5128b548b27 0x1dc56243eb88c2) (w 0xb0c31d80b905ae 0x2202161c5410cd2 0x87c09a85ad8002 0x96417188210586))))) (q (q (q (q (w 0x264c16984590c9a 0x6fc1f583f507e6 0x277c4e2862513ee 0xe2c358842d0592) (w 0x72c56641bf867a 0x224c0df838b13be 0x6fe42788790a76 0x1bec1fb866515c5)) (q (w 0x224c427838b037e 0x96604e8880837f 0x204a161c3c10d09 0x10e44f942c9813a) (w 0xb8e21683fa85a7 0x69a008c011109d 0xdc347418d831a 0xe2e198837706ea))) (q (q (w 0x27221f5c44d03be 0x28c1b943f78432 0xcc465e40a386ee 0x16e6632881687f7) (w 0x35c07383db0f11 0x16c62d883b88b7f 0x3622e5cc210fd1 0x19c40bf40d98212)) (q (w 0x17961938afa82ff 0x196c33084cf0931 0x8f62a4823c899f 0x18b2305c2410c15) (w 0xfd4427460d8816 0x18b61768c408c4b 0x2d8a31dc5110bad 0x11ec27d46578b36)))) (q (q (q (w 0xefc1fa84a288f7 0xa6014884e87eb 0x1baa251c6190d65 0x213a27dc64d170e) (w 0xd0442740f381e6 0x18660e5878c8683 0x213a2bfc6fb0afd 0x8b442743ff87fe)) (q (w 0xe1e1c3884e845b 0x213a32dc8a5109d 0xf9c427436386c6 0xfce1f9884e87cf) (w 0x213a1afc35f109d 0x3dc4274665914e 0x3b6076884e81ef 0x213a07ac0f5109d))) (q (q (w 0xe5c427466d8d3e 0xe6e1cd884e872f 0x213a118c231109d 0xe3c427438d871a) (w 0xcf619e884e871f 0xe7a19fc33f109d 0xd74427439f8692 0x100e201884e86bb)) (q (w 0x213a200c401109d 0x242c42746719272 0x1a0649a884e8cef 0x213a342c985109d) (w 0x271442743ed87da 0x1a7e4fc884e8d1f 0x213a351c9fb109d 0x254c42746b39336)))))) (q (q (q (q (q (w 0x1bee514884e8d8b 0x213a389ca27109d 0xd24203472b940e 0x13d627a884e880f) (w 0x213a3a9ca85109d 0x294c42746638cc6 0x1e364ef884e8f13 0x213a3cecb03109d)) (q (w 0x2e1442743bb8776 0x7e00f884e8f43 0x213a3d7cad1109d 0xd2400543198632) (w 0x1ef662a884e8017 0x213a3e2ca1f109d 0x341c42747c79942 0x20d65b5884e8fe3))) (q (q (w 0x213a0fbc1f7109d 0x2d3442748379542 0x6ee0dd884e9077 0x213a35fc3490d7d) (w 0xd242d148539442 0x1c761a4871c8b47 0x213a025c04b109d 0x299c427417982f2)) (q (w 0x1c6e1a4871a90ab 0x213a1a7c34f109d 0x1bdc427489d99ee 0x14ae295884e8def) (w 0x213a210c421109d 0xc3442743ab8756 0x1e963d2884e861b 0x213a259c4b3109d)))) (q (q (q (w 0x26c42743118622 0x1a461a486908137 0xfa2222c445109d 0x4b442743498692) (w 0x6ae0d5884e825b 0x213a1f4c455109d 0x1094427432d865a 0x9a6134884e884b)) (q (w 0x213a22ac4bd109d 0x23044274235846a 0xc26184884e897b 0x542ae867f1339) (w 0x714173484f802e 0x2e005803c838b 0x48420a84170eb1 0x16002870d0e5a))) (q (q (w 0xb9e073852906b5 0x1be2294c0db0f05 0x3743f9472d8b42 0x1fce37b84b28f07) (w 0x71a337c66f1961 0x196a0e3c48f1716 0x19f454c465b871e 0xe6c1af48a586ea)) (q (w 0x8641cc48a781ea 0x22e61988378916f 0x70e4c88a7d0385 0xde41ba84c70009) (w 0x229245dc67f0a9a 0x6ba452c2410d52 0x1bc4171418d831a 0x8fc08c8378835f))))) (q (q (q (q (w 0x15d4099816a85c7 0x9c04a48c180e2 0x1bd418b84609187 0x23163068780862f) (w 0xfae07383eb12aa 0x199a1acc22306b1 0xd8a333c9a90322 0x22ea464c40301e6)) (q (w 0xb544ac48bb8cf6 0x1782168c6a505a2 0xd041b142d5986e 0xe4c1e1843c9197) (w 0x20341ee88648787 0x233656384f4887b 0x1c42467cb530451 0x147c2b148d1806a))) (q (q (w 0x151e2a3855c8ac7 0x1962469c51d0ea1 0x4cc0b446598a1e 0x3841c548d580d6) (w 0x7c4180844e8717 0x2106420844c91af 0xcc56086070bed 0x54433d8035009e)) (q (w 0x64c4ab81010ab2 0x13043c985f101be 0x11b45a9404f8d42 0x157c00e82290a96) (w 0x17c607085850ab6 0xde4ac80371179 0x1a94198850907d5 0x255a1f5c3d112fa)))) (q (q (q (w 0x15642ad84cd01be 0x246427d83f0899b 0x145a1f8c5350c62 0x158c03145178a3a) (w 0xd406b87050e2e 0xd628e8a570952 0x18e04c8c231409 0xd7a29ac6170f15)) (q (w 0x1b7a2fbc3970462 0x1fe220fc6dd083e 0x155c12446dd91a6 0x17ca36fc3c5159e) (w 0x19d433786c70076 0x2b3c36b89b50eaa 0x4c468403b87a2 0x1fb23c5c4ad0952))) (q (q (w 0x72c10985e10b32 0x23462cb8990917b 0x8dc4598347030d 0x4343804187915e) (w 0xcc04342378206 0x1d1c11b88b918ee 0x21e35282790e7e 0x9e62cb85991039)) (q (w 0xd1e2fe84970bfd 0x216a10ac5230429 0x21a24bc85d0046 0x198c18447478662) (w 0xa3c41f48b38cda 0x220c2dd888891b3 0x19b4349836291bb 0x2b42748a7691bf)))))))) (q (q (q (q (q (q (q (w 0x138425844e98d26 0x19b427444e589ca 0x1a1c34c836289d3 0xc160c4830491cb) (w 0x239e344869b06c5 0x176a474c2790bc1 0x1b34474851f1832 0x20442cd85da8a3f)) (q (w 0x72c10782190a3e 0x166e28e85d68a3f 0xefc22f86e708d1 0xb1c1ba86790dae) (w 0x23a6176811f058a 0xf2c475c3991035 0x10fc053859b0eba 0x79c3ae40a786ce))) (q (q (w 0xd9c21f88eb0796 0x79c4cf85d683cf 0x147c43c88e9014e 0x29e36682790d4a) (w 0x18942c186e708bd 0xbb408f851f014e 0x165c3d58454814f 0x29e46e8883014e)) (q (w 0xabc28287b70df1 0x165c36b86d90d7a 0x304076809b077e 0x30742ed40c18446) (w 0x18941e5c59703cf 0x147e08f869f00ea 0x9d428f80c10019 0x30641f804d04ee)))) (q (q (q (w 0x147e07986250135 0x147c060806b0795 0x13441f82770446 0x237444180a70b9a) (w 0x17545c7800c80d7 0x20fc3df807b00e2 0x13d2035c88300d6 0x1ac42f8135085a)) (q (w 0x165c3d5406b9106 0x220c46e85750f7a 0xf2a053c883126e 0x19c442380a70a42) (w 0x2374441811f0aea 0x234c293406b80d6 0x166c44940a78abe 0x30643c85970732))) (q (q (w 0x3021e5c99f0b95 0x237403585970f56 0x13a4353849e80d7 0x2254060c66d015a) (w 0x23742e9811f00d6 0x30608f80c080d7 0xef40b480cb03e9 0x23bc13f833f0d96)) (q (w 0x17dc11688af08be 0x3cc312820f0a3e 0x15b45fa41f5823e 0x9fe0948133001a) (w 0x1fc0f3c5cd03cd 0x165c08f827f02d2 0x174c060889503ea 0x17342e1818884ff))))) (q (q (q (q (w 0x23bc19f86cb077a 0x95c310418988be 0x115c1168681050a 0x116c0954257915e) (w 0x95c0c4868306ba 0x3d4076800d00de 0x47c22a834f04fe 0x22542cb87ab03ea)) (q (w 0x79a060c5d30182 0x225445b83a10b2e 0x1ac44180c10842 0x1664408406b91ba) (w 0x4ae07688ca8183 0x15c20c4c1350f89 0x4cc0b7804111ce 0x6600c826e8083))) (q (q (w 0x9a20f3c23d01f1 0x20b20fac06b0ac2 0x205c13c823d96c6 0x192c00642579112) (w 0x1c7c11685f7030e 0x430281bd182e 0x2394295820f0732 0x61e035811f0136)) (q (w 0x205c1cc82050479 0x81644482791126 0x95c00081f50e3d 0x1ac0c382050caa) (w 0x61e08f88df03ee 0x22bc14f8a0b08c1 0x205c32b882c847b 0x83c10242699112)))) (q (q (q (w 0x14ac32a86630732 0x9a2102c1f7023e 0x2984461426983ee 0x162c22f81a71156) (w 0x83c23186e705ae 0x7dc08f806b0ac2 0x61c1a0833f0136 0x814184889504d2)) (q (w 0x61e08f81870d16 0x1ac134ca130001 0x8140fb81f5107e 0x179404a4187830e) (w 0x69c0138a1709d6 0x118c1dd829b0f5e 0x9e107809b023e 0x8601e802102e5))) (q (q (w 0x305a01ec02300d5 0x1ac000860509e2 0x1a0c0c383f30d26 0x2560c3834f08b2) (w 0x270c33584ff0a89 0x1c9445b8af90c9a 0x25400086830c0a 0xf40c383e700d6)) (q (w 0xda40de8000812b 0x26e1f383f300d6 0x224c04d8763107d 0x13c4341409b80d6) (w 0xfcc302869303eb 0x25404d800115f2 0x2560c383e700d6 0x20ac40a81cf0fc5)))))) (q (q (q (q (q (w 0x189412b409b983a 0x73e01e81870d26 0x11745b481ab1835 0x73c08a8187012a) (w 0x34118828e8357 0x6ac3b5812502ba 0x61c04a845b023e 0x15840e78845022a)) (q (w 0x284a01ec03d00d6 0xf441f80950dea 0x201ec06b0002 0x273440b40958c0e) (w 0x152401e80f301a2 0x20fa01ec06b01f2 0x1404052406b80de 0xa6419087b3017e))) (q (q (w 0x117a037c0750432 0x14040e280a5080e 0x20fa052c0b5017e 0x14f426441158516) (w 0x1bac26c89c2823f 0x61e1c98c9882bb 0x20d20d5c4dd0991 0x36c39641c5826a)) (q (w 0x21d404a887a839f 0xe0412683ec83ef 0x20b2102c38d067a 0x77c3ff82578d46) (w 0x234397818c84ff 0x2802142c29b07fe 0x4409828b826a 0x20a216bc38f102a)))) (q (q (q (w 0x74441580010516 0xa3c1d5860505ae 0x72c14c831d045a 0x20b2145c07f071e) (w 0xa3e3ff86a303a2 0x3418885891029 0x7143898127051e 0xe3c351827f0516)) (q (w 0x26a145c7ff088a 0x4d41be82050b12 0x1e445381690582 0x72c19e80f50462) (w 0xb061c786a30d62 0x21437b85890af1 0x1f1c1c7816902da 0x15cc04d42d78d62))) (q (q (w 0x3b40b686f705ae 0xb0400681270f8e 0xe3c35186b10396 0x7443ea409b888a) (w 0x1a8c145809b03ca 0x8c414409b8ffe 0x1ffc09a888281db 0x26f451c41e58046)) (q (w 0x1d448f89e30702 0x340798089050a 0x49c0f288150fc6 0x1a8c358833d0262) (w 0xa3c12b81db071e 0x72c13f87ff0136 0x20542dd858880eb 0x97401f816901e6))))) (q (q (q (q (w 0xa3c03a87c5106e 0x9fc3ff838f0136 0x2f6201fc6b10396 0x26e01f807583ae) (w 0x4c644088210001 0x20ac21d87c70b9a 0x75c0f786b10136 0x4fc098409b807e)) (q (w 0xe3410286648263 0x20ac5a5843b0262 0x26c2e086b1102a 0xfc0f781d703c2) (w 0xfe01f81d7105a 0x20b204dc13f0de5 0x4c63ff809b03ae 0xfb401085e30f11))) (q (q (w 0xe3c07982d30756 0xfc0e5833d0262 0x276c00f832c8043 0x291c167861b0d0e) (w 0x9541c686b1067a 0x1cac37485fa803f 0x20ec11689db06c2 0x1bdc48f83ed01ee)) (q (w 0xe3425982d3003e 0xfc358833d0042 0x862de85a6803f 0xc940f5874d0fdd) (w 0x32c2db85bd0992 0x10fc00f80c9024e 0x7442c4401f8136 0x16ec04d80ed003e)))) (q (q (q (w 0x20ac0eb87fc803f 0x4d409f809b929a 0x4c60f788888197 0x30ba0f0c7ff003e) (w 0x1fcc1f6878900b6 0xe3c3f880f305a6 0x72c19e81e10d46 0x78600f80cb007e)) (q (w 0x7960f481df100d 0x7940d981d11029 0xdac0a286a303d7 0x1ff2102c1e1003e) (w 0x784102880909b6 0x1d43ff401f803e 0x1d409887fe80eb 0x1f8c0ed81b280eb))) (q (q (w 0x16cc26f89b11666 0x22ac02d85870086 0x3cc1d5889d122e 0x72c1b581eb0fe2) (w 0x5e435181450096 0xa6c1c78853106e 0xfc00f8075106a 0x3cc010889c8263)) (q (w 0x8641a838f0096 0x15cc2c481d101d9 0x841c786a302da 0xfc00f80750262) (w 0xe3c42584bd0396 0x7e19e803f00ea 0x1f62010cb3310a1 0x104442f403f8d86))))))) (q (q (q (q (q (q (w 0x77c6468ab88097 0x103454788c680eb 0x178422685110a32 0x3b618182f703be) (w 0x17c42148ad50e45 0x13f460182ab0c12 0x1a8430880e10b0a 0x231c3a283328263)) (q (w 0x5e62c785951602 0x23ea0d9c4c50b61 0x187c41f41db81a2 0x7ae01e87fe83c3) (w 0x26da102c1ff0421 0x33c07c4137826e 0x26004809e8423 0x22e204fc66d1191))) (q (q (w 0x10c418b42578d4a 0xa2e54080f8850b 0x4b2147ccab01f1 0xe3c212412d867a) (w 0x8d62ba82348583 0x71a01bc6a5006d 0x1c03741c78aea 0x260048554800f)) (q (w 0x1b92037c09101f1 0x15d424840918d52 0xb4e3528958859f 0xcca16bc6ad068d) (w 0x74c4d243098526 0xc5e37686668623 0x3ca190c0df109d 0xc6c41f41ad835a)))) (q (q (q (w 0xc7618e883e8637 0x20fa18fc31f107d 0x8b441f422f845e 0xc3e187883e845b) (w 0x20fa192c327107d 0x186c41f43278652 0xcb630e883e8653 0x20fa199c391107d)) (q (w 0xcac41f4341872e 0xc4e189883e8657 0x20fa141c283107d 0x20c41f407f80fe) (w 0x216042883e8107 0x20fa03cc079107d 0x8c441f407380e6 0xd1e1ca883e8463))) (q (q (w 0x20fa1a7c38d107d 0x95441f424d849a 0x1f603e883e84ab 0x20fa13dc27b107d) (w 0xe6c41f425384a6 0xa1e143883e86bb 0x20fa146c28d107d 0x98412e42898512)) (q (w 0xd86130862284bb 0x16aa130c261073d 0xda6227844d054a 0x17fa1bec3270519) (w 0x94c006438d84aa 0x2140f084b48723 0x5840b188d8872b 0x58e21683c282c3))))) (q (q (q (q (w 0x17821cbc7570b05 0x1ad41c643998b1a 0x12bc17f862e871b 0xd5a17fc4f70cbe) (w 0x37606e814f002a 0xd1c03c883d0019 0xdf6199837c829f 0xe6e1a380850229)) (q (w 0x31ba1c4c4ef0711 0x1c321cfc6b7068e 0xeee37e83a18d92 0x19a1dec34108c1) (w 0x130438b85150a36 0x37c01981930e0a 0xc7c189829e8067 0x1cfc001822880cf))) (q (q (w 0xf34387870b0242 0xd541ab865d0782 0xdd41c58377048e 0x1762001c3310d52) (w 0x94c49440df8b2e 0x64e28885dc8243 0x212189c3d10f95 0x5ae0b6816b04c2)) (q (w 0xd5e04281e1096d 0x27da151c6ed0545 0x19621bbc2550666 0x1aac64243c38c7e) (w 0xe4c1078b2d13ce 0x5041bf43e7826a 0xf3465143ed84a6 0x101e1c9896287ff)))) (q (q (q (w 0x20f4484843904b9 0x1c40068b8f068a 0x4d40b7807b010a 0x154409b802080e3) (w 0x4d40e5821718ba 0x1a6c34b860280f7 0x4d435784d3091e 0x83432787e2826f)) (q (w 0x20aa210c9231242 0x5ac07f812f1992 0x6aa212c85d087e 0xe7a0d5c5c90b86) (w 0x139c05c443984aa 0xcac14684b90086 0x2e629b84c303c2 0x10241c1832f18c9))) (q (q (w 0x8821c1c6af089a 0x10b446644458172 0x115e195802088ab 0x2052090c9030241) (w 0x11660688c8716f6 0x12222dc1130e6d 0x8c41af40498a06 0x1ac64340f581ea)) (q (w 0x45222ec16d02e2 0xa32231c8d90a66 0x12461bf8385113e 0xd0c1bf824d053d) (w 0xa3224fc7cd123e 0x1a257c2550652 0xd1422040078116 0x7400d88fa8117)))))) (q (q (q (q (w 0x9261e482488967 0xf8a045c1270115 0x12d6194864704aa 0xa1a07dc6b101f5) (w 0xfba0c8c3810322 0x11412e43ef8d5e 0x2be419180fb0856 0x10b42308285064e)) (q (w 0x1a0c126812c808b 0x137c27d40fb87e6 0x18c401f86db0d8a 0x4b61d4866d0d86) (w 0x1dda022c3330089 0x1fdc12ec1d901c2 0x8b44574323904a 0x10b419983ec8857))) (q (q (w 0x784129837c897b 0x56424f437d80e6 0x3402489d282b3 0x1ac03c8167029e) (w 0x53e0ec87768093 0x19a20b3c241131d 0xf7427e44c38c6a 0x20143f6871d0b42)) (q (w 0x13160ef8b3087bb 0x1f3c1f68c871029 0x844c1830b0812 0x1782185c3470fc6) (w 0x1b9c17043ed83d2 0x1a72170c135068e 0x3226cc3450aa2 0x236226dc06b00f2)))) (q (w 0x177a15cc2b9057e 0x21b41e585cd0042 0x1e1c02180b4857f 0xc7446c828d057a) (w 0xb580fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,17115554893907651393977002033567481880),(2,1744443222983347055652775141621764),(3,7121222422059109458053),(4,8892235963820800188561),(5,65288783381670813104136245),(8,436896446344929305),(12,1771072099552969424901),(15,100609676443681),(16,1008893187613794337),(17,1843287),(18,81923415318662),(19,77378373745311770945421364),(20,9002857885867223064628),(21,8560262138234951344264),(22,108312969494662),(25,16118715066326295502926085688616173577),(26,153824911779783880745878017585011828629508),(27,34088551882759),(29,20771581030850785925769298016452591660),(30,12953264180),(31,1153060609204003004),(32,4990007617581981817374267178803252),(33,113260906135695),(34,633899657944387578000385171496),(36,569517405213601089508321861672),(37,100059920719903),(39,17115676650268018514565553425794457625),(41,508942495712141344),(42,53331213148185),(44,87421711687821),(45,138553499295951),(46,436871705521192977),(49,3579060193707293900804),(50,68727664812092),(51,132503634845736),(53,84121834545192),(55,61578758774856),(56,65289927264466362994729108),(57,110510113611816),(58,279803768650328297666848866335),(60,84121834528808),(61,37222765414827005369482803858545057825),(62,110510113595432),(63,84122371432488),(65,110510650499112),(66,110511187370024),(67,30829637780739422731575300),(69,106115154256019),(72,3837386676579804168214),(74,7584145495),(75,1819489987478298665),(76,6510272532),(77,1008893188150665249),(78,2072663),(79,9334881261495541506100),(80,8523368657784918974599),(81,35665599322618872151064580),(82,23020803060350447482135944360702345729721173590069),(83,901258131553446905103243378708),(84,563003283762225177),(85,68726725247027),(86,139102986444852),(88,1671327),(89,131956832010345),(90,574459795199412832810801700904),(92,4888595566541888531566623011700776),(94,15436677225),(96,900805693891387464),(98,686641071869880262852758731574195205567320583862489497604),(99,139102114029751),(101,8265109719557211693089),(102,1135039062928752745),(103,563003285574164505),(108,247727118644125721),(110,238718269719232517),(111,563009333559304245),(118,34155733486830477711384607),(119,13429734148748377161748),(121,86321931657268),(122,6936804518167793008680),(123,86321663090740),(124,1015895),(125,9076667382909312073768),(126,15436677207),(128,1787946096174227460),(130,14905261979071758606377),(133,1080973872335757342),(135,53331481927712),(136,68725651234869),(138,8560118003803140194344),(139,1787976884513071108),(141,116006866133012),(142,391843407506776071),(143,596752992993573569665619337352),(144,35893517101965026810166544732173402152),(145,25993897505195122300600324),(149,9002857885865545457716),(150,77380587615855578128695348),(152,4169428082002412085273),(155,8523364146486898376857),(156,1085495069048840375),(158,8389353498),(161,7895918115861831000198),(163,14905478154053499658272),(165,1787959290313760772),(167,436879402505281556),(172,65591014940166058457374760),(173,35667148849124362691092516),(174,5192915902912300627595436560490528),(175,37781809897345815706386436),(176,70124191530241297738801192),(177,633899657944387578000385171609),(179,35667370430758767011749929),(181,4381498184319708211448209474748469),(187,31435023117832311015792677),(188,240188478024654652073356656680),(189,88253983147315782721110020),(190,2324550991755692310558),(191,25087350827038277195972612),(192,2515310964047142346650864492707862),(193,3320765254175459262470),(194,436884902009765913),(195,7932969250889076621465),(196,9076766458802043297844),(198,465521675725584822268471689356),(200,4990047223805073543605530114949160),(201,508960090381475872),(203,141304223498304),(204,1153058959735447742),(205,4058752127206894788649),(206,1319596477093814276),(207,869283249304879120),(210,4132561604457372418052),(212,37783064370518422949650485),(213,8560262145931734466696),(214,47455983794665820695101495),(215,9335151485721333129389),(217,626459623230327427493937692812),(220,279801652587471656091822325789),(221,7083837984370923388952),(222,16108011625),(223,869295340913229876),(224,7674638255618497020040),(225,309518863138819477317527896084),(226,968374536742576180),(227,8523364150336397279385),(228,255033179546553311831286497284),(231,68723503505433),(237,81917307691044),(240,132506789158952),(241,6509797401),(242,711654509541597217),(243,6510272580),(245,12952436760),(250,5192920853160968250519298239725620),(251,1035945575462084680),(252,9076653871010919268502),(253,4612217497064990793783),(257,725163654659670032),(258,7564070381167729320071),(259,531458295094239254),(260,725166955476254736),(261,139103724642493),(264,53332152852505),(266,508960090381066257),(267,534850851397385166723711402130),(269,139103657705574),(270,9445872508949924913213),(278,95118829191208),(279,95118829854760),(280,90718635196456),(281,4353872999243007352887),(282,7933005276386017091636),(283,1751930493294796804),(286,633900867054507997431529406636),(292,68723436593172),(293,455608181404075797544974852105),(294,100617059360808),(295,14026547232),(296,30830818381368988665061396),(297,100616522227752),(298,127005875298344),(299,30240126844950),(300,139103255052384),(302,436879403981725721),(304,864792845494951977),(305,869283249036984348),(306,292187097019033137788999819302),(308,16106840105),(310,4169450606598088564777),(316,138548934877277),(317,128104313167912),(318,126455716831369),(319,6751945215879168663576),(320,29140413980717),(321,128105521225768),(322,1085473625686343855),(323,8560118009300832780328),(324,8560081975006121230376),(325,6510272544),(326,8560118009300832550952),(327,8187994189),(330,14905261974673376526368),(331,292763115857379348),(334,4353724365611360051225),(337,1139543210634698909),(339,4021714505176212094980),(340,508967238012370989),(342,562985691106377760),(345,4353900032386247680047),(348,8744801627218558124072),(351,72543814286606656295010401),(352,9076694401206528942132),(353,35738087759897),(356,139102583488540),(359,64987179291706597158600849),(360,61026586763311),(361,34088551882790),(362,64684910555972235048960032),(363,70126220951341722898841734),(364,5192774759006482977148132640604180),(365,76472675441731484377055377),(368,9482648889211904794664),(369,4353679326865501970439),(371,4026966021),(372,131957436235919),(373,72844791187259170231672977),(378,35737282273297),(382,76473450412161358250614934),(383,7383104139014942495836986222895145),(386,4422043195277309655705327420801170),(388,1315086829279944744),(389,2497976135480277202082596326578839802001924136),(390,9334881253798960111668),(391,106114751782952),(392,6509813789),(393,562985691240636436),(394,68725986549785),(395,76473634974207928319148221),(396,8892127868083760144436),(397,106114751766568),(398,97318390079528),(399,132503030833192),(400,29138735931397),(401,58034269197229966573887541),(402,106114751537192),(403,132504104607784),(404,132506789404712),(405,132503030603816),(406,128108608430120),(409,106115288719400),(413,8523265057949247438998),(414,12282388532),(415,12550823988),(416,106115287646248),(419,101717107744808),(420,1134990677303009301),(421,391858251249393671),(422,1139544862318452929),(423,101717106917416),(427,72845750562080487002808360),(428,6087988544859135189012),(430,101715093651496),(431,846777896022474804),(432,131957033582633),(433,9002857885867223187508),(434,7933005276387560652953),(435,68725651152941),(436,2398355982997856133142),(438,8892375605649107067056),(439,869283245211238428),(440,58337681405931764137042065),(441,34088551759894),(443,1040437629077045288),(445,819740900598718518),(446,8892235973168259457064),(447,855785096552431766),(449,4361173682033456724448184197447709),(451,828757449729155124),(452,4990047236499938428759249318625430),(453,35666484797865655720460309),(454,8560329705973257527336),(455,101717107744820),(456,824250550828695592),(458,72845750530553640209555496),(459,9445602257234933522472),(460,121502545084448),(461,70125113953016125653721128),(462,436866207963070484),(463,7932924208294592192552),(464,1824008427962155012),(465,855784546461073558),(467,436884902009823263),(468,14430093516),(469,6789185535630768283700),(470,4353895502397200211990),(471,562985691240636452),(472,65799077862112404608388538584489230360),(473,12953575478),(474,68725986967572),(475,4612194960922965811241),(476,544759509646406076895413289100),(477,1824008428297699332),(478,77378373754336014173110312),(481,4169450606599632183369),(485,1080973871396167761),(489,950363987329343654),(494,1134992878205313048),(497,71939646596753318401589398),(499,7969961819877565243545),(500,7932928714642998607924),(501,2535541388632547150648101807915032),(502,436899746759057437),(503,1139543211305869501),(504,633901773896685380911670829213),(505,106115557072948),(506,869298642467872793),(507,9445602263833815228561),(509,35665710034617308832768041),(511,508942496181952557),(512,139100905906228),(513,139100905775156),(514,8486204919017993150497),(515,77380144655275139320225945),(525,1432179870104207390),(527,77380587633871627583193260),(528,67705786457160229979947063),(529,53332488216601),(530,304928894278262827684682354769988157972533),(532,414374051570679814),(533,869299742516346920),(535,7933005276386017091719),(539,855785096551489559),(540,8523364136590958075944),(542,9297978754047796494389),(544,869295345343078550),(546,2687544725317015527289725417533444486715211816),(548,1080973873946370102),(553,1139516820946346144),(554,968380035038740532),(555,72846045570350429480747041),(556,554643384510183891817174835250),(557,1318507669546836975705700224253956),(558,65288783381671362860073000),(561,574473698252265853157117050920),(567,10773267874351486959653),(569,7969916788280344584325),(570,1842034374364053553),(571,15436791927),(572,4169432591651031146543),(573,4058747610963487825934),(575,64987179224154252283945096),(576,42540367076657264214541907287900389560),(578,2292169807571370176393482675994628),(580,27204004132632391682940934),(581,1080990364607520792),(582,981902929958609095),(584,4990047222293879299030754662613032),(586,69823804979442337566736519),(587,117659958771766),(588,34156250045217882449068076),(591,828762948294066216),(592,292768064196567069),(593,8892402627247341117606),(599,72846303856306410151280680),(601,37936842579973),(602,8892371076209278369832),(605,869283249036443676),(606,968380035038765096),(607,77380587377136757713928349),(608,224306412503116),(609,77380144857950869467300013),(610,508960089106292767),(611,3837386691972967055367),(614,27808614634409443637919769),(615,2292179711696996158189207577559084),(616,309514329667076999896604573728),(617,8523364151435908800665),(620,9335151503865355362451),(621,84122438541352),(626,8744729581171271843976),(628,139101979811892),(630,508960090381082641),(636,328793011045695495),(642,17531453724441157293981700),(643,4169459609948582707241),(644,563000534513369133),(651,37480869791098411579678748),(656,65289410719603500095029393),(658,30240126869509),(659,1639371844329447468),(660,17044376592406),(662,9445818460806728720560),(664,31435060011321008660488230),(666,328789163828887559),(668,4612104896077579534380),(669,225),(671,4132561602807366795308),(673,2361467001749404704798),(675,14160527380),(679,4132561606655657492524),(689,53331213426705),(690,2072790),(691,27203708975695270909239300),(692,15053106175678301700140),(693,1153060608667254972),(699,73752998410183410258919596),(701,508960090381033489),(702,19647369056666439204921348),(703,1139543211641413805),(704,10200981525),(705,9445602261634255134873),(706,50581091942425),(713,9445818439364641030196),(718,68727060668489),(719,70126220789195642498285734),(721,711652307565264917),(722,1103486374659940518),(724,9335151509363181977757),(725,19647332212725034982252566),(726,123159664459872),(727,4353900032386247565359),(732,85766269476914),(735,37781182613461273590161429),(744,8855446071661163970592),(755,1139544861982818492),(756,562979093835259945),(759,563000534983155748),(760,27808171872003882517594137),(764,6912925737),(768,61964864639088882328150158),(772,4353940564784773193801),(773,4169428067157797052452),(774,1751935993403334700),(778,139102583701558),(780,9445602264933594439713),(786,106115556941876),(789,563017031214342189),(790,6530656369331193782345),(795,9445872489157440684189),(796,468412297619251205),(797,62128917282895),(801,160950945671151469604966121478),(802,4612194960923569856553),(804,117660629925952),(807,508942495712010257),(813,9076653868809882615860),(814,1819489987679658030),(817,9335160519309470924852),(822,16980549684),(823,554003234286264358),(825,1761484),(827,9445872513898733871156),(834,9002857885867558862900),(838,76473561025074554004021396),(839,106115154231348),(840,4361215774716056541024262223462453),(841,139101174472756),(847,846777894210412596),(849,100615985504308),(857,9002839868169843277876),(861,1080995317645164711),(863,1008889885857587221),(864,1139543212782575799),(866,139100905914420),(867,218256615055366),(868,6174179347),(871,725165861937610782),(874,2089231806845254059076751081005060),(878,7379382245354241794072),(879,562987890935029813),(880,32989040255001),(887,1139543212447031489),(889,1843414),(892,68725651243028),(893,9445872480361213517876),(896,213856219611140),(897,62569327476838052316414088),(898,216055242866692),(899,218254266122244),(900,968374537145335967),(901,213858904293420),(902,222652312633348),(904,224851335888900),(908,869295344537772182),(909,1080947480969256981),(910,85772107948053),(912,1837530776884445216),(915,15717068780756244143063044),(916,3350805),(920,3350807),(921,77380587615855029379383470),(922,65288783485255803959713928),(925,35737819324445),(926,3318049),(928,3252517),(929,10134151238),(930,3350821),(931,3763383518155996602372),(932,4169401049959085973511),(933,468430989786751023),(935,436878302993653782),(936,8389402704),(937,968380035038961716),(938,217707194990636),(939,106115288473640),(940,222105241501740),(941,224854020571180),(942,33852284393686771224117264),(943,5838921753),(944,222657145061452),(945,7584014377),(947,37479061866046405432672284),(950,3187007),(953,436884902009708561),(955,247715573772001300),(956,32989040255005),(958,3219781),(959,3252549),(960,1747420847360221188),(961,238718270792998917),(963,7637744768020833730696),(965,123616502338691271628070930),(966,1085473625417711668),(967,47832447107091),(968,27381252195),(969,217709342736460),(970,27112816739),(971,463901001410486280),(972,515045321926098099812703469702),(973,463904850171043881),(974,968375087236636724),(975,725165861938012224),(976,968358592548855860),(977,1298230213516694210677405271506948),(978,1139511871331786804),(979,342312608973602825),(980,68725986926624),(981,10805321820),(982,1139516820879048857),(985,7121222419309793493125),(987,468400752277233669),(991,13422633001),(992,8389042205),(993,18135842856281024290144260),(996,8389271629),(997,32989040254996),(998,828762948696899734),(1003,42540427933790804778581710232823988384),(1029,8855473044871222468647),(1039,819740897712709653),(1052,53331817504841),(1053,86321663098932),(1054,968375087236694163),(1056,35738289020960),(1057,53331616145440),(1059,65289927228437564365152392),(1060,247727118711201797),(1062,139102583455768),(1066,783720903834050612),(1104,56630687973455),(1105,1080990366620786742),(1106,3837386676580274069545),(1108,7919558678),(1110,68726725247044),(1111,12953575596),(1112,29139205824534),(1113,9335160492920587583540),(1114,1071984270166614182),(1117,19608222563467931959372534216841691140),(1118,58336611332624456618737688),(1119,7121303483549437304856),(1120,7933005263191407755399),(1122,19647369106213182938324996),(1123,3320765255823988736044),(1127,27203708975702418741567492),(1128,68726725287956),(1129,68727060832329),(1130,64986551926765506207555719),(1131,436884902143959057),(1132,8560118009300698333224),(1133,833201119059836952),(1136,292763115857453076),(1137,1153060609204256956),(1138,1022420481855356980),(1145,531454995955310607),(1149,30240126828564),(1150,37478951172067865758367772),(1153,968384434159108228),(1155,9445602261634255151257),(1156,855785096552530070),(1160,105007722922016),(1164,9445872508949925167261),(1167,12819292332),(1177,1153060608667254963),(1179,118207768879236),(1181,689133764974657566),(1187,7969822186295728988181),(1188,65288783381671362859958405),(1190,711652310518341665),(1192,2140029502323630850052),(1194,32989040255012),(1195,3320765255824928448516),(1196,531458844581601318),(1200,53331817308189),(1202,9445602264932790042685),(1203,9445602264932789231649),(1204,508960090381426720),(1209,62128916791313),(1213,138001393885276),(1214,563000535318700052),(1215,83015275585556),(1216,68727664689229),(1221,30240126828569),(1222,563003284097769497),(1224,68726725246996),(1226,68725651431484),(1227,68725651308604),(1228,37386952409108),(1232,175375997321260),(1234,6509821981),(1235,8892199942722308931744),(1237,531470389453570070),(1242,563000534983155732),(1245,4353724365611360108575),(1249,9445818464106941358256),(1275,869295895434641574),(1279,126457259827241),(1282,712726),(1286,391858251249369095),(1294,9445872477612367298735),(1298,132506654875825),(1301,1108018015457779889),(1309,9334903781686459678748),(1311,309519165997544756919897989124),(1313,7379517371482253041727),(1319,4169401060404647960601),(1320,6493974569610130817105),(1323,4169432588350818648072),(1326,31131979875570177766735876),(1327,106115690315806),(1328,106115355779217),(1329,68725986951200),(1335,508942496047636512),(1336,17594266624019),(1340,19345063877848428137775132),(1341,4575283472122610548780),(1343,4353845966649724026900),(1344,8389402656),(1349,1761310),(1350,68725986828313),(1351,6510305312),(1352,85768416796697),(1355,118210385412126),(1362,539803519761609985081052635269),(1363,15435898921),(1365,7121289990349184696480),(1366,62128917159968),(1367,10469777440),(1368,10469777433),(1369,14831853600),(1370,2361467000100271521822),(1371,2361467001749538963486),(1373,9445602263833278406813),(1374,118210922348574),(1379,118209782145156),(1382,16912228384),(1383,68725651284027),(1385,8892199941621991858333),(1387,22542136057861),(1389,138552894521374),(1392,14631493836),(1394,4132561614353581309996),(1396,141295566585920),(1397,1085494518957662409),(1398,1135012121739755550),(1399,118209714241566),(1402,1085494517548261569),(1403,968375087236792479),(1406,1135007168165814326),(1408,224306882388046),(1410,66498484090639526938181777),(1417,463906499438460975),(1420,35667149065323536439697440),(1424,53331213099025),(1425,6510092317),(1431,1139545961628442814),(1432,62128917127200),(1433,711647912471830561),(1434,7969822186296535220247),(1435,9445602263833815384224),(1437,5838921759),(1438,2804229396311381688324),(1439,62870636653085369849487496),(1451,563000535318634528),(1453,34088551882774),(1455,53330877587481),(1456,62128916783121),(1457,53332488216605),(1459,1139540462862344349),(1462,9076770979996205965462),(1466,53332488495135),(1467,436884902143926289),(1468,436884901674221599),(1470,62128916733969),(1471,67624126308374),(1479,1040449724912705683),(1490,98410317651988),(1496,8523251547150365376678),(1498,1085495069048881318),(1500,224853684822022),(1501,68725986852924),(1504,53331213148177),(1513,139104396042430),(1514,123615321494837635043082244),(1515,626473226744648405331644784657),(1524,9445602264933327044669),(1527,139104194404535),(1532,1139543210634780829),(1533,1153060606586691772),(1534,531458295094239270),(1537,6644531220),(1547,16107765865),(1550,711654512695975969),(1554,309519165997490710974851874822),(1556,5638802049658628493307348600946706),(1557,30830486416546749686530052),(1566,21762140573662811898560516),(1568,4169459613798484222000),(1570,1139532215585702045),(1571,139103053660317),(1575,7933050317332106633369),(1576,18135842874295424141901830),(1582,64987179116064012466552977),(1583,15717068780757343856017412),(1586,35737685082141),(1590,9076870068535266394247),(1592,7969822190145161552008),(1594,508960090381090833),(1599,55616491367525793297137797),(1600,1139541563112169662),(1601,65289927187904618030112904),(1603,86321931657350),(1606,1842007985816510510),(1608,70125630574459423940616337),(1611,8389492827),(1614,508942496182009897),(1625,35667149065322985744359456),(1628,4353900032388126728239),(1631,4169432579004164341805),(1632,53330676457501),(1636,292764215905869846),(1646,8389353532),(1647,1783461190794838047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2074029 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173405a82bf1111 0x18841a38135093e 0x131441742bd90be 0x12441178390857f) (w 0x1b8c1e58398845f 0x8bc46c82b7063a 0xae435786c309b2 0x131441642b9893e)) (q (w 0x2bda1c8c89310f2 0x21b41c882b90d16 0xd1c09a86ff05c2 0x1240e586211112) (w 0x1bfc2b2885f057a 0xae611686848093 0x51a15ec1d90bc1 0x20ba170c57d0e1a))) (q (q (w 0x21ec400839180aa 0x1fdc3a788248733 0x136659888308923 0x25343ff887900aa) (w 0x1fdc02a882489bb 0xb8226ec4dd10ce 0x54c14b81070642 0x1afc04d8a71029a)) (q (w 0x21ac44687fd1056 0x124170c5cd09ba 0x139e02a887489bb 0x7bc4438b3110e9) (w 0x964324884d013a 0x12437f80b309ba 0x94c0a083e88093 0x100415c4141869e)))) (q (q (q (w 0x3215cc66d069e 0x94c01483630192 0x247c1c0824d0d8a 0xcf433682b9093e) (w 0x217c3588049069e 0x131457740498dfe 0x32642b885910c6 0xc7404687870991)) (q (w 0x1f74129c63700fe 0x72c0e981dd101e 0xa642e188250ba2 0x1fc59f431d8536) (w 0xbd426487e909fe 0x210c40d88c70c6e 0xa6c14c84c5151e 0x1f921b1c10f0542))) (q (q (w 0x206c463820d05ea 0x1314547884306c6 0xa842e1810f09b2 0xbb422683c11982) (w 0xa643998409089e 0x2a3c03a43638d5e 0x21f441382f707d3 0x1024226844f06c6)) (q (w 0xbde35782990e66 0x72c0f282530041 0xc7417b829b0532 0x127c14c87330876) (w 0x1abc0648347026a 0x2b82064c0490b86 0x20ac25088150c6e 0xa6c39984090876))))) (q (q (q (q (w 0xd1c09a849f0532 0x170c064886b10ba 0x3262b280490d5e 0x33742cb884309a1) (w 0x94e598889b07a2 0xf442cb80ed08a1 0x94c43f887d104e 0x8431080b481db)) (q (w 0x4d424f80ed0396 0x217c2e6886d068e 0x220a05ac8890192 0x3b605980c98002) (w 0xae420f40b5816a 0x19b442f82538df6 0x2d41ae80490d86 0x3d415b88d88533))) (q (q (w 0x62c3d0800d00f2 0xa6c11683ab0c42 0x1a8c0e281890282 0x170c42f86af06ba) (w 0x442d4079816a 0x165c16a88868313 0x7c444818b8002 0x225403c86490312)) (q (w 0x1e605980b50532 0x94a05ac0ed05c2 0x94e1a786c30cda 0x130214cc01f1599) (w 0x94c14c429b88ea 0x165c28e82bc8533 0x21c43fb8825056f 0x94c14c887310ce)))) (q (q (q (w 0x2d4444834f0f3a 0x1e6024807910be 0x7c2d680b30315 0x94c03c88950c92) (w 0x2cc024885f016a 0x210c64684c08093 0x2cc441883a7151e 0x1e608783311626)) (q (w 0x1e603c82bf112d 0x209c2268b1307d1 0x1e4521887b10fa 0xa03cc33106d6) (w 0xcc458981df0886 0x175c2ab80348007 0x147400187cb05ce 0x77c4188827105e))) (q (q (w 0x1734059856100f2 0x155c3c54003828a 0x5452b403581ae 0x44c03cc7110306) (w 0x1f2c47d81810232 0x210c2cc8b01006a 0xcc435285e1151e 0x18fc26040b58a3a)) (q (w 0x163c2ca80350552 0x6dc20a85d70392 0x1f2c06b82e70a3a 0x94e31f847a8317) (w 0x6d45dc85d71602 0x1f2c0c58b5b006e 0xa9465f418b8a3a 0x105420b87668533)))))) (q (q (q (q (q (w 0x163c03c8b00854b 0x1e401a899880f3 0x163c1298b010306 0xdc0da81130bae) (w 0x62c14c82a516b6 0xd628e80b503a6 0xe024800310d9 0x12b203cc59707d5)) (q (w 0x157400a854b0a2e 0x39c25988fb0abe 0x1cfc18487548317 0xffc08987010e0e) (w 0x26ec208824716b6 0x31940c58b130d4a 0x1734415418b8662 0xf440898c50836b))) (q (q (w 0x62c1238b5b07fe 0x22340da89bb0822 0xc445887710d6 0x12405983310d4a) (w 0x1884146400381da 0x60c2cc855881db 0x2ff4089867f07ca 0x3b411c837306ea)) (q (w 0x1da4006802f00d6 0xefc3b080f50256 0x2a3c421884105da 0x2de41d38411021e) (w 0x19b41ae86a503be 0x100c403406b912a 0x235407a800c8257 0x1f5407984030f4a)))) (q (q (q (w 0x7a42e6835d100e 0x2cc5eb8b310396 0x1ac44a866d0d86 0x94e2e688308317) (w 0x224a035c06b0316 0x220c035818b91a6 0x231a035c0b30002 0xdd45fe867d1632)) (q (w 0xc0c22680ed0472 0x2ab4547805305da 0x1a940ef8b790822 0x1fc3ef40ed8166) (w 0x21ec1ae864f01da 0x1ac43a8abd10fa 0xc02480b30002 0x26a001c88910da))) (q (q (w 0x17343fd406b8b9a 0xc598809b03de 0x94a076c0b30002 0x3b4401888700aa) (w 0x3b605980010006 0xaa6208810906d1 0x1fe443a81ef157a 0x124001800101da)) (q (w 0xc0c2d540ed8166 0x7bc5bc84110212 0x3b6076886c857b 0x21ac3fe82a90369) (w 0x1ac05980011102 0x3b443580011102 0xe05980490006 0x1262e486ed0259))))) (q (q (q (q (w 0x2acc49940ed8d5e 0x15aa096c6ed1212 0x102422683bf1566 0x4d424f8633025a) (w 0x220c42f86ed068e 0x4b60018acd0002 0xbf213fc27f10bd 0x127c0f282a3188a)) (q (w 0x217c1a381350b9a 0x1fc39a42bf8b92 0x18543f08829068e 0x7c40e582bf0af2) (w 0x1d043da42bf83be 0x17bc5dd85270452 0xf4406f859705ce 0x4d424f82a115b6))) (q (q (w 0x217c06483470caa 0x4b40ef82bf04fe 0x2f40a280030002 0x1fc106811e825b) (w 0x205c3f285c30656 0x47e39d85630b92 0xefc22685cd1485 0x20442e184c91232)) (q (w 0x1bb41b585c9023e 0x47e00088830e76 0x408f80ed1105 0x47e0968003159a) (w 0x444181df1515 0x1e444a411f823e 0x47e05e811e825b 0xa8c40380550fd9)))) (q (q (q (w 0x2042114c85f0b9a 0x132411488590546 0x2c2114c5c90b86 0x9fe16488290546) (w 0x8a430a87fb09ce 0x87437042298002 0x330437687ff102e 0x220c2e485c30992)) (q (w 0x40018cc10452 0x3b42b2421d823e 0x2b32001c003043a 0xa5c36a406b80d6) (w 0xb0c45888491626 0x2a0440288990692 0x1e4402421d8662 0x876000821d03de))) (q (q (w 0xc08f806b0191 0x2a040f787fe8007 0x21b405e800280d7 0x2f628685d68007) (w 0x222208fc46d0a9d 0x159444a40038006 0xafe1a38c828453 0x233a001c53b0005)) (q (w 0x19e433e862b0c12 0xb9c66e835506b6 0x268420c42c98b3a 0xf0c3688c0285ab) (w 0x17ca170c6a10c12 0x18a424c42f7890e 0x75c154403b8076 0x10a464b84ce8553))))))) (q (q (q (q (q (q (w 0xbf627c82e1184a 0x36c27c82e10851 0x3b444a40db8b42 0x83c18d8b368607) (w 0x1bc43ab839707fa 0x20340e985e08613 0x218c411851d06f6 0xb940c3431d90ba)) (q (w 0xcae5f7842d0ca6 0xc2418e835b818e 0x2f043f5431d8b9a 0x127c2e68833000e) (w 0x12f40458135001a 0x1d5c18e888f10ca 0xd6c42c431d8006 0xc76001831d10fe))) (q (q (w 0xd6e40a80351035 0x10fc1ad83111111 0xd6e184803d0166 0x157c26386090305) (w 0x39433d854d0a96 0x20c440389610b32 0xcc4352835b1056 0xc242e6803d0166)) (q (w 0xf6423c875a86b7 0x1de4390867b078e 0x2044060896103a6 0xd6c43b8893104e) (w 0x173401e80b3063a 0x2d21adc0030612 0x21ec417881903a6 0xc241ad888b112e)))) (q (q (q (w 0xf4059843f0b9a 0x2b6a1adc31d0006 0x226c44c887f006a 0x10fc18e835b111e) (w 0xc76001803d0166 0x4d400684db18fd 0x83c3ab84bd0116 0x2174469886286b7)) (q (w 0xda62cb84ec86c7 0x1c40a881b0fa6 0x4d41ad800d093e 0x6c41b184bd0116) (w 0x1e01e87c10eae 0xd8e2e6835b1045 0xd8e1b185cd100d 0x1c42c835b1021))) (q (q (w 0x1e01e87c106c6 0x120c08c82470121 0xd8e46988888123 0x1d6441c82451175) (w 0x314438685690792 0x10a406b80e71772 0x22342cb80bd0a12 0x51404883630662)) (q (w 0x20c2048c03d0d4a 0x1734415824591a6 0x1c05985610122 0x175c0448a508123) (w 0x23540b48129001a 0x13b43ef832500fe 0x6b410785cd104e 0x21dc44988110b2e))))) (q (q (q (q (w 0xf400387c10eae 0xd8e2e6882e800f 0x24444588d3112d 0x1e001831d000e) (w 0x1b0c06383fd0901 0x87a048c42d0de2 0x20142298091117a 0x200c0d8851d00aa)) (q (w 0x17343f7421f80aa 0x1abc0488ada863b 0xe9e0f1880686e7 0x1abc10f831d06e6) (w 0xc4440c421f8666 0x244188881086e7 0x173410f887f104e 0xc42f83331112))) (q (q (w 0x200a10fc0070d5e 0x6021d5c03500aa 0x1b84084898b0a52 0x1a9419883ab0ffa) (w 0x7ac02a88888303 0x311a0c0c43f0302 0x204445886770b92 0x76437886c30212)) (q (w 0x21dc43f87f903c6 0xc3c42a41818302 0x804187c45f0636 0x60454542018866) (w 0x17341c841818166 0x604445887b1002 0x6060038003043e 0x1f8a10fc3150ffd)))) (q (q (q (w 0xbb417c8aab0426 0x16443688539099e 0xefc1ed82e10be2 0x1afc40a82490592) (w 0xccc10f888d0ffa 0x87e3e086a110be 0x87c43b83150ff1 0x20ec18d8304843f)) (q (w 0x934310835f11b2 0x27dc09d82310d3e 0xcf407d868f08aa 0x4ee25e83330d5e) (w 0x87c4158245104d 0x200415b882e843f 0x87c445889710f6 0xc42f85cd0276))) (q (q (w 0x60400385c30166 0x87e02a87fe8277 0x2a3c02742459112 0x7640c985e10f52) (w 0x21dc44987f90b2e 0x1b74401404f848a 0x91405e85f0848b 0x91619885970a12)) (q (w 0x10a417e874b0a71 0x92427c82e107b6 0x22343fe86bf0dc2 0x131c59e4245848a) (w 0x156c31484b30cf6 0x3844c886c90abe 0x21dc44987f90b2e 0x117a122c331048a)))))) (q (q (q (q (q (w 0x824124c3250c4a 0x20c43f4881b0866 0xc7459081e311a6 0xc3a15bc341087e) (w 0xd041b788150c4a 0x73a164c82b0866 0x22343fe82c901b6 0x204206dc04f056e)) (q (w 0x10cc3ef82090492 0x209c2cb857b03c6 0x36c43b88930ff2 0x10fc02782450682) (w 0x1d1c259855e809f 0x10cc22f834101c2 0x10141cc832507ea 0x15ec4b487e70396))) (q (q (w 0x225c43d88010b2e 0x60409d804f1116 0x1e00180b3000e 0x13e37a816310bd) (w 0x1abc02783ef1129 0x10a2027c003000e 0x210c40b80e50b32 0x2ce37a84690396)) (q (w 0xefc1f787791039 0x102401b80b281b7 0x21e437a80db08c2 0x160c01e804f1112) (w 0x1c37a83270eae 0x8bc46c404f8006 0x1f0440b40b3893e 0x1d5c2c1803d01b7)))) (q (q (q (w 0xc00386f5064e 0xfbc022404f809e 0x1abc40287f50277 0x4ec56d41638dea) (w 0x15437a86af15de 0x53c416413b82c6 0x1ffc0c0c0e102c7 0x4ec2e683030413)) (q (w 0x1143bb88588277 0xfbc07680e103b2 0x4ec43f87f9104e 0x4ee37a85cd0d5e) (w 0x17343ff83151059 0xc003804f0276 0x23ea001c5bb1112 0x12cc52b80150026))) (q (q (w 0x561078948800f 0xe00180fd1105 0x17242e183f10991 0x203a027c6c30dda) (w 0x21ac438879f134a 0x48400640fd8396 0xd1c03880eb01e2 0xc66088170aea)) (q (w 0x8340fe830a8243 0x20541e783828277 0x3f4090888d0276 0x72c1a38071026a) (w 0xc2ba8085057e 0x123457b844481fb 0x8bc015834501d6 0x3f40f0831f02c2))))) (q (q (q (q (w 0xafc038849f0b86 0x1abc42f8347026a 0x3f60018575010a 0x1324090c4e50bcd) (w 0x240c2b885c90d12 0x3c40d081a30b86 0x15d4357815501d6 0x10444b982028277)) (q (w 0x4ec0b780ff16b6 0x11fc0e5818f0aea 0x1fac327883282ab 0x11fc0fe820d02aa) (w 0x4ec59a8b5a82ab 0x554418889b0822 0x7f40e585751502 0x1e7c438413b88fe))) (q (q (w 0x4ee09d815588fe 0x104454780750899 0x4820d0c1df02c3 0x172434484c9188e) (w 0x170c48183bf0ae2 0x55c07580f10f96 0x3ae2ba86af01a2 0x3242078c9730fa9)) (q (w 0x1324552852f0506 0x2240d9856f0b86 0x8407841218252 0x3ac348893b0242) (w 0x5142b080791066 0x684042813b06d6 0xc07e83311626 0x3ac07f869082af)))) (q (q (q (w 0x1e4208889b16b6 0x5142b081571062 0xdac2e680850276 0x21ca0abc00301fa) (w 0x68624e81ad01d6 0xc0908b610fb9 0x1b22090c82510e2 0x14243aa81c90d8e)) (q (w 0x3c09088730b2e 0x3420b8415048e 0x3fc0948b5b04ae 0x20940d086911182) (w 0xcc41b585cd02ae 0xc04280fd0276 0x2c4c0b080f08243 0x5e2078c1cb0662))) (q (q (w 0x12cc2af855d1966 0x19743aa870d0d8e 0xdc22681130782 0x1fa420888d716b6) (w 0x1a9458980f11062 0x7f443681cb0662 0x3c607e8121041a 0x1a4441780ff1991)) (q (w 0x486437836b0b9a 0x7f40298161105d 0x226407581210396 0x3c4437889700f2) (w 0xc04285610276 0x582029c0fd028a 0x2c4c2e6880703ca 0xcc439d881b1032)))))))) (q (q (q (q (q (q (q (w 0x11e4263895081e3 0x19ec1ec83c70966 0x25843bc86c90abe 0x21c440780e50b32) (w 0x14c078833110de 0x3ac447405381fa 0x34422c8313085e 0x1cec40a8421084a)) (q (w 0x214029886b111a 0xcc41b580030aea 0x1abc027405381fa 0x88c0ed816a809f) (w 0x2d6c11c828901fe 0x2de420889bb05da 0x2b6c352836b010a 0x1b1c47d40eb8aea))) (q (q (w 0xa241e082230eaa 0xc0401b844d0472 0x2de420889bb05da 0x8340fe87eb1066) (w 0x226458980eb0396 0x514042856100f2 0x70a075c3310d4a 0x5aa078c3310a12)) (q (w 0x39c0e480ff0f56 0xf2407880d101ae 0x21bc2cb81a90a12 0x127402780eb10e6) (w 0x1954198836b0aea 0xcc42dc40eb83c2 0xc075812190da 0x14e444805301fa)))) (q (q (q (w 0x21b40a285610259 0x3ac027812081d7 0xc07e8053037a 0x14442ef40539112) (w 0x1d414d845081d7 0x1d840a38413081a 0x1d65478aad01d6 0x1c3461e82f50eb1)) (q (w 0x54c14b81070642 0x3f616188b114e2 0x41e03a88030e36 0x54c3c983210201) (w 0x76454780eb155a 0x1fdc0708491104a 0x48615186728203 0x15742ca819d02f5))) (q (q (w 0x48c19a854d0d92 0x22c40a983210062 0x3f607080fc8247 0x1ffc0f780e10246) (w 0x3f2091c86d0ac2 0x21ac3fe81b503ae 0x14c001849d0246 0x41e0ef810681fb)) (q (w 0xc72091c33102f5 0x1cfc0914107820e 0x384424814d046e 0x872083c10703de) (w 0x41c39d87ed009e 0x1cfc0bd4107893a 0x384424814d046e 0xcc4083812383de))))) (q (q (q (q (w 0x1e40278804820f 0x1cec2b0848b0fda 0x13e1988123020e 0x53442482370f01) (w 0x1b844c582ab01c2 0x48e2cb80f0820f 0xc02785cd0645 0x1ff414e81b4809f)) (q (w 0x3f4352804f10d6 0x1d2027c5bb00a6 0x6f4064405383be 0x228426a895680eb) (w 0x152403781e701be 0x8a2037c88301f2 0x127403740fd87a2 0x224407e82e70caa))) (q (q (w 0x13c00180751112 0x13e436804f0de6 0x1e9407a80410019 0x1061ae80f30806) (w 0xe04014824d0d89 0xae43e6891f158e 0x19b4357833d069e 0x2254027802990be)) (q (w 0x4b600f8a8080df 0x22220a3c3d7039d 0x1bc42f8157825a 0x7c2ed406f809e) (w 0x118c118800c82c3 0x4ce1ae81330252 0x15d403882c10055 0x1c61a786af010a)))) (q (q (q (w 0x205a037c06f10d9 0x2ab454780eb0372 0x15d402082350396 0x2254357888906ba) (w 0x106037804f0006 0x20ea0b5c2a90ffd 0x1c0c264868d040a 0x1f9402c808303fe)) (q (w 0x1662e284030cda 0x19b43618bd7105a 0x5ee1d387ee82f3 0x5ac0bc8ab10ffd) (w 0x1bc02780410006 0x8d2020c889112a 0x5ae2cb835d0f56 0x1aa0bcc1f118e9))) (q (q (w 0xc020888902d6 0x3b44494041809e 0x1eac0b8416b912a 0x2142ba835d0266) (w 0x7843ff859706d6 0x5c20ceca8d1126 0x2142ba835d0266 0x22240ce816a8343)) (q (w 0x1bc02780030082 0x3242dd80c910da 0x5ba037c1bd0083 0xd7403880f30266) (w 0x18143ff80850aea 0x4ce02780030082 0x150405c848d06ad 0x1c40d085c30442)))))) (q (q (q (q (q (w 0x2142ba835d0b9a 0x10430281330ffe 0x1be027800300de 0x3b444a8a8d1111) (w 0x1bc0278041037a 0x223c0f1881c8083 0x165c4ca83b480df 0x16ec020886c80e3)) (q (w 0x86c30388868083 0x6c03140b9813a 0x217c44181e70132 0x55c0c781339112) (w 0x1040278565112a 0x9e40f485da82d7 0x22540ab88890266 0x104027816b0aca))) (q (q (w 0x10602086f310da 0x83c00a893708b9 0x562ba8757010a 0x31c419280250149) (w 0x3074005817302e2 0x2d8c411400b8396 0x96406885d06f6 0x5cc07f80d105b1)) (q (w 0x1bc455781cb02e2 0x2c557404f8d42 0x2142ba8847009e 0x222402087570006) (w 0x2142ba8847004a 0xc02080150eae 0x6f400088831122 0x764402400b8a76)))) (q (q (q (w 0xda43e840159066 0xea2012c8050fde 0x142c2e480bf011e 0x13e01283250bae) (w 0x22c40758a8f0acd 0x20c3c340a583b2 0x10c404686370992 0x84c23288af084e)) (q (w 0x2361fe86f1064a 0x53c3ea81ed020d 0x170c04687ff01c2 0x84c027408d8b9a) (w 0x201401285970106 0x2342e681811126 0x2a4408340259112 0x6d2027c00b0ffe))) (q (q (w 0x13c40a87fd01b2 0xc020885f004a 0x228c0c440258016 0x2adc33d8478809f) (w 0x8e444a82d3076a 0x20c55d82890de2 0x7b440987e1064a 0xefc15582231052)) (q (w 0x262c0a7810703c6 0x1fec44280e10dc2 0x104449843f0002 0x94027800b0006) (w 0x122c0678884809f 0x13c30380b9019a 0x2e012800b1126 0x13e44580951101))))) (q (q (q (q (w 0x2c046c6050191 0x14ec4498025009e 0x2cf431f82f68017 0x1b5c3148a3f0cea) (w 0x165c5dd8cdd0db2 0x13e1928370804b 0x2fbc44482790bb5 0x2db412681cb0ca6)) (q (w 0x313c0c3813506ca 0x1ac4001835b0aea 0x2560208333085a 0x24635880911129) (w 0x15ec1df804f0fc9 0x10b404885970152 0x24644487ff0666 0x120450e83bf1749))) (q (q (w 0x1bc436180c70e66 0x2252066c42d0d62 0x24438e80cd01b6 0x1041998893012a) (w 0x6f406485bb0016 0xc9404188d88017 0x1a8435288608107 0x1f5c0d185b48123)) (q (w 0x1a4c33688b30b86 0x1bc436184e9015a 0xd0410040958d5e 0x22bc02740cd8c4a) (w 0xd7c3f280d9845a 0x15ec42f816301a2 0x189406688950b2e 0x7ac55881eb0682)))) (q (q (q (w 0x2224020800b1126 0x1040058341012a 0x2ab44ab8b5e812b 0x205c0e680eb151e) (w 0xc24e81eb105a 0xd7c07b88890082 0x1d4c22a800f0462 0xd04449809501f6)) (q (w 0x16ec35780410016 0x10dc0a6400b80ea 0x251c1bc400f86aa 0xa34111823911f6) (w 0xcc4042857511b2 0x24419381e10ffe 0x1d43ab87fe80eb 0x104005800310be))) (q (q (w 0x207c21e835880eb 0x2bf4042839711b2 0x10fc3fa885d11b6 0x241c59d8806812b) (w 0x2fa40d440db872e 0x1f0406d87fd117e 0x168a06dc88301f2 0x26459d83bf15a6)) (q (w 0x1d5c3fe87ed0352 0x27404a87c101b6 0x127403a888301f2 0xc9c00181e10caa) (w 0x1d6020800b0dea 0x2364143807304bd 0x25619381e1050a 0x225206dcbf90751))))))) (q (q (q (q (q (q (w 0x195424e80db0246 0x1bd40f083270a5a 0x5ea06dc88901c2 0x14a207bc14504ba) (w 0x3dc41588150212 0xc42f80db0b9a 0x36e03a80410016 0x220c108875f092d)) (q (w 0x2ca03ac07501b6 0x1ac4042808b026a 0xc9c0f087ff0666 0xaec0ac83948167) (w 0x21404588d9005a 0x10b4233837d03c2 0x1ffc19983270dea 0x78429680b30936))) (q (q (w 0x1ac4022800306fa 0x1d400583270dea 0x384007402d8082 0x119c1df81cb005a) (w 0x1ac42168333008a 0x2c37a832700ea 0x252007c53b0082 0x1bd419383bd0856)) (q (w 0x127432a81bf0682 0x1a4c37a81f4805b 0x784193802d07e6 0xc020800b001e) (w 0x21b4029882c8007 0x2e44485cd1126 0x1734084809b1049 0xcc40a2884901ba)))) (q (q (q (w 0x11240c4400f8e8e 0x10660b80c8805b 0x7bc598400b8016 0x1d64c68228808b) (w 0x8c44185bb0015 0x15d40d5400b8016 0x256247832d010a 0xc843a340b38ffe)) (q (w 0x217c44481ef02a6 0x2ce2f580b301c2 0x3844bf86ad0711 0x1a64384809b0ffe) (w 0xcb40598255071a 0x2c4368095091e 0x39c15340b38006 0x79c06f834b01ae))) (q (q (w 0x220c07c85490132 0x2c24e888910be 0x247c2cf40c98166 0xd1c1cd828d056a) (w 0x36e12a832d010a 0xc00580c90ffe 0x2c03a88888017 0xec4057400b8166)) (q (w 0x135c03488f303e6 0x1a63ac8aad0a32 0x2e29d800b10d9 0x1d612a88b5073d) (w 0x13244e1845702b9 0x172437685c30b9a 0x191c35688950d86 0x2222057c0030652))))) (q (q (q (q (w 0x1d43ff407980f2 0x191c057807910be 0x1584001800b0652 0x1b0418b88e280eb) (w 0x2be32386ad0dda 0x9542fe8687112a 0xca432386ad10be 0x2222007c5eb001e)) (q (w 0x2c03a800f131a 0x12ba007c86d0006 0x49c21a84db00ce 0x22d41a383e31762) (w 0x1604323832904aa 0xc2cb897d10be 0x142446240678452 0x39c2a48a0d0c86))) (q (q (w 0x1e419883af01ae 0x26342cb806712fa 0x2c11483d11112 0x2e29d886d001e) (w 0x1bc410581af0479 0xd240a6400f8d5a 0x4fc0078015100a 0x169434a834301fe)) (q (w 0x9541bb818706fe 0xc42f842d0666 0x20b2007c8890016 0x4fc3ff80e1073a) (w 0x9540c3837f01fe 0xc42f842d0666 0xefc02740678016 0x5340ea87e306aa)))) (q (q (q (w 0x1afc07f813f1056 0xdfc19788150ffa 0x9541bb87c1030e 0x19c42e842d0666) (w 0x3e0058003001e 0x3204230863d0c59 0x20b2027c6f10416 0x147424240678226)) (q (w 0x6dc05a4075800e 0xcc4352837905a6 0x2d6c033807480f3 0x1f7a01bc2d3006e) (w 0x2044060821507ee 0xde204803680cf 0x1c6c2e6814f1061 0xdc02740759006))) (q (q (w 0x225430885eb0b9a 0x2c3ab800f0006 0x1864598404f9126 0x1844640863d1882) (w 0x173410580370de2 0x184400580030bd6 0x13c03a800f112a 0xc240334037801e)) (q (w 0x209c12e87f90eae 0x21fc37885cd0416 0x2c001803710fa 0x222443c818b001e) (w 0xddc34c838c801f 0xcb4247885f006f 0x13e001800b001e 0x25402785cd0411)))))) (q (q (q (q (q (w 0x21a007c003001e 0x6dc2ed404f8966 0x384027855e80cf 0x2222027c3310b2e) (w 0x1d6114800f801e 0xdfc01b804705ad 0x1a641998255085a 0xc016808d06ee)) (q (w 0xc6c146402d8016 0x1944006857700fa 0x1a641a288b50926 0xddc01b85a507a6) (w 0x217c216833304aa 0x2c001802d065a 0x49426d402d801e 0x12ec068816d02e6))) (q (q (w 0x459d80990216 0x22243ab85791106 0x30ac3a18168806f 0x12cc25d80d101ae) (w 0x79c59d80990c76 0x224c4418549141a 0x165c01b849d010a 0x1f0419887571112)) (q (w 0x13e02787fa806f 0x2cf40fd871500d1 0x1e4439c87010e1a 0x1b1c25980d70c22) (w 0x2cec04c88031772 0x15240678a0d03ce 0x165c284804f0002 0x13e3e083310d4a)))) (q (q (q (w 0x1ff435f82511101 0x1d40168037009e 0x10fc00185eb001e 0x384468400f8016) (w 0x142c3a88894805b 0xca4444836d0dde 0x2c001800f064e 0x1254006400b8a76)) (q (w 0x239419f822d04f6 0x27c3d2830d01ea 0x3e1ae840301e6 0x3414f865118d9) (w 0x3d4472833f045a 0x3cc04f87a5061a 0xde1ae86ad0806 0xa600580291129))) (q (q (w 0x13e42f833d0871 0x2052034c12d10d9 0xe1c034886b028e 0x2ec4006891f0ffe) (w 0xd3c12a883d0282 0xc027885f067a 0xfb2014c0290016 0x224c40b851d0b32)) (q (w 0x1a604a804f90f2 0xc0058895001e 0x1a2007c88910da 0x21b4001800b006e) (w 0x3e44a800f1112 0x21e444980450ffd 0xde007888910da 0x78c4168059102d))))) (q (q (q (q (w 0x1ffc5be87ff057a 0xa400780370016 0x2254444886d1126 0x77c097882c801f) (w 0x1fc10685e102d2 0x3cc43c87e50a3a 0x165c0bc804f06ba 0x1ffc52788788053)) (q (w 0xa644985970052 0xc014809500d5 0x2224007886d0016 0x1ab40248894801f) (w 0xde5ba882c8053 0x21b401485cd0b2e 0x2224001800f0016 0x50a014c229001f))) (q (q (w 0x64408a835f00e6 0x2ec448f843b045a 0xd3c12a80db070a 0x11619686ad067a) (w 0x26400d8b2300c5 0x21b4027c88303ce 0xc020804510be 0x116444800f0016)) (q (w 0x165c42f86a3006d 0x50c35940378016 0x247c21d80470d0e 0x12d45d88bb50bfa) (w 0x217c19e834f04aa 0x191c00586ad006e 0x11400780030652 0x3c005804f0052)))) (q (q (q (w 0xdda007c88910da 0x2b444a4029867a 0x154066882c806f 0x1ffc0f18879102e) (w 0x116005800f007a 0x20a01bc58d006d 0x1fac312804781b2 0x13e0f5834100de)) (q (w 0x15ec02784e90ce5 0xcb400581eb006e 0x3c02288930006 0x133401989aa806f) (w 0x64c2f0814d02a2 0x764547810914e2 0x78c40b80cd105a 0x165c42f86a50ffe))) (q (q (w 0x11424e8893006e 0x2c0078029007a 0x270c33940298006 0xc9c37a86470652) (w 0xcc01488888067 0x11a014c003001e 0x102019c6250682 0x15ec3f040378052)) (q (w 0x16340f188130066 0x225407c81eb015a 0x20b406688168067 0x165c3ff842303c6) (w 0xdc19688930066 0xc005800f007a 0x298a014c8890052 0xdb40e588950a16))))))))) (q (q (q (q (q (q (q (q (w 0xca4444878d0cc6 0x3c1a08029064e 0xe00580030d5a 0xc01188830b76) (w 0x113c082844c8007 0x104c04b82948017 0x210c3b0800b081a 0x77c43e8a8f021e)) (q (w 0x90c29a400b80a6 0xc0058888801f 0x1e4c36388e08017 0x3c31f802394f6) (w 0x175c417858f0b2a 0x147428386610b9a 0x2af44ff86cd060e 0x2c44482530053))) (q (q (w 0x14c449400b8006 0x144453d84ce8067 0x177c1e683c10b1e 0xc1c3668a6f0bb6) (w 0xd8401540378c26 0x2ccc1b28165059e 0x132c01b81cb00f6 0x170c40385c90992)) (q (w 0xc6608aef026a 0x173400585750066 0xda005c03306c6 0x20bc04d802b955a) (w 0xcc001800b0b9a 0x2e444803304a6 0x18fc2c785950045 0x141c00786610bae)))) (q (q (q (w 0xb6a007c3070a3a 0x321c0e080b705ba 0x2041028537011e 0x132c01b81f10fc2) (w 0x171c2e784c9188e 0x7dc660881303fa 0x2e40298829001e 0x221c00186cd110a)) (q (w 0x7bc015400f813a 0x2204443800f109a 0xc04e800b110a 0x14c540889a8017) (w 0x34462e400f83be 0x1fbc0e580cb1666 0x165c4c68a8112fa 0x2a2a011c8331046))) (q (q (w 0x32e40be402b801e 0x184c3b18645110a 0x17e4443403388ee 0x1af40078033112e) (w 0x17bc36b82250cea 0xac44a859707a2 0x2e444800b0006 0x1a944dd80531015)) (q (w 0x1fba014c0290057 0x1343aa813b0296 0x1e5c2058225044e 0x2c4c3cd83ad0c16) (w 0xcc4352882f100e 0x1cec21f836b04c2 0xc183800b0056 0xc00580290b9a))))) (q (q (q (q (w 0x94c44340298aca 0x2c001802b0052 0x26ec0da4029813a 0xa444582590482) (w 0xa6001800b0d4a 0x1734014800f1059 0x2c4c567803a801f 0xf442f48cdd01be)) (q (w 0x3c44a88850b2e 0xcc435286130ec6 0x3e01480030016 0x102c4cb811f0351) (w 0x165c1e885e901be 0x225c44d8b130f36 0xc0058331001e 0x92c35f400f8052))) (q (q (w 0xc4c4dd80ff0f2e 0x223c12083ad060e 0xa4007888b111a 0x2c1b586a504c2) (w 0x1c62005c003087e 0x21b2007cbef0d76 0x120c3a440298016 0x4d4007886c8057)) (q (w 0x3e00585c910be 0xce0ec8ad70149 0x1324265821f0ff2 0x217c08080c70b86) (w 0x3e001800b001e 0xb3c29b8361096d 0x132440787dd0102 0x170c2e4831116c2)))) (q (q (q (w 0x40442b8575026a 0xd8425c40378006 0x1f6c5fd80810a6e 0xcac2ba86f11476) (w 0x180201dc5c30992 0xcc3f687d10426 0x2fbc39982e905be 0x132c01d885f085a)) (q (w 0x17241888b610992 0x3c01b86f10b86 0x3e35780030016 0x1741d3819f097d) (w 0xb940c3831d0b46 0x297c5f7873305be 0x3c41288230de2 0x173435780030016))) (q (q (w 0x55404087dc801f 0x3ac5478488806f 0xe45458035036e 0x132431e84cb0336) (w 0xeb420485c9165e 0x184c35786cd0f36 0x27444185c30d4a 0x220c00780291122)) (q (w 0x224c001800b013a 0x15c4068811a801f 0x219c2ba82cf18ba 0x13b43ee820d11a6) (w 0x203c0808825026a 0x1abc2cb87c10b9a 0x2c434885710e6 0xa60018763001e)))))) (q (q (q (q (q (w 0x3c43c88d31129 0xf9c29087d2806b 0x15d442f81350726 0xd40148b610622) (w 0x219418a87f48077 0x201455680328083 0x298200ac1b1002a 0x2dc05f804303f2)) (q (w 0x10c13e80ba808b 0x1b400683450746 0x10b4357804500ee 0x15bc2b68472808b) (w 0x142c0478045158e 0x17242e185d70992 0x13b41ee87d10426 0x10400a8597062a))) (q (q (w 0x3c0d880350076 0x2af200ac0290006 0x3c01acadb11a6 0xf9c403403b802a) (w 0x173456d8aef0f82 0x144451f40458aea 0x157c2eb82270a96 0x165c0168585076a)) (q (w 0x173456d87ef0b46 0x5401d849d008a 0x560148003001e 0xc014c7631105) (w 0xd8a00ac0150077 0x11e4008045862a 0x231c5dc822511f5 0x2ab454785db1602)))) (q (q (q (w 0x105420b81b701d6 0xcc4171879b075a 0x16c1dc404d8d4a 0x3404487990b86) (w 0x20462e88c10252 0x142c3f3820f035a 0x175c276881910f6 0x20042cb87c111a6)) (q (w 0x974026889910de 0xc007800b0362 0x31743ea404f802a 0x175c4038523035a) (w 0x165c3e084bb0b9a 0x3fc01a849d15b6 0x157a02ac6a5075a 0x1e0c081810d167a))) (q (q (w 0x1fbc2d185970996 0x17342e18adb0992 0x15401a849d0b92 0x3c00583ad152e) (w 0x5419886a50006 0x13e0278363009e 0x1202ac0d70d91 0xeb43cd802b000e)) (q (w 0x22ea003c6a50c26 0x1a9447d83b5044e 0xae12083310bd2 0x9401c82b3156d) (w 0x1c01580e7000a 0x1e6c19885e90ec6 0x15402686a5075a 0x2cf2003c6130b2e))))) (q (q (q (q (w 0x1e0c086855f0c52 0x1c070802d0262 0x22142cb83ad00aa 0x1a94198804f112a) (w 0x2c0018763002a 0x1e4448893001e 0x1bcc003400b8b76 0x83458240078016)) (q (w 0x20b402988888017 0x1eb4436400f8b9a 0x8643d640158f3e 0xc4400a880f0fa6) (w 0x1a2c01f401596c2 0x21ac10580258882 0x1bc4012402b832e 0xac00a88250416))) (q (q (w 0x17342e184c9001e 0x217c09a80070b92 0x8c01a4015912a 0x1b1c3e1402380a6) (w 0x15c23e84aa804b 0x321c62e88770a1e 0x337c4638025005e 0x20ac40a8413081a)) (q (w 0x33740e580210046 0xedc32282e714de 0x1f04366861307a2 0x4dc12d87988047) (w 0x219c3ee808f0102 0x1ecc006402b901e 0xd9412d80430796 0xe4c04587190676)))) (q (q (q (w 0x142c29181cb0056 0x165c46985d70bb6 0x321c0c6400d826a 0x96c1a183f90126) (w 0x22c38c84410676 0x21ac40a82630726 0x13242658023001a 0x1f042e485cd0b86)) (q (w 0x1c42f8135002a 0x155c0bb400d8006 0x5619887cb06a6 0x2ab4113851d1679) (w 0x23ec2af80550bae 0xb8c072859903a6 0x219a011c6a50662 0xdac130880f006e))) (q (q (w 0x144428c815e8057 0x1a9417188d30bae 0x165c02a85250662 0xbe35e8064805b) (w 0x105c13240378792 0x1a9411d82d105e6 0x154c25440398662 0x1e4c3ca82ff0466)) (q (w 0x1c04383870d0f62 0xa643b382070226 0x1e42eb80150b1e 0xb8c29285eb0a3a) (w 0x8c35283310c26 0x2d9c3e940158072 0x71c29b84e109be 0x82c43c86f117f6))))))) (q (q (q (q (q (q (w 0x11ac06885468073 0x1e6425888c10142 0x14dc047848f0aea 0x1fac43f820f0102) (w 0x540158039103a 0xc003802316c2 0x132c2e6800f001a 0x20b42e485c30992)) (q (w 0x3fc10b40158b9a 0x2e3c36781ad04ae 0x201c02a85050aea 0xb401b88d3006a) (w 0x1b343e085e90b2e 0x3c1988007002a 0x1734001800d0a4a 0xcc3ff40079112))) (q (q (w 0x17242e184c90996 0x222454580070006 0x116c1fd40079126 0x26ec208823b16b6) (w 0x36352833105c6 0xec003c5bb000d 0x561348886801f 0x1e0018007001e)) (q (w 0xc1c0ef804b089d 0x4d44888908801f 0x8e19e838f003e 0xaac5fe864111f9) (w 0x744305824102ce 0x2de42278c9d1116 0x2a2c18386130822 0xc1c011809110be)))) (q (q (q (w 0x2b82015c003000e 0x100c079868d0b52 0x9b40e581e50c4e 0x184c336851d1662) (w 0x4ac2f3402d912a 0x14dc0e384e31646 0x2042e184c909ca 0x209c24785750b92)) (q (w 0x19b45eb87d5005a 0xc1c011800f0d86 0xc2e688950c26 0x21b444480070056) (w 0x1ffa007c007007a 0x4444440238022 0x3c00387ff0ac2 0x1584011400f8006))) (q (q (w 0x3cc46087988047 0x79404785370102 0x19cc01a809b0042 0x72c0ef85c90b9a) (w 0x3c36680071502 0x1c01e886c801f 0x443fb400f801e 0x1c00780228057)) (q (w 0x7643fb40078006 0x77c577400f952e 0x1c4444023803e 0x105420b8754800f) (w 0x16ec003402d8146 0xc01480079126 0x1e0018007002a 0x2a3c08788430ec1))))) (q (q (q (q (w 0x39c31c8998802b 0x2f4c44a4029844e 0xc0038aa70067 0x2bbc0908806806b) (w 0x225201cc8950b9a 0xe601c885b04fe 0x1c40b812110bd 0x3e44418311112a)) (q (w 0x220c01dca8b1112 0xab2021c0f9007f 0x10c444804b83be 0xb3429a8700809b) (w 0x149c0d2817d0f62 0x17bc36f80df044a 0x39c06b89950ab2 0x13e1e88597136a))) (q (q (w 0x72c0108c5d104d 0x1c32a804e80a7 0x22240218003009a 0x2bac34b84d2809b) (w 0x217a027c7bf0ffe 0x10c026859702c2 0x25ec232404d9112 0x101a02bca250332)) (q (w 0x200440c86f5041e 0x2f4572405990de 0x17bc26a8225034a 0xb9c5dd8cdd0db2) (w 0x14d40c1405b8b2e 0x157c0d2854b017a 0x89c1a888d1076a 0xf2416a82cd04e2)))) (q (q (q (w 0x165c02a805b07b6 0x18e09c886c80bb 0x183c031831500b1 0x1f0442f805d0c0a) (w 0x17600386550006 0x19642b803d0fe9 0x1c37a87ab0b25 0x1fdc09a865a80d3)) (q (w 0x165c18a806500d2 0x102402e806b8d5e 0x176021804d1516 0x1b650281b70515) (w 0x9ba037c1bf10d9 0x17a402883510a86 0x135433c81f30db2 0x1b1c238828f0f52))) (q (q (w 0x84404c81e701ce 0x430b85970f82 0x1cc037885e80e7 0x1dd43b8877d0e7a) (w 0x185c036841b0ede 0xc02e88830002 0x13402180070caa 0x17a429f40439112)) (q (w 0xf4419880df1776 0x2eec29386d8809b 0x110c2ed405d8b2e 0x165c30687b100ba) (w 0x10c2088a8a80db 0xbaa039c22900df 0xc6413888550472 0x7a43f082af1026)))))) (q (q (q (q (q (w 0xf545ab87730db2 0x4414806d0542 0x165c03784110812 0x102c2078073009a) (w 0xc00386550086 0x30c454888280eb 0x11c43c2872901d2 0x1b640f4801b09aa)) (q (w 0x2d5c0c280711776 0x1d430b806d07aa 0x1bc0398597009a 0x1c32a840b081e) (w 0x1b602186a50006 0x105417180250ea9 0x1a945458331082e 0x3e444180030a4a))) (q (q (w 0x3942cc83a0804b 0x105c17182a50eb2 0xe9419885250d4a 0x220c00180251516) (w 0x10c036802581f2 0x205c48c889480df 0x1324003865515d2 0x17242e180e5077e)) (q (w 0x1bc11288fb12aa 0x3e444180430006 0x3e4441830300da 0x184078406f800e) (w 0x1494018800501c2 0x18619885e900aa 0x185c0d4835101e1 0x95c030827504de)))) (q (q (q (w 0xdc02a85e90a0a 0x1862cb85250662 0x1c2c3a2846f02b5 0x1af43d887bb034a) (w 0x1b644ca87b70cf2 0x1be436b8bbb00ba 0x11c2039c6a50b2e 0x1dec0e98559002a)) (q (w 0x1d6453c817f0f92 0x105c03385d70e16 0x234200ac3a50b2e 0x176a03ac59701de) (w 0x1d941f08075032a 0x8ac3a287410f76 0x542a1827100ef 0x5603983a50b2e))) (q (q (w 0x1ce31c87b70abd 0x1e619c80c306f1 0x165c03980610029 0x1e142898bd4802b) (w 0x175c253847112ae 0x178203dc597062a 0x17e253805f03e6 0x1cf41dd847101aa)) (q (w 0x1dbc3ba877d0e0a 0x9dc11f807b083a 0x1b6426a82af04e2 0x1cc37c8bbb19ba) (w 0x1f614882930b2e 0x165c2eb87c900f5 0x1fe3e485d680f7 0x1cf402f808188e2))))) (q (q (q (q (w 0x1dbc3ba80d30efa 0x8fc03d841d0f46 0x9dc4688c97115a 0xaac1ef82b104e2) (w 0xa4c2cb807300fa 0x5603080150522 0x2eec36c801b0349 0x11c202fc59700e2)) (q (w 0x1dfc0e985590f52 0x19c0168a7902fe 0xe943528597082e 0x1de2cb8076805b) (w 0x165c46881a50abd 0xc40a4800480f7 0x15640d280aa800b 0x1e4002817f06f2))) (q (q (w 0x150c03b826f00f6 0xe940308597005a 0x1a9400a861700be 0x1ec40718074800b) (w 0x9ba016c70b14f2 0x6200bc01d002e 0x8ec00b855f0026 0x17c1d28005005a)) (q (w 0x5430b80610b2e 0x1bd43128026800b 0x4e43788011032 0x191c00bc4a30f7d) (w 0x1c0411c80d50026 0xc5403382e306f2 0x11c43bd876d083a 0x1b6433c80d109aa)))) (q (q (q (w 0x1c36b80711776 0x185c30786a50b2e 0x8e400b40198006 0x19c00983790c8e) (w 0x1a942cb8007062a 0x202009c0030c1e 0x4c20e876f0efa 0x234445680ab01a2)) (q (w 0x165c00c83df0562 0xa4414980030c2e 0x1c400d8bba8027 0x234400d88ac802f) (w 0x1400980170562 0x19542b08061002a 0x1b40218003000e 0x2cf2002c06f0b2e))) (q (q (w 0x1e3c055811d00fe 0x195402f8543034a 0x185c59d8597000e 0x2640f3801b0002) (w 0x45c45440138006 0xa4c148841d0ee2 0x2640f3801b0026 0x1bc00288831676)) (q (w 0x222402186a500da 0x1200ac5bb000b 0xe2002c0150de6 0x222422781e903be) (w 0x8c42e4015800e 0x5400bc3d1003e 0x4002844f0896 0x1ea00cc86d002b)))))))) (q (q (q (q (w 0x16c1a8855f094e 0xdc52e827104ea 0x762cb80550052 0x8e2cb85d710c2) (w 0x195418a801d00b1 0x7600187c1000e 0x264452e85310349 0x168c01480370abe)) (q (w 0x74403882f080e 0x1bd42e686550046 0x175c02a87c1000e 0x165c00185db0396) (w 0x1bd42ed81cb00ae 0x2bba00ec597000e 0x165c00e806900d6 0x5401d80191112))) (q (q (w 0x3b43cd8362802b 0x22245bc889517a6 0x660018005000e 0x2ac11d80791851) (w 0x2b94463873111a2 0x14c09e850d0982 0x28c0d380ff02ea 0x1cc2eb80f3011e)) (q (w 0x45bc859703ca 0xf141e883bf0396 0x26c0a280210896 0x7626586a5089e) (w 0x44c62f850514fd 0x163403980a30232 0x205441580f30016 0x842648145003a)))) (q (q (q (w 0x17342e485c30136 0x641e883d7078a 0x1954227844b077e 0x1a940018005000e) (w 0x2fe41b9400b802a 0xcc44c886f06c6 0x132400380030f36 0x222418185c30b92)) (q (w 0x1542824019800e 0x862cb82d3006e 0x312011c5251112 0x229427985ed094a) (w 0x43cb824102ce 0x42440040278d4a 0xa6437882f007a 0x3cc0538c5d10cd))) (q (q (w 0x203c3ee87b91322 0x74c0ee870d0e4e 0x3c08481130232 0x165c2ed81cb152e) (w 0x1bd402b400f81fe 0x72c0138029001e 0x1cc2ed85d70146 0x1400386550b2e)) (w 0x132c2e686a50006 0x22242e185c90992 0x5400580190046 0x5c0050006))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(1,40),(2,516144),(3,240),(4,8892235963820800188561),(5,8265109723402348134444),(6,2398324456701556940804),(7,35726896918877843838912904104132141060),(8,436896446344929305),(9,37782510923155817544212524),(11,67707778561356620534038561),(12,67707778854123032107532343),(14,167636340996499689967649794761591189759932494413922345),(15,100609676443681),(16,309514328560114715741768720388),(17,67704457863691078195314729),(18,37480279364668818528313388),(20,69519064258370819819208727),(21,58034047588597055239913513),(23,68725986787387),(25,132506654851196),(26,12751700073),(27,68725986779189),(29,123159731732534),(30,12953264180),(31,123153624514614),(32,9297978751851189157919),(34,8486470616552601034777),(35,8486470631397551554657),(36,1139545961829949492),(37,4612122903328927907871),(38,2535578528344108191798342057312297),(39,72846303995917993834258456),(42,6174449683),(44,72846266958270125366804504),(45,4612190474915994312745),(46,13429792697193136095276),(47,4612190474916799676460),(49,1085495069048758336),(50,819690320177823768),(51,436899745617928215),(52,869295339906760756),(53,532371645481268115871661195295),(57,468424942002970629),(58,13429792697193135964180),(76,6510272532),(81,35665599322618872151064580),(84,563003283762225177),(85,68726725247027),(87,9335151512112833814711),(88,1671327),(124,1015895),(126,117652106747957),(136,68725651234869),(144,1139543211305787549),(204,1153058959735447742),(210,4132561604457372418052),(221,7083837984370923388952),(223,869295340913229876),(226,968374536742576180),(242,711654509541597217),(243,6510272580),(245,12952436760),(264,53332152852505),(276,1753212),(295,14026547232),(299,30240126844950),(320,29140413980717),(385,132505580568628),(392,6509813789),(396,8892127868083760144436),(422,1139544862318452929),(435,68725651152941),(453,35666484797865655720460309),(473,12953575478),(474,68725986967572),(509,35665710034617308832768041),(609,77380144857950869467300013),(642,17531453724441157293981700),(658,30240126869509),(669,225),(679,4132561606655657492524),(692,15053106175678301700140),(703,1139543211641413805),(727,4353900032386247565359),(735,37781182613461273590161429),(756,562979093835259945),(759,563000534983155748),(823,554003234286264358),(867,218256615055366),(901,213858904293420),(933,468430989786751023),(938,217707194990636),(940,222105241501740),(941,224854020571180),(942,33852284393686771224117264),(944,222657145061452),(979,342312608973602825),(980,68725986926624),(991,13422633001),(992,8389042205),(1111,12953575596),(1149,30240126828564),(1164,9445872508949925167261),(1194,32989040255012),(1196,531458844581601318),(1202,9445602264932790042685),(1203,9445602264932789231649),(1216,68727664689229),(1235,8892199942722308931744),(1301,1108018015457779889),(1326,31131979875570177766735876),(1327,106115690315806),(1349,1761310),(1351,6510305312),(1363,15435898921),(1370,2361467000100271521822),(1371,2361467001749538963486),(1383,68725651284027),(1396,141295566585920),(1397,1085494518957662409),(1398,1135012121739755550),(1399,118209714241566),(1402,1085494517548261569),(1437,5838921759),(1467,436884902143926289),(1468,436884901674221599),(1471,67624126308374),(1513,139104396042430),(1532,1139543210634780829),(1632,53330676457501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2074029 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x79200acaed10c9 0x542e68aef0242 0x1c227888903be 0x21ca00ac00b000a) (w 0x2032013c865085a 0x10b452f8bf90622 0x17242e184c910da 0x544448007004e)) (q (w 0x5c22540158016 0xecc4364017889e 0xb6216886c804f 0x1400a8017004d) (w 0x246426440158016 0x17242e685c303ca 0x132200bc0070dda 0x17342e485c3003a))) (q (q (w 0x1c32a8017112a 0xc22583bf089e 0x764448015000a 0x19a426f857f1129) (w 0x21b44578a2b0c6a 0x1c32a8ae90d5e 0x17242e186e90992 0x28ac28584c2804f)) (q (w 0x3c2eb84c9115e 0x1b9c2e485c30dd2 0x165c01180730146 0x1abc0028007004e) (w 0x5435280030016 0x44418889003a 0x225400b88828017 0x112c1df83d51112)))) (q (q (q (w 0x2c0008005089e 0x56000803e801f 0x542cb83db0bdd 0xaa00bc003044a) (w 0x1ac57781c500d2 0x5400b85970006 0x3c00088831112 0x21b200bc00b0542)) (q (w 0xa8400b801d915e 0x6200bc00f0016 0x660008883004e 0x1b4a011c3310bd1) (w 0x21b2013c6d70562 0x173401481990dea 0x90400e80071106 0x19e435c8b7f06ea))) (q (q (w 0x642cb8023004e 0x3c00582a1000a 0x5c35280030002 0x113a005c5bb1112) (w 0x2c441400f803e 0xc553800b8002 0x760258a8a802f 0x22545758687015d)) (q (w 0xc30280070f7e 0x74008804e803f 0x217c00b8889003e 0xc00580070ac2) (w 0x1407e844a803b 0x8c007885e8047 0x162007c005003a 0x6fc01a87c1008a))))) (q (q (q (q (w 0x217c031886f085a 0x181400386551112 0x7600186170c1e 0x6fc3e0821100b1) (w 0x183c445886110de 0x220c07c80030c2e 0x760038655003a 0x74011c06310bd)) (q (w 0x2c3028007001e 0x15841c588fa801f 0x112c4ac80fd04ce 0x2c4448b79000a) (w 0x7600786a50006 0x9e05589810a9d 0x20b43f283190011 0xc00387bf102e))) (q (q (w 0x2de45bb81e9003a 0x2c4448005089e 0x2252004c00f0006 0x21b434385bf069a) (w 0x99c2fe895511f6 0x181400289590472 0x3c35280030016 0x5c32386ad0012)) (q (w 0x440f54005800e 0xc2b0801d90da 0x20b457a80b08053 0x220c59d87bf10da) (w 0x2400b80050052 0x2c003800f1112 0x176a002c53b0006 0x1c2c3d8805d088e)))) (q (q (q (w 0x2592004c597159e 0x1bd4020805b041e 0x1954406885715de 0x1b3400282ed000e) (w 0x144139400b8006 0xd44363805914ba 0x1d402e80e101ce 0x1d54385875d0f62)) (q (w 0x1543e080070caa 0xc088800506ce 0x19bc02c400f8b2e 0x5e2cb80a90dae) (w 0x15641a887a704e5 0x16bc33d83b51302 0x15435085f50cde 0xae16582c50b2e))) (q (q (w 0x20644378213134d 0x5c1df802b0fce 0x3c16282cb05e2 0x1417680070016) (w 0x1d82005c0030f82 0x1ea42f08a8f0a26 0xac3ac875d03ba 0x19544308aef00b6)) (q (w 0x4440028367000e 0x16a00bc5970006 0x10b4007886f0056 0x1954001800b002e) (w 0x205a005c005000e 0x330442f88950242 0x1c4448303000e 0xbec1778008801f)))))) (q (q (q (q (w 0xc00788890013 0x3e00280070caa 0x165c03580690375 0x44032802d00ca) (w 0x4001800b0023 0x220c007803b1112 0x2e0018aa70002 0xc292800d1515)) (q (w 0x2c44180070606 0xa04012400d8002 0xc0c0058331000a 0x34441800b0032) (w 0x364448001000e 0x95c02680671569 0x1540108505058e 0x165c1b38525006e))) (q (q (w 0x19540048004801f 0x15a200bc003000e 0x1d743ad851b0a26 0x165c1b384150bae) (w 0x19fc19b80268043 0x2adc01740258cf2 0x941ba8021156a 0x165c1b382410e96)) (q (w 0xf402340218d4a 0x5c441802110de 0x140038655001e 0x3444480010006) (w 0x2ac1ba400b8016 0x79c009801b034a 0x2a006c8830132 0x19a2005c003154e)))) (q (q (q (w 0xfec3188447049e 0x1242e184090992 0xbb437685c917a6 0x4e44a86470d5a) (w 0x1a940058005000e 0x6e1148003002a 0x6c00c84090065 0x222400a80070016)) (q (w 0x176c4b3805a802b 0x217c43686f5085a 0x2417685970caa 0x19540018005002a) (w 0x244418011000e 0x1400386550006 0x72008c0150002 0xc008800f0012))) (q (q (w 0x400280070caa 0x217a000c889002a 0xa2007c883003e 0xd4009840912b2) (w 0x3e400786a51106 0x4135800b000e 0x5c007c003000a 0x181400580070046)) (q (w 0x19c55b400b8002 0x1a944ac8257058e 0x44014800c8023 0x1a941b3800900be) (w 0x195400785970016 0x41358617000e 0x14ec4448003000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h50 h63 h64 h106 h111 h114 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u60 := (R (R (R Z4145 u50 50) u114 114) u124 124)
  have u127 := (R (R (R Z4147 u50 50) u63 63) u114 114)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2074029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3933,(R u1 Z3 1),(R u1 Z3 1)⟩,Z806,Z1544,Z2645⟩,⟨⟨Z185,Z4124,Z185,Z185⟩,Z1032,Z1774,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z513,Z1196,(R u101 Z1988 101),Z3317⟩,⟨Z645,Z1389,(R u37 Z2296 37),Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,Z827,(R Z1579 u63 63),(R (R Z2694 u114 114) u124 124)⟩,⟨Z334,Z1076,Z1821,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z534,Z1222,Z2030,Z3385⟩,⟨Z709,(R Z1444 u124 124),(R u42 Z2348 42),Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,Z945,Z1608,Z2813⟩,⟨Z406,(R u85 Z1111 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3129 u53 53) u63 63)⟩,⟨Z558,(R u121 Z1271 121),Z2056,Z3491⟩,⟨(R u111 Z759 111),Z1501,(R u127 (R u111 Z2418 111) 127),Z3825⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,Z989,Z1654,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u42 Z475 42),(R u85 Z1166 85),(R u101 Z1934 101),Z3208⟩,⟨Z602,Z1336,Z2170,Z3560⟩,⟨Z789,Z1521,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1553,Z2653⟩,⟨⟨Z284,(R (R Z4133 u50 50) u114 114),Z284,Z284⟩,Z1038,(R Z1787 u33 33),(R u121 Z2933 121)⟩,⟨Z518,Z1201,(R u101 Z2000 101),Z3322⟩,⟨(R Z666 u69 69),Z1393,(R u111 (R u101 Z2313 101) 111),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z906 u17 17) u50 50),Z1584,Z2767⟩,⟨Z359,(R u21 Z1080 21),(R (R Z1839 u44 44) u164 164),(R u57 Z3014 57)⟩,⟨Z542,Z1226,Z2034,Z3420⟩,⟨Z719,(R u21 Z1455 21),Z2365,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4035,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z959 u17 17),(R (R Z1627 u28 28) u160 160),Z2839⟩,⟨(R u65 Z434 65),(R u21 Z1132 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z567,Z1288,(R u57 (R u42 Z2067 42) 57),Z3500⟩,⟨Z771,Z1507,(R u127 (R u111 Z2425 111) 127),Z3868⟩⟩,⟨⟨⟨Z165,Z4069,Z165,Z165⟩,Z995,Z1658,Z2909⟩,⟨Z480,(R u85 Z1171 85),(R u101 Z1939 101),(R u127 (R u111 Z3257 111) 127)⟩,⟨Z612,Z1340,(R (R Z2194 u44 44) u171 171),Z3603⟩,⟨Z793,Z1529,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3949,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,Z1559,(R u60 Z2664 60)⟩,⟨⟨Z291,(R (R Z4141 u50 50) u114 114),Z291,Z291⟩,(R u21 Z1044 21),Z1800,(R u121 Z2938 121)⟩,⟨Z522,Z1214,Z2019,Z3327⟩,⟨Z677,Z1425,(R u42 Z2335 42),Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3977,(R u1 Z90 1),(R u1 Z90 1)⟩,Z923,(R u127 Z1588 127),Z2793⟩,⟨(R Z377 u136 136),(R u21 Z1085 21),Z1866,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z546,(R u57 Z1239 57),Z2045,Z3430⟩,⟨Z724,(R u21 Z1462 21),Z2375,Z3810⟩⟩,⟨⟨⟨Z147,Z4043,Z147,Z147⟩,Z969,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u127 Z2850 127)⟩,⟨Z459,(R u21 Z1142 21),(R u37 Z1908 37),Z3178⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1305,(R u121 Z2106 121),Z3517⟩,⟨Z780,Z1513,(R u111 Z2430 111),Z3895⟩⟩,⟨⟨⟨Z176,Z4075,Z176,Z176⟩,(R (R Z1011 u28 28) u148 148),(R (R Z1735 u33 33) u50 50),(R u57 Z2921 57)⟩,⟨Z496,Z1188,(R u37 Z1959 37),(R u127 Z3294 127)⟩,⟨Z616,Z1358,Z2220,Z3609⟩,⟨Z797,Z1536,Z2613,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,(R Z1575 u63 63),Z2679⟩,⟨⟨Z308,Z4152,Z308,Z308⟩,(R u85 Z1060 85),(R Z1814 u97 97),(R u121 Z2943 121)⟩,⟨Z529,Z1218,Z2025,Z3359⟩,⟨Z689,Z1432,(R u42 Z2342 42),Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,(R u127 Z1597 127),(R (R Z2802 u114 114) u117 117)⟩,⟨Z402,(R u85 Z1106 85),Z1870,Z3105⟩,⟨Z551,(R u57 Z1251 57),Z2051,Z3471⟩,⟨Z735,(R u85 Z1481 85),(R u111 Z2412 111),Z3816⟩⟩,⟨⟨⟨Z155,Z4053,Z155,Z155⟩,Z980,Z1646,(R (R Z2880 u64 64) u184 184)⟩,⟨Z471,(R u85 Z1156 85),(R u37 Z1913 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z598,(R (R Z1313 u58 58) u154 154),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3524⟩,⟨Z784,Z1517,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3901⟩⟩,⟨⟨⟨Z181,(R (R Z4106 u50 50) u114 114),Z181,Z181⟩,Z1018,Z1770,(R u57 Z2925 57)⟩,⟨(R Z508 u106 106),Z1192,(R u37 Z1971 37),Z3304⟩,⟨Z622,(R (R Z1365 u28 28) u155 155),(R (R Z2270 u106 106) u124 124),Z3613⟩,⟨Z801,Z1540,(R Z2619 u179 179),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,Z1545,Z2646⟩,⟨⟨Z186,(R (R Z4125 u50 50) u114 114),Z186,Z186⟩,Z1033,Z1775,(R u121 Z2930 121)⟩,⟨Z515,Z1197,(R u111 (R u101 Z1995 101) 111),Z3318⟩,⟨Z647,Z1390,(R (R Z2299 u47 47) u173 173),Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1580,(R (R Z2695 u114 114) u124 124)⟩,⟨Z335,(R u21 Z1077 21),Z1822,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z538,Z1223,Z2031,Z3388⟩,⟨Z710,(R Z1446 u124 124),Z2353,Z3743⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,Z946,Z1609,(R (R Z2827 u53 53) u63 63)⟩,⟨(R u1 Z408 1),(R u85 Z1112 85),(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z560,(R u121 Z1274 121),Z2057,Z3495⟩,⟨(R u111 Z765 111),Z1503,(R u127 (R u111 Z2420 111) 127),Z3854⟩⟩,⟨⟨⟨Z162,Z4061,Z162,Z162⟩,Z990,Z1655,Z2889⟩,⟨(R u42 Z477 42),(R u85 Z1167 85),(R u101 Z1936 101),Z3209⟩,⟨Z603,Z1337,(R (R (R Z2191 u44 44) u47 47) u171 171),Z3598⟩,⟨Z790,Z1524,(R u111 Z2462 111),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,Z1554,Z2654⟩,⟨⟨Z285,Z4134,Z285,Z285⟩,Z1039,(R Z1788 u33 33),(R u121 Z2934 121)⟩,⟨Z519,Z1202,Z2011,Z3323⟩,⟨(R Z668 u69 69),Z1421,(R u111 (R u101 Z2317 101) 111),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3972,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z908 u17 17) u50 50),Z1585,Z2768⟩,⟨Z370,(R u21 Z1081 21),(R (R Z1843 u44 44) u164 164),(R u57 Z3015 57)⟩,⟨Z543,Z1227,Z2035,Z3425⟩,⟨Z720,(R u21 Z1456 21),Z2369,Z3765⟩⟩,⟨⟨⟨Z139,Z4038,Z139,Z139⟩,(R Z962 u17 17),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u127 Z2840 127)⟩,⟨(R u65 Z443 65),(R u21 Z1133 21),Z1905,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z576,Z1293,(R u57 (R u42 Z2070 42) 57),Z3501⟩,⟨Z777,Z1510,(R u111 Z2426 111),Z3870⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,Z996,Z1712,Z2910⟩,⟨Z486,Z1180,(R u101 Z1940 101),(R u127 Z3259 127)⟩,⟨Z613,Z1341,(R (R (R Z2195 u44 44) u47 47) u171 171),Z3604⟩,⟨Z794,Z1530,Z2594,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,Z1561,(R u60 Z2665 60)⟩,⟨⟨Z293,(R (R Z4144 u50 50) u114 114),Z293,Z293⟩,(R u21 Z1046 21),Z1801,(R u121 Z2939 121)⟩,⟨Z524,Z1215,Z2020,Z3328⟩,⟨Z678,Z1426,(R u42 Z2336 42),Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3979,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,(R u127 Z1589 127),Z2794⟩,⟨(R Z379 u136 136),(R Z1102 u150 150),Z1867,(R u121 Z3039 121)⟩,⟨Z547,(R u57 Z1242 57),Z2048,Z3441⟩,⟨Z725,(R u21 Z1467 21),(R Z2376 u106 106),Z3811⟩⟩,⟨⟨⟨Z149,Z4046,Z149,Z149⟩,Z970,Z1634,(R Z2855 u117 117)⟩,⟨(R u42 Z463 42),(R u21 Z1143 21),(R u37 Z1910 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u42 Z2122 42),Z3519⟩,⟨Z781,Z1514,Z2435,Z3896⟩⟩,⟨⟨⟨Z177,Z4077,Z177,Z177⟩,(R (R Z1013 u28 28) u148 148),Z1751,(R u57 Z2922 57)⟩,⟨Z497,Z1189,(R u37 Z1961 37),(R u127 Z3298 127)⟩,⟨Z617,(R (R Z1362 u28 28) u155 155),Z2256,Z3610⟩,⟨Z798,Z1537,(R Z2615 u179 179),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3957,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,(R Z1576 u63 63),Z2680⟩,⟨⟨(R Z323 u5 5),Z4163,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1062 85),(R Z1817 u97 97),(R u121 Z2944 121)⟩,⟨Z531,Z1219,Z2026,Z3372⟩,⟨Z690,Z1434,Z2345,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,Z941,(R u127 Z1598 127),(R (R Z2804 u114 114) u117 117)⟩,⟨Z403,(R u85 Z1107 85),(R u37 Z1873 37),(R u57 Z3111 57)⟩,⟨Z554,(R Z1256 u17 17),Z2052,Z3472⟩,⟨(R (R Z748 u47 47) u143 143),(R u85 Z1487 85),(R u127 (R u111 Z2414 111) 127),Z3817⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,Z982,Z1647,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u42 Z472 42),(R u85 Z1157 85),(R u37 Z1914 37),Z3205⟩,⟨Z599,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3525⟩,⟨Z785,Z1518,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,Z1019,Z1771,(R u57 Z2926 57)⟩,⟨(R Z510 u106 106),Z1193,(R (R Z1983 u47 47) u167 167),Z3305⟩,⟨(R Z642 u5 5),(R (R Z1366 u28 28) u155 155),(R (R Z2272 u106 106) u124 124),Z3632⟩,⟨Z802,Z1541,Z2641,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3938,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z809,Z1546,Z2647⟩,⟨⟨Z187,Z4126,Z187,Z187⟩,Z1036,Z1782,(R u121 Z2931 121)⟩,⟨Z516,Z1199,(R u101 Z1997 101),Z3319⟩,⟨Z648,Z1391,(R u111 (R u101 Z2304 101) 111),Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,(R u65 Z66 65),(R u65 Z66 65)⟩,Z894,Z1582,(R (R Z2699 u114 114) u124 124)⟩,⟨(R Z352 u69 69),(R u21 Z1078 21),Z1825,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z539,Z1224,Z2032,Z3390⟩,⟨Z716,(R u21 Z1449 21),Z2358,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,Z954,Z1614,(R (R Z2830 u53 53) u63 63)⟩,⟨(R u1 Z420 1),(R u21 Z1130 21),(R u101 Z1891 101),(R u121 Z3137 121)⟩,⟨Z565,(R u121 Z1277 121),Z2059,Z3496⟩,⟨Z767,Z1504,(R u111 Z2421 111),Z3865⟩⟩,⟨⟨⟨Z163,Z4063,Z163,Z163⟩,Z992,Z1656,Z2906⟩,⟨(R u42 Z478 42),(R u85 Z1168 85),(R u101 Z1937 101),Z3210⟩,⟨Z605,Z1338,(R (R (R Z2192 u44 44) u47 47) u171 171),Z3601⟩,⟨Z791,Z1525,Z2487,(R (R Z3910 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3945,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z814,Z1556,(R u60 Z2655 60)⟩,⟨⟨Z287,Z4137,Z287,Z287⟩,Z1040,Z1796,(R u121 Z2936 121)⟩,⟨Z520,Z1206,Z2016,Z3325⟩,⟨(R Z670 u69 69),Z1422,Z2329,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3973 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z920,(R u127 Z1586 127),(R (R Z2776 u50 50) u53 53)⟩,⟨(R Z375 u136 136),(R u21 Z1082 21),(R (R Z1844 u44 44) u164 164),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z544,Z1228,Z2043,Z3427⟩,⟨Z721,(R u21 Z1458 21),Z2370,Z3773⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,Z967,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u127 Z2841 127)⟩,⟨(R u65 Z446 65),(R u21 Z1140 21),(R u37 Z1906 37),Z3158⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1294,(R u57 (R u42 Z2074 42) 57),Z3505⟩,⟨Z778,Z1511,(R u127 (R u111 Z2427 111) 127),Z3871⟩⟩,⟨⟨⟨Z174,(R (R Z4071 u50 50) u114 114),Z174,Z174⟩,Z1001,(R u42 Z1723 42),Z2911⟩,⟨Z488,Z1182,(R u101 Z1941 101),(R u127 Z3292 127)⟩,⟨Z614,Z1353,(R u111 Z2203 111),Z3606⟩,⟨Z795,Z1532,Z2606,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,Z1565,Z2666⟩,⟨⟨(R Z296 u69 69),(R (R Z4146 u50 50) u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1050 21),Z1811,(R u121 Z2941 121)⟩,⟨Z525,Z1216,Z2022,Z3351⟩,⟨Z683,Z1428,(R u42 Z2340 42),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4017,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z932 u81 81) u114 114),(R u127 Z1592 127),Z2795⟩,⟨Z400,(R u85 Z1103 85),Z1868,(R u121 Z3040 121)⟩,⟨Z548,(R u57 Z1245 57),Z2049,Z3445⟩,⟨Z729,(R Z1470 u157 157),(R Z2377 u106 106),Z3813⟩⟩,⟨⟨⟨Z150,Z4048,Z150,Z150⟩,Z971,Z1636,Z2859⟩,⟨(R u42 Z466 42),(R u21 Z1144 21),(R u37 Z1911 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z592,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u42 Z2124 42),Z3521⟩,⟨Z782,Z1515,Z2450,Z3897⟩⟩,⟨⟨⟨Z178,Z4104,Z178,Z178⟩,(R (R Z1014 u28 28) u148 148),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z2923 57)⟩,⟨Z499,Z1190,(R u37 Z1962 37),(R u127 Z3299 127)⟩,⟨Z618,(R (R Z1363 u28 28) u155 155),Z2258,Z3611⟩,⟨Z799,Z1538,(R Z2616 u179 179),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,Z822,(R Z1577 u63 63),Z2683⟩,⟨(R Z326 u5 5),(R u85 Z1066 85),Z1818,(R u121 Z2945 121)⟩,⟨Z532,Z1220,Z2028,Z3375⟩,⟨(R Z695 u142 142),Z1437,(R u42 Z2346 42),Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,Z943,(R u127 Z1599 127),Z2806⟩,⟨Z404,(R u85 Z1108 85),(R u37 Z1875 37),(R u57 Z3112 57)⟩,⟨Z555,(R u121 Z1265 121),Z2053,Z3473⟩,⟨Z751,Z1496,(R u127 (R u111 Z2416 111) 127),Z3820⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,(R Z985 u81 81),Z1648,(R Z2882 u184 184)⟩,⟨Z473,(R u85 Z1158 85),(R u101 Z1932 101),Z3206⟩,⟨Z600,Z1331,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3545⟩,⟨Z786,Z1519,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨Z183,Z4110,Z183,Z183⟩,Z1021,Z1772,(R u57 Z2927 57)⟩,⟨(R Z511 u106 106),Z1194,(R u101 Z1985 101),Z3306⟩,⟨(R Z643 u5 5),Z1384,(R u37 Z2284 37),Z3633⟩,⟨Z804,Z1542,Z2642,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z810,Z1551,(R u60 Z2652 60)⟩,⟨⟨(R Z272 u5 5),Z4129,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1037,Z1784,(R u121 Z2932 121)⟩,⟨Z517,Z1200,(R u111 (R u101 Z1998 101) 111),Z3321⟩,⟨Z650,Z1392,(R u101 Z2311 101),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3969,(R u65 Z67 65),(R u65 Z67 65)⟩,Z897,(R u127 Z1583 127),Z2753⟩,⟨Z353,(R u21 Z1079 21),Z1831,(R u57 Z3013 57)⟩,⟨Z541,Z1225,Z2033,Z3412⟩,⟨Z718,(R u21 Z1452 21),Z2359,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,Z956,Z1620,(R u127 Z2837 127)⟩,⟨(R Z429 u137 137),(R u21 Z1131 21),(R u101 Z1895 101),(R u121 Z3138 121)⟩,⟨Z566,(R u121 Z1280 121),Z2064,Z3498⟩,⟨(R u111 Z770 111),Z1506,(R u127 (R u111 Z2424 111) 127),Z3866⟩⟩,⟨⟨⟨Z164,Z4067,Z164,Z164⟩,Z993,Z1657,Z2907⟩,⟨(R u42 Z479 42),(R u85 Z1169 85),(R u101 Z1938 101),(R u127 (R u111 Z3247 111) 127)⟩,⟨Z609,Z1339,(R (R (R Z2193 u44 44) u47 47) u171 171),Z3602⟩,⟨Z792,Z1527,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3911⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,Z815,Z1558,(R u60 Z2656 60)⟩,⟨⟨Z288,Z4139,Z288,Z288⟩,Z1041,Z1799,(R u121 Z2937 121)⟩,⟨Z521,Z1213,Z2017,Z3326⟩,⟨Z671,Z1423,(R u42 Z2330 42),Z3651⟩⟩,⟨⟨⟨Z88,Z3974,Z88,Z88⟩,Z921,Z1587,(R (R Z2778 u50 50) u53 53)⟩,⟨(R Z376 u136 136),(R u21 Z1083 21),Z1865,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z545,Z1235,Z2044,Z3428⟩,⟨Z723,(R u21 Z1461 21),Z2371,Z3774⟩⟩,⟨⟨⟨Z146,(R (R Z4042 u50 50) u114 114),Z146,Z146⟩,Z968,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u127 Z2849 127)⟩,⟨Z455,(R u21 Z1141 21),(R u37 Z1907 37),Z3168⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1296,(R u57 Z2080 57),Z3506⟩,⟨Z779,Z1512,(R u127 (R u111 Z2428 111) 127),Z3872⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,(R (R Z1010 u28 28) u148 148),(R u42 Z1727 42),(R u57 Z2919 57)⟩,⟨Z491,Z1187,Z1958,(R u127 Z3293 127)⟩,⟨Z615,Z1355,(R u111 Z2214 111),Z3608⟩,⟨Z796,Z1533,Z2610,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3953 u50 50) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,Z1570,(R u60 Z2667 60)⟩,⟨⟨Z300,Z4150,Z300,Z300⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1813 u97 97),(R u121 Z2942 121)⟩,⟨Z528,Z1217,Z2023,Z3352⟩,⟨Z684,Z1431,(R u42 Z2341 42),Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z934 u81 81) u114 114),(R u127 Z1595 127),Z2799⟩,⟨Z401,(R u85 Z1104 85),Z1869,(R u121 Z3041 121)⟩,⟨Z550,(R u57 Z1248 57),Z2050,Z3470⟩,⟨Z730,(R u85 Z1475 85),(R u127 (R u111 Z2411 111) 127),Z3814⟩⟩,⟨⟨⟨Z151,Z4050,Z151,Z151⟩,Z972,Z1641,Z2875⟩,⟨(R u42 Z469 42),(R Z1154 u151 151),(R u37 Z1912 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z594,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u42 Z2135 42),Z3522⟩,⟨Z783,Z1516,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨Z180,Z4105,Z180,Z180⟩,(R (R Z1015 u28 28) u148 148),Z1765,(R u57 Z2924 57)⟩,⟨Z502,Z1191,(R u37 Z1970 37),(R u127 Z3300 127)⟩,⟨Z621,(R (R Z1364 u28 28) u155 155),Z2267,Z3612⟩,⟨Z800,Z1539,(R Z2618 u179 179),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,(R Z1578 u63 63),Z2692⟩,⟨Z331,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1819,(R u121 Z2979 121)⟩,⟨Z533,Z1221,Z2029,Z3384⟩,⟨(R Z697 u142 142),(R Z1442 u124 124),(R u42 Z2347 42),Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4026 u50 50) u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,Z944,Z1606,Z2812⟩,⟨Z405,(R u85 Z1109 85),(R u37 Z1879 37),(R u57 Z3124 57)⟩,⟨Z557,(R u121 Z1268 121),Z2054,Z3488⟩,⟨(R u111 Z757 111),Z1500,(R u111 Z2417 111),Z3823⟩⟩,⟨⟨⟨Z160,(R (R Z4057 u50 50) u114 114),Z160,Z160⟩,(R Z988 u81 81),Z1653,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u42 Z474 42),(R u85 Z1159 85),(R u101 Z1933 101),Z3207⟩,⟨Z601,Z1335,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3547⟩,⟨Z787,Z1520,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,Z1027,Z1773,(R u57 Z2928 57)⟩,⟨Z512,Z1195,(R u111 (R u101 Z1986 101) 111),(R Z3316 u124 124)⟩,⟨(R Z644 u5 5),Z1388,(R u37 Z2285 37),Z3635⟩,⟨Z805,Z1543,Z2644,(R (R Z3932 u50 50) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
