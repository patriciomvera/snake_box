import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2733713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135043461647171776) (lf 57349) (lf 57349)) (node (lf 8117288054694580748428) (lf 16643981379) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228358203) (lf 6376087579)) (node (node (lf 1140924421) (lf 3162439) (lf 1140924421) (lf 1140924421)) (lf 123705863938201) (lf 12953575599) (lf 53332488618016)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (lf 1417379) (lf 57179302821896) (lf 1135039063399415980)) (node (node (lf 118208171532423) (lf 1925155) (lf 118208171532423) (lf 118208171532423)) (lf 3691421747) (lf 132505178595473) (lf 8121147447))) (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 87421577519247) (lf 14362173526) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311931) (lf 68725987057693)) (node (node (lf 9887797121271134789636) (lf 3293533) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1351717) (lf 35738289143840) (lf 1892455)) (node (node (lf 117108257235091) (lf 14228357148) (lf 117108257235091) (lf 117108257235091)) (lf 11879686309) (lf 1925327) (lf 16175194289)) (node (node (lf 84122774184073) (lf 12080414772) (lf 84122774184073) (lf 84122774184073)) (lf 522450545680990244) (lf 121510599237843) (lf 16712016057))) (node (node (node (lf 13221568645) (lf 3178785) (lf 13221568645) (lf 13221568645)) (node (lf 35736342749213) (lf 16643981412) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187765) (lf 53332690034775)) (node (node (lf 9961593105863934074886) (lf 3219847) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 6912598055) (lf 1614019) (lf 1908841)) (node (node (lf 17044108140563) (lf 13087522846) (lf 17044108140563) (lf 17044108140563)) (lf 7449600047) (lf 13758931085) (lf 679987)) (node (node (lf 1269787) (lf 15772074038) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 52232641372183) (lf 563017031416119388))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (lf 53330676293657) (lf 9298023808193998979228) (lf 14967070935)) (node (node (lf 114910844559501) (lf 9664552976) (lf 114910844559501) (lf 114910844559501)) (lf 2617548809) (lf 6912794631) (lf 893035)) (node (node (lf 84022336846697872777953286) (lf 12886237248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416622097) (lf 14966972615) (lf 1728691)) (node (node (lf 33537319477275) (lf 1736771) (lf 33537319477275) (lf 33537319477275)) (lf 9076653869361651826838) (lf 119311441764505) (lf 2072817)))) (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 8117414157133615890572) (lf 14363033686) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4501284810151336230938) (lf 16846135515)) (node (node (lf 1677860873) (lf 3342663) (lf 1677860873) (lf 1677860873)) (lf 123705863905425) (lf 12819325087) (lf 15101272273)) (node (node (lf 29138736029715) (lf 15771828248) (lf 29138736029715) (lf 29138736029715)) (lf 1532079) (lf 630851) (lf 1648378493627318318)) (node (node (lf 7895918115861830975622) (lf 1966243) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 1080987069898670284) (lf 2040055))) (node (node (node (lf 1409359877) (lf 3227925) (lf 1409359877) (lf 1409359877)) (node (lf 122606218076303) (lf 138552827412566) (lf 122606218076303) (lf 122606218076303)) (lf 35738221977645) (lf 139103053766869)) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 6778429477) (lf 12953575609) (lf 4353927054535982366758)) (node (node (lf 86321931657349) (lf 126454307012636) (lf 86321931657349) (lf 86321931657349)) (lf 11611185293) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 101715094462601) (lf 16107601972) (lf 101715094462601) (lf 101715094462601)) (lf 101716973740197) (lf 134704738771141) (lf 8389615707))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 53328528793625) (lf 16108011622) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 53332689936415)) (node (node (lf 113811198713999) (lf 9663963152) (lf 113811198713999) (lf 113811198713999)) (lf 56628540203047) (lf 1613893) (lf 8121032807)) (node (node (lf 30238650343447) (lf 10604019742) (lf 30238650343447) (lf 30238650343447)) (lf 11879702671) (lf 1695823) (lf 2007267)) (node (node (lf 87421711769747) (lf 12885450816) (lf 87421711769747) (lf 87421711769747)) (lf 531458844581576726) (lf 531472590289027094) (lf 563013732344234044))) (node (node (node (lf 11208351879) (lf 3309875) (lf 11208351879) (lf 11208351879)) (lf 87046201075363972919820304) (lf 35738356211759) (lf 122609976598687)) (node (node (lf 7674638256168252850316) (lf 138548129792016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 57177155076104) (lf 98531217821735768159698950) (lf 1941739)) (node (node (lf 100615582834835) (lf 1597603) (lf 100615582834835) (lf 100615582834835)) (lf 11215908654132681342992) (lf 14966972559) (lf 8121131109)) (node (node (lf 3394471143134332141580) (lf 15033172035) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 136901614297269) (lf 123709622493337) (lf 2040033)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 52231030448159) (lf 1736811) (lf 52231030448159) (lf 52231030448159)) (lf 16845873339) (lf 16846119067)) (node (node (lf 84122371432583) (lf 3260747) (lf 84122371432583) (lf 84122371432583)) (lf 303139) (lf 12819226783) (lf 59930162520133)) (node (node (lf 29138736029701) (lf 86871887822876) (lf 29138736029701) (lf 29138736029701)) (lf 1053944579064430754) (lf 876635) (lf 132507192058031)) (node (node (lf 18143619768341) (lf 16912769148) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 6107586579) (lf 2023655))) (node (node (node (lf 2483134469) (lf 3211543) (lf 2483134469) (lf 2483134469)) (node (lf 7010483411371519295630) (lf 15772418144) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311917) (lf 123709890928797)) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (lf 88255274414894044026257412) (lf 12953559201) (lf 127008828350631)) (node (node (lf 117108257235077) (lf 136349911810076) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488437388) (lf 6241755205) (lf 958515)) (node (node (lf 119309428072601) (lf 12214362166) (lf 119309428072601) (lf 119309428072601)) (lf 9002857885867424759972) (lf 9003002018649834406036) (lf 2056411))) (node (node (node (lf 1543577607) (lf 3326247) (lf 1543577607) (lf 1543577607)) (node (lf 18143888220177) (lf 1966315) (lf 18143888220177) (lf 18143888220177)) (lf 106115557073053) (lf 12913148743045081579550)) (node (node (lf 927837190414786694) (lf 105562780467216) (lf 927837190414786694) (lf 927837190414786694)) (lf 127005875364007) (lf 117111747289221) (lf 8121032805)) (node (node (lf 47832447000599) (lf 16107421726) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 5436465167) (lf 2023651)) (node (node (lf 102815008776339) (lf 123158187999296) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091751) (lf 9076798002144061571270) (lf 2056431))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (lf 123705863954589) (lf 34638307647519) (lf 1843297)) (node (node (lf 1543675923) (lf 10939990040) (lf 1543675923) (lf 1543675923)) (lf 483373) (lf 127008023044231) (lf 1941613)) (node (node (lf 118208171548823) (lf 14362632278) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833297) (lf 6510223439) (lf 7852564533)) (node (node (lf 121506572230805) (lf 15435874371) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703129) (lf 1117015867454570648) (lf 1843393)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 3468267126628559273998) (lf 16913170556) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 9224227824150620029082) (lf 53332555816989)) (node (node (lf 83572548509830) (lf 3162451) (lf 83572548509830) (lf 83572548509830)) (lf 1351843) (lf 35738356260897) (lf 4280131071041755430980)) (node (node (lf 10182836929063844724740) (lf 100066027552796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7315267629) (lf 1794253) (lf 16040911023)) (node (node (lf 17593863946260) (lf 13087703092) (lf 17593863946260) (lf 17593863946260)) (lf 33538661834773) (lf 14295916691) (lf 16577781943))) (node (node (node (lf 2508919334607006007301) (lf 3326231) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 8191210140627843072142) (lf 15435874404) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570810909) (lf 139103053717661)) (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (lf 94569074278532) (lf 565315) (lf 8781695141208057757862)) (node (node (lf 117110136348821) (lf 98966650126366) (lf 117110136348821) (lf 117110136348821)) (lf 3288719375) (lf 14027432133) (lf 1007699)) (node (node (lf 7969822190145161576596) (lf 123157516910646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9002857885867424645268) (lf 1761367) (lf 68727732019261))) (node (node (node (lf 2617434119) (lf 3260715) (lf 2617434119) (lf 2617434119)) (node (lf 53328528777233) (lf 16913358972) (lf 53328528777233) (lf 53328528777233)) (lf 139100905906333) (lf 123710025162911)) (node (node (lf 44533509398541) (lf 117657408552976) (lf 44533509398541) (lf 44533509398541)) (lf 1035927981531652258) (lf 5839118407) (lf 16108036326)) (node (node (lf 30238650327047) (lf 12080930868) (lf 30238650327047) (lf 30238650327047)) (lf 8781505959783715618958) (lf 4058707078566841466894) (lf 2056403)) (node (node (lf 981886983952629915) (lf 15772155968) (lf 981886983952629915) (lf 981886983952629915)) (lf 7010591510958326464662) (lf 9076798002144061472918) (lf 1958079))) (node (node (node (lf 1677795335) (lf 3178821) (lf 1677795335) (lf 1677795335)) (lf 106113677910161) (lf 12953575611) (lf 53332555735073)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 876591) (lf 4765294601) (lf 13429720636300764741676)) (node (node (lf 100615985488019) (lf 1335396) (lf 100615985488019) (lf 100615985488019)) (lf 1080961229026328720) (lf 6510223377) (lf 16980549813)) (node (node (lf 121508719763613) (lf 1597547) (lf 121508719763613) (lf 121508719763613)) (lf 1116998273120780468) (lf 6241869907) (lf 16980385985))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 8117414157133615939732) (lf 16644595832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124083) (lf 4501428942933745877018)) (node (node (lf 1677795333) (lf 3211591) (lf 1677795333) (lf 1677795333)) (lf 106113677893777) (lf 12953575583) (lf 123709890961617)) (node (node (lf 7748434236364146507923) (lf 10201366552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532077) (lf 57179973926920) (lf 1080994218401956012)) (node (node (lf 118209782210711) (lf 1335403) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 132506252353741) (lf 7986798679))) (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 105014032031895) (lf 15772336214) (lf 105014032031895) (lf 105014032031895)) (lf 33539064504349) (lf 12839492372788972978204)) (node (node (lf 86321394720901) (lf 3162463) (lf 86321394720901) (lf 86321394720901)) (lf 3557138469) (lf 35738289045536) (lf 4353927054535982596166)) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (lf 12685025453) (lf 1794243) (lf 16175177961)) (node (node (lf 101715094462613) (lf 126455917625396) (lf 101715094462613) (lf 101715094462613)) (lf 522450545680990228) (lf 121510330785989) (lf 16711884985))) (node (node (node (lf 11074117765) (lf 3326241) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 16912449636) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187741) (lf 53332690034719)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (lf 3691307015) (lf 1630403) (lf 66527500755045)) (node (node (lf 30238247673875) (lf 14228373534) (lf 30238247673875) (lf 30238247673875)) (lf 4058562945784431820814) (lf 14832738445) (lf 4501537042519412064306)) (node (node (lf 10404368998033204142098) (lf 16107618358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 531476438915366982) (lf 563017031416119356))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (lf 53330676293649) (lf 1564735) (lf 122610245099679)) (node (node (lf 6493974569610265067656) (lf 15771762704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288653833) (lf 56630687948871) (lf 909419)) (node (node (lf 84023517438318590189256710) (lf 548899) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362477613) (lf 16040714439) (lf 9224480056518695862450)) (node (node (lf 51129505521691) (lf 1736899) (lf 51129505521691) (lf 51129505521691)) (lf 9076653868811560468630) (lf 123709622509721) (lf 2072801)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 1302559) (lf 15034122336) (lf 1302559) (lf 1302559)) (lf 12819341499) (lf 14832853147)) (node (node (lf 1677860873) (lf 3162443) (lf 1677860873) (lf 1677860873)) (lf 123708011454617) (lf 105015642808479) (lf 8302034753247350751392)) (node (node (lf 29139004465171) (lf 16107372568) (lf 29139004465171) (lf 29139004465171)) (lf 1925295) (lf 647235) (lf 1648378493627121710)) (node (node (lf 7896026202252887867526) (lf 16643981347) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 92484965266054652776169490) (lf 1728595) (lf 16712130791))) (node (node (node (lf 2483101701) (lf 3277077) (lf 2483101701) (lf 2483101701)) (node (lf 105014031999119) (lf 15033204832) (lf 105014031999119) (lf 105014031999119)) (lf 35738221977629) (lf 121510733455517)) (node (node (lf 112710479126669) (lf 3244397) (lf 112710479126669) (lf 112710479126669)) (lf 6778298373) (lf 12953575585) (lf 4353927053985891008550)) (node (node (lf 99516339658901) (lf 10469859356) (lf 99516339658901) (lf 99516339658901)) (lf 12684992653) (lf 5436448837) (lf 974965)) (node (node (lf 119307280507017) (lf 136351522422836) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 121510330671253) (lf 8389615675))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 35736342749201) (lf 136354877866086) (lf 35736342749201) (lf 35736342749201)) (lf 106115557138605) (lf 52232909938719)) (node (node (lf 96217938911367) (lf 10939924496) (lf 96217938911367) (lf 96217938911367)) (lf 56628540137479) (lf 6778626117) (lf 8121032807)) (node (node (lf 47830836387863) (lf 126454441230366) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 5436465223) (lf 2007251)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 531454995955236886) (lf 531476438915268630) (lf 16980598973))) (node (node (node (lf 13355835527) (lf 3178813) (lf 13355835527) (lf 13355835527)) (lf 88521357631641) (lf 35738356211743) (lf 14967038111)) (node (node (lf 7674638256168252850312) (lf 85772107743256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 57177826181128) (lf 127008023109831) (lf 1958123)) (node (node (lf 118207768879251) (lf 1736739) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783057) (lf 16040714383) (lf 8121131061)) (node (node (lf 3394471141484863324172) (lf 15033983072) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 106115288719513) (lf 136903762026649) (lf 2040001)))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 1106053) (lf 1106053)) (node (lf 52231030431767) (lf 1925332) (lf 52231030431767) (lf 52231030431767)) (lf 12819325083) (lf 9224371956933029675162)) (node (node (lf 84122371432581) (lf 3293515) (lf 84122371432581) (lf 84122371432581)) (lf 319523) (lf 7084410014100092207262) (lf 59930162520101)) (node (node (lf 29139004465157) (lf 10469269532) (lf 29139004465157) (lf 29139004465157)) (lf 1417261) (lf 12175328519692063703106) (lf 16175194319)) (node (node (lf 13745439023113) (lf 100067638165556) (lf 13745439023113) (lf 13745439023113)) (lf 12550856883) (lf 12470404365078690807826) (lf 2023639))) (node (node (node (lf 2483200005) (lf 3227927) (lf 2483200005) (lf 2483200005)) (node (lf 8191075032088930599054) (lf 16107962464) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311901) (lf 123709890863261)) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 99517413499013) (lf 12953526433) (lf 131407143297191)) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 7315497029) (lf 974931)) (node (node (lf 119309428007049) (lf 13087719478) (lf 119309428007049) (lf 119309428007049)) (lf 9002857885867424759956) (lf 9002984002601856041108) (lf 2056379))) (node (node (node (lf 2617319431) (lf 3162411) (lf 2617319431) (lf 2617319431)) (node (lf 35736342732825) (lf 16643981419) (lf 35736342732825) (lf 35736342732825)) (lf 103915996946589) (lf 15101321435)) (node (node (lf 927837191354310790) (lf 9664225296) (lf 927837191354310790) (lf 927837191354310790)) (lf 127005338427527) (lf 112163408068740) (lf 860261)) (node (node (lf 30238650327059) (lf 136350046027806) (lf 30238650327059) (lf 30238650327059)) (lf 12819226767) (lf 6375989319) (lf 2023635)) (node (node (lf 120407194820755) (lf 12885721152) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091735) (lf 8191327264458147414166) (lf 2056415))) (node (node (node (lf 7305658333200028598407) (lf 3211583) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521357598865) (lf 11732417495893935505438) (lf 53332690051153)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 876589) (lf 963883583311200390) (lf 68726792429645)) (node (node (lf 100615582834823) (lf 15033172003) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607889) (lf 53331750412305) (lf 16712114389)) (node (node (lf 103914386186381) (lf 15436636262) (lf 103914386186381) (lf 103914386186381)) (lf 136902151184565) (lf 1117015867454554264) (lf 16980582625)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 105014166282395) (lf 123159664394326) (lf 105014166282395) (lf 105014166282395)) (lf 1548349) (lf 68725718605853)) (node (node (lf 83572548509828) (lf 3277139) (lf 83572548509828) (lf 83572548509828)) (lf 1368227) (lf 35738356162593) (lf 4280131071041755430948)) (node (node (lf 10182836931262867980292) (lf 105563585773596) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7315234853) (lf 1925325) (lf 16040714415)) (node (node (lf 13745371906056) (lf 14228553780) (lf 13745371906056) (lf 13745371906056)) (lf 29140480991253) (lf 14698602707) (lf 16577650871))) (node (node (node (lf 9463472261) (lf 3195163) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 876644) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723570745373) (lf 9298167940976811344076)) (node (node (lf 17043571204103) (lf 3342703) (lf 17043571204103) (lf 17043571204103)) (lf 98967120789636) (lf 581699) (lf 9076843046387410583718)) (node (node (lf 117110136283269) (lf 100066161770526) (lf 117110136283269) (lf 117110136283269)) (lf 7449485359) (lf 14832771277) (lf 1007667)) (node (node (lf 7969822186296669536392) (lf 12214632502) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 52232641470535) (lf 68727731888189))) (node (node (node (lf 4764917767) (lf 3309867) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293661) (lf 16644964472) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 15101321423)) (node (node (lf 2951623176328392572936) (lf 123154966773776) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1035923583015338118) (lf 6912860231) (lf 16644907238)) (node (node (lf 47830836371463) (lf 12214255651) (lf 47830836371463) (lf 47830836371463)) (lf 1450033) (lf 14027448519) (lf 2056371)) (node (node (lf 981886983818403986) (lf 16107700288) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653869361651925158) (lf 9076798001593970114710) (lf 1827007))) (node (node (node (lf 1677795335) (lf 3227973) (lf 1677795335) (lf 1677795335)) (lf 123705863954577) (lf 106115691372703) (lf 53332622934096)) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (lf 876603) (lf 5436399625) (lf 13429788191944845393964)) (node (node (lf 118208171532435) (lf 15435874339) (lf 118208171532435) (lf 118208171532435)) (lf 1080969475564880016) (lf 12396644407632502292496) (lf 16443416757)) (node (node (lf 103914386137229) (lf 1925315) (lf 103914386137229) (lf 103914386137229)) (lf 1116998273120780440) (lf 8255152219) (lf 16712081633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 8117414157133615939724) (lf 16912449603) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8254890043) (lf 14967087323)) (node (node (lf 1677795333) (lf 3227975) (lf 1677795333) (lf 1677795333)) (lf 123705863938193) (lf 105015911309471) (lf 15101305049)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 1925293) (lf 57179973910536) (lf 9298240007368015970476)) (node (node (lf 118209782145159) (lf 1925283) (lf 118209782145159) (lf 118209782145159)) (lf 3557187603) (lf 123709085556881) (lf 7986798647))) (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 122606218076311) (lf 16107880534) (lf 122606218076311) (lf 122606218076311)) (lf 68723570860085) (lf 123709890978005)) (node (node (lf 95117487743109) (lf 3211615) (lf 95117487743109) (lf 95117487743109)) (lf 6778363941) (lf 35738154827808) (lf 4353927054535982596134)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (lf 11879686285) (lf 1925339) (lf 16175145169)) (node (node (lf 88520954929289) (lf 12080472116) (lf 88520954929289) (lf 88520954929289)) (lf 522446697188851732) (lf 121510330785941) (lf 9187586568371679461560))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 18144022437905) (lf 15435915366) (lf 18144022437905) (lf 18144022437905)) (lf 103916399665309) (lf 53332690001999)) (node (node (lf 96217938927759) (lf 85771570872336) (lf 96217938927759) (lf 96217938927759)) (lf 6912663591) (lf 1728707) (lf 7047274597)) (node (node (lf 47830433718291) (lf 117658348077086) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 15906480269) (lf 2023669)) (node (node (lf 10404369013426366930962) (lf 136351656640566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 279253416822489110) (lf 423386199232135190) (lf 563017031415988284))) (node (node (node (lf 13355786375) (lf 3260721) (lf 13355786375) (lf 13355786375)) (lf 87045020344130017658339344) (lf 35738356244535) (lf 14967070879)) (node (node (lf 7674566190327676371080) (lf 16107307024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288637449) (lf 56630151012359) (lf 876643)) (node (node (lf 84023517546408279781031942) (lf 1597475) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416605713) (lf 13893165199) (lf 2007157)) (node (node (lf 51131384569877) (lf 14362001475) (lf 51131384569877) (lf 51131384569877)) (lf 106115288719541) (lf 136903762043033) (lf 2072769)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 34636831121431) (lf 1736804) (lf 34636831121431) (lf 34636831121431)) (lf 12685107379) (lf 14967070875)) (node (node (lf 139273) (lf 3195211) (lf 139273) (lf 139273)) (lf 8265006124671624773776) (lf 12819292335) (lf 1859683)) (node (node (lf 15944596496389) (lf 136349643374616) (lf 15944596496389) (lf 15944596496389)) (lf 1532067) (lf 745551) (lf 16175194343)) (node (node (lf 7896026205551422750854) (lf 16644333688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405043) (lf 6107619411) (lf 16712130775))) (node (node (node (lf 4630585349) (lf 3293461) (lf 4630585349) (lf 4630585349)) (node (lf 122606218043535) (lf 126458870415456) (lf 122606218043535) (lf 122606218043535)) (lf 68723839311925) (lf 123709890928845)) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (lf 55528894341157) (lf 12953559225) (lf 131407277777063)) (node (node (lf 117108525703317) (lf 15771861020) (lf 117108525703317) (lf 117108525703317)) (lf 15906349229) (lf 6241787981) (lf 1007733)) (node (node (lf 119309428007063) (lf 138550545711156) (lf 119309428007063) (lf 119309428007063)) (lf 134702859493557) (lf 9003002018649834406084) (lf 8255135803))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 106115557138589) (lf 52232641437727)) (node (node (lf 113810124955783) (lf 98965710602256) (lf 113810124955783) (lf 113810124955783)) (lf 88859811120685952352403462) (lf 6778560517) (lf 860263)) (node (node (lf 30238247673863) (lf 10604077086) (lf 30238247673863) (lf 30238247673863)) (lf 12819226791) (lf 6376005711) (lf 2007219)) (node (node (lf 120407194837147) (lf 14228652096) (lf 120407194837147) (lf 120407194837147)) (lf 531458844581478422) (lf 122610110881991) (lf 139105067180221))) (node (node (node (lf 11208417415) (lf 3195197) (lf 11208417415) (lf 11208417415)) (lf 88521357631633) (lf 35738356146207) (lf 14966972575)) (node (node (lf 7674638256168252833928) (lf 86871619387416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 57177826164744) (lf 118211393151111) (lf 1925347)) (node (node (lf 87421443301511) (lf 1736867) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849681) (lf 8781650092566125265038) (lf 8389566565)) (node (node (lf 3394471143134332092428) (lf 819267) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 136902151184567) (lf 1117015867454570708) (lf 1974497)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 2287540397372235497486) (lf 1966292) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 12550824091) (lf 1810525)) (node (node (lf 79174032212100) (lf 3342667) (lf 79174032212100) (lf 79174032212100)) (lf 417827) (lf 1581121) (lf 55531981545509)) (node (node (lf 10182728842672787832836) (lf 10940022812) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288703013) (lf 1695949) (lf 16175194287)) (node (node (lf 18143619768329) (lf 105565196386356) (lf 18143619768329) (lf 18143619768329)) (lf 12282388627) (lf 14430150867) (lf 2023607))) (node (node (node (lf 4630683653) (lf 3277079) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33538661785629) (lf 139103053717709)) (node (node (lf 918828891648401540) (lf 3244399) (lf 918828891648401540) (lf 918828891648401540)) (lf 810742502000967812) (lf 7121298999747529801888) (lf 9076870068535266394310)) (node (node (lf 99516339626117) (lf 10603487262) (lf 99516339626117) (lf 99516339626117)) (lf 3288719399) (lf 7315628109) (lf 974899)) (node (node (lf 6789122479188201341064) (lf 14228570166) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9002839869819446395028) (lf 9003002017000365523092) (lf 2072701))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 53328528777241) (lf 16644923512) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971885) (lf 123710025162959)) (node (node (lf 1187857) (lf 13087408144) (lf 1187857) (lf 1187857)) (lf 127005875298439) (lf 954875284410613892) (lf 991337)) (node (node (lf 47830836371475) (lf 138549069316126) (lf 47830836371475) (lf 47830836371475)) (lf 16040583343) (lf 7449731143) (lf 2023603)) (node (node (lf 120409073901723) (lf 126456722931776) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 9076798002144061571222) (lf 2056383))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (lf 106113677910169) (lf 11732412989545260630046) (lf 53332690051105)) (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (lf 385059) (lf 1035941177349128326) (lf 68726792429613)) (node (node (lf 118207768879239) (lf 15033720928) (lf 118207768879239) (lf 118207768879239)) (lf 864788446912544912) (lf 6510223437) (lf 16712114357)) (node (node (lf 121506572230797) (lf 876611) (lf 121506572230797) (lf 121506572230797)) (lf 136901614280857) (lf 1794139) (lf 16980517089)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 105014166282391) (lf 14362116182) (lf 105014166282391) (lf 105014166282391)) (lf 35738222026805) (lf 68725987057741)) (node (node (lf 9887797121270329483268) (lf 3195229) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466531) (lf 35738221944865) (lf 4280113054993776934948)) (node (node (lf 86321931657363) (lf 10469531676) (lf 86321931657363) (lf 86321931657363)) (lf 7315365933) (lf 1695939) (lf 8855513644349823500462)) (node (node (lf 17593863946248) (lf 117659824472116) (lf 17593863946248) (lf 17593863946248)) (lf 33538661720085) (lf 14430134419) (lf 2039929))) (node (node (node (lf 10000343173) (lf 3293467) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 1925220) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 9298167940976811278492)) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (lf 1368103) (lf 680003) (lf 9076870068535266164902)) (node (node (lf 6641530511650192507012) (lf 105563719991326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 14832738501) (lf 811091)) (node (node (lf 7969822190145161576584) (lf 126456051843126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307680295) (lf 52232641470487) (lf 68727329366109))) (node (node (node (lf 4765048839) (lf 3326251) (lf 4765048839) (lf 4765048839)) (node (lf 35736342700049) (lf 16913399932) (lf 35736342700049) (lf 35736342700049)) (lf 9298023808194401697948) (lf 123710025097375)) (node (node (lf 2951695242168969035784) (lf 9664495632) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8486322024707295297670) (lf 6912925767) (lf 16644964585)) (node (node (lf 47832447049751) (lf 12215148598) (lf 47832447049751) (lf 47832447049751)) (lf 4362477615) (lf 14966989007) (lf 1859795)) (node (node (lf 981886983952621714) (lf 136352327729216) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651925142) (lf 123709622509781) (lf 1126035162746568894))) (node (node (node (lf 73735) (lf 3293509) (lf 73735) (lf 73735)) (lf 88521223381137) (lf 12953575607) (lf 53332622934048)) (node (node (lf 10403111059) (lf 14228324376) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318609442) (lf 5436383241) (lf 139104396091565)) (node (node (lf 118209782145171) (lf 15436374118) (lf 118209782145171) (lf 118209782145171)) (lf 1080969475564863632) (lf 132506252353743) (lf 8121147495)) (node (node (lf 121508719730829) (lf 1966147) (lf 121508719730829) (lf 121508719730829)) (lf 1116998273120764056) (lf 6376087635) (lf 16712081601))))) (node (node (node (node (node (lf 548869) (lf 3195139) (lf 548869) (lf 548869)) (node (lf 8117414155484147122316) (lf 16913031292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228341811) (lf 14832853203)) (node (node (lf 73733) (lf 3293511) (lf 73733) (lf 73733)) (lf 106113677861009) (lf 12819325111) (lf 15101304993)) (node (node (lf 15944596496403) (lf 10201423896) (lf 15944596496403) (lf 15944596496403)) (lf 1433763) (lf 647245) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 1966115) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 132505178579089) (lf 7986667575))) (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 105014032031887) (lf 136353804124246) (lf 105014032031887) (lf 105014032031887)) (lf 68723570860061) (lf 123709890977949)) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (lf 3557072901) (lf 12953575613) (lf 4353900032388126785574)) (node (node (lf 117110136283283) (lf 10469802012) (lf 117110136283283) (lf 117110136283283)) (lf 12684992677) (lf 1053962173398220994) (lf 16175145137)) (node (node (lf 101715631349911) (lf 15772057652) (lf 101715631349911) (lf 101715631349911)) (lf 522450545680875540) (lf 121510599237829) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 35736342749209) (lf 15772467302) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021045) (lf 53332690001951)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (lf 6912532487) (lf 1859779) (lf 7047274597)) (node (node (lf 17044108140551) (lf 123155906297886) (lf 17044108140551) (lf 17044108140551)) (lf 12819243183) (lf 8707854109071898083468) (lf 2056437)) (node (node (lf 10404369013426501148690) (lf 138550679928886) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 531458844581576742) (lf 531476438915366934) (lf 563017030879117372))) (node (node (node (lf 10134610055) (lf 3227955) (lf 10134610055) (lf 10134610055)) (lf 87046200935750735069642768) (lf 35738356244511) (lf 14967038159)) (node (node (lf 7674638247921714299016) (lf 136349106503696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 57177826181156) (lf 56630687883271) (lf 1007723)) (node (node (lf 87421443301523) (lf 1335363) (lf 87421443301523) (lf 87421443301523)) (lf 4362477585) (lf 16040845519) (lf 8389599349)) (node (node (lf 51131384569869) (lf 14362894422) (lf 51131384569869) (lf 51131384569869)) (lf 101717107974297) (lf 136904298930389) (lf 2040049)))) (node (node (node (node (lf 548883) (lf 3293443) (lf 548883) (lf 548883)) (node (lf 52229017165847) (lf 15436775526) (lf 52229017165847) (lf 52229017165847)) (lf 12685107355) (lf 14698569883)) (node (node (lf 204809) (lf 3244363) (lf 204809) (lf 204809)) (lf 1335331) (lf 12819292319) (lf 6913040483)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (lf 1925307) (lf 745539) (lf 132507192058063)) (node (node (lf 1253401) (lf 16912449571) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 5839151123) (lf 16712130743))) (node (node (node (lf 1409392645) (lf 3162391) (lf 1409392645) (lf 1409392645)) (node (lf 122608365592727) (lf 15033262176) (lf 122608365592727) (lf 122608365592727)) (lf 35738221912093) (lf 139103322218709)) (node (node (lf 95118293049477) (lf 3342701) (lf 95118293049477) (lf 95118293049477)) (lf 55528894275589) (lf 12953559217) (lf 128108608413863)) (node (node (lf 99516071190661) (lf 16107405340) (lf 99516071190661) (lf 99516071190661)) (lf 15906218125) (lf 7315529805) (lf 958547)) (node (node (lf 101715631349909) (lf 105565330604086) (lf 101715631349909) (lf 101715631349909)) (lf 6936804533563976614036) (lf 8117540287063797563540) (lf 2072827))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 53330676293663) (lf 1966187) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472885) (lf 12913153249393756454942)) (node (node (lf 113811198828687) (lf 100065222246416) (lf 113811198828687) (lf 113811198828687)) (lf 100617059360903) (lf 11953940561512599404548) (lf 8121032805)) (node (node (lf 47830433718279) (lf 15771877406) (lf 47830433718279) (lf 47830433718279)) (lf 11745419407) (lf 7449747535) (lf 2056439)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 101717107957927) (lf 119311441649815) (lf 9335178535360133824700))) (node (node (node (lf 13355901063) (lf 3244349) (lf 13355901063) (lf 13355901063)) (lf 106113677910173) (lf 34638576148511) (lf 8265145767599913156766)) (node (node (lf 1204243) (lf 10200834072) (lf 1204243) (lf 1204243)) (lf 368675) (lf 127007486173319) (lf 2056427)) (node (node (lf 100615985504407) (lf 14362001443) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 1712209) (lf 8389566517)) (node (node (lf 86322065875085) (lf 1597540) (lf 86322065875085) (lf 86322065875085)) (lf 136901614297241) (lf 1117012018962530456) (lf 1974465)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 3468267126628559306766) (lf 16644735096) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 16845856923) (lf 68725987057755)) (node (node (lf 83572078723204) (lf 3178833) (lf 83572078723204) (lf 83572078723204)) (lf 811043) (lf 35738356260913) (lf 59930162274341)) (node (node (lf 10182836931263069331474) (lf 98966515908636) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4094042157) (lf 1679555) (lf 16040911055)) (node (node (lf 18143619751945) (lf 12080144436) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 14698586323) (lf 16577781975))) (node (node (node (lf 4630814725) (lf 3293463) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140627843104910) (lf 138553498501216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570810925) (lf 121510330736797)) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (lf 98967590576290) (lf 1597507) (lf 9076870068535266394278)) (node (node (lf 117108525670533) (lf 10940039198) (lf 117108525670533) (lf 117108525670533)) (lf 4228259887) (lf 7315496973) (lf 1007715)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9002857884217955877012) (lf 9003002018649834291348) (lf 68727732019293))) (node (node (node (lf 1543626759) (lf 3244331) (lf 1543626759) (lf 1543626759)) (node (lf 35736342732817) (lf 16912449643) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971869) (lf 15101321431)) (node (node (lf 26939175854089) (lf 14228258832) (lf 26939175854089) (lf 26939175854089)) (lf 819750800901554310) (lf 1630279) (lf 136905372803303)) (node (node (lf 47832446984211) (lf 12080021539) (lf 47832446984211) (lf 47832446984211)) (lf 16040452239) (lf 7449862223) (lf 2056419)) (node (node (lf 981871590655615122) (lf 12885778496) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 9076770979996205891734) (lf 1958111))) (node (node (node (lf 1140924423) (lf 3350935) (lf 1140924423) (lf 1140924423)) (lf 123705863954585) (lf 106115691405471) (lf 53332689952801)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 483375) (lf 1035945575395639430) (lf 68726792233005)) (node (node (lf 118209782161559) (lf 819235) (lf 118209782161559) (lf 118209782161559)) (lf 1080969475564880044) (lf 53331750395921) (lf 16980549845)) (node (node (lf 121508719730843) (lf 1925187) (lf 121508719730843) (lf 121508719730843)) (lf 864792845495992472) (lf 6376104027) (lf 16980517057)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 122606352326807) (lf 126458199326806) (lf 122606352326807) (lf 122606352326807)) (lf 35738222026781) (lf 53332555702301)) (node (node (lf 9887797121271134814221) (lf 3277149) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1859747) (lf 35738289143856) (lf 4280131071041755185188)) (node (node (lf 99516071190675) (lf 13087506460) (lf 99516071190675) (lf 99516071190675)) (lf 7315234829) (lf 1794255) (lf 16175194321)) (node (node (lf 17593863929864) (lf 123157382692916) (lf 17593863929864) (lf 17593863929864)) (lf 270245118056103956) (lf 14698569875) (lf 16712114361))) (node (node (node (lf 11074084997) (lf 3326235) (lf 11074084997) (lf 11074084997)) (node (lf 18144022470681) (lf 1966180) (lf 18144022470681) (lf 18144022470681)) (lf 95509714816837451367415836) (lf 1826911)) (node (node (lf 9961448981879765196806) (lf 3187075) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 3691372583) (lf 811075) (lf 9076870067985174806694)) (node (node (lf 1237015) (lf 10603749406) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 15906480325) (lf 811059)) (node (node (lf 7969822190145161560200) (lf 12214689846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680279) (lf 47834326425623) (lf 68726792364093))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 53328528744465) (lf 138555109113976) (lf 53328528744465) (lf 53328528744465)) (lf 9298023808194401632412) (lf 15101321375)) (node (node (lf 114908697043081) (lf 126453501706256) (lf 114908697043081) (lf 114908697043081)) (lf 3288653861) (lf 5839052807) (lf 1925227)) (node (node (lf 47832446984199) (lf 12885426211) (lf 47832446984199) (lf 47832446984199)) (lf 3288719377) (lf 14027448463) (lf 1859763)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 9076626847213796245654) (lf 136903762043093) (lf 2072825))) (node (node (node (lf 1140924421) (lf 3342661) (lf 1140924421) (lf 1140924421)) (lf 106113677893785) (lf 106115691307167) (lf 53332622835744)) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (lf 1433773) (lf 57179973926980) (lf 132507057627309)) (node (node (lf 100615985488007) (lf 876579) (lf 100615985488007) (lf 100615985488007)) (lf 1466419) (lf 123709085573265) (lf 8121147479)) (node (node (lf 6936696433977169445004) (lf 1966275) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1531963) (lf 8255168603) (lf 16175079617))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2986120846b0941 0xf82531c4dd0b85 0xee21ecc3d90eaa 0x114c1d7c3af0e9a) (w 0xf721dcc1350566 0xca40ff43e1871a 0x12041884a65864e 0x1ccc2e2447988f2)) (q (w 0x150405a44818b96 0x172e32384808b8b 0x1cce22683f10765 0x299e3c986670ba1) (w 0x29a6353873f0795 0x804104840f03b9 0x1cd43a085c694d7 0x124092802494db))) (q (q (w 0x16ba537c5ad0b62 0x16c22d7c5b70e96 0xe041e445b78eb2 0x1752539c15d14e3) (w 0x29de0b88a758f26 0x174c2ea879709e9 0x72409181fe94f3 0x59c0b6802494f7)) (q (w 0x29fe0ae85c894fb 0x174e2e987530bb1 0x172a2ecc10f0745 0x22dc42645cb8296) (w 0x11dc23f8310909b 0x2a0634786a288ef 0x277a541c1330b61 0x2232542c7eb0fbe)))) (q (q (q (w 0x120c1184a879182 0x2a2e13b81b69513 0x2152546c4910621 0x19ac53a4a8f9182) (w 0x2a4649c899b0b2a 0x1f944ee4a93933a 0xf62542ca8514be 0x123c1ee4a95891e)) (q (w 0x9d45444a978f2a 0x2a0e3bd8a829513 0x58241dc8c11075 0x9ac1184a999062) (w 0x245c09989209537 0x2a7e3aa83b2953b 0x6d2418c83102c5 0x284c23c4aa184d6))) (q (q (w 0x9ac1194aa392da 0x2a9e1c083a4954b 0xe7e1d38731073d 0x28521d3c811106d) (w 0x224a408c9a90266 0xbf4289885b114e 0x1bac38a8310906f 0x2aae1c883b29553)) (q (w 0x49c0124aad824e 0xbf440a885c955f 0x2ac613f899490bb 0xf72559c5950b61) (w 0x1cfc34e4ab58f2a 0x2ae623184a2956f 0x6da53bc66b14ed 0x22f44194abb84d6))))) (q (q (q (q (w 0x2a9e3b58aa69067 0x2af6095812d1335 0x1ddc2d84a9d953a 0x18dc2934abf8c72) (w 0x205441c4ac18c56 0x2b0e19083109073 0x280e4c68a030049 0xc42562c4570765)) (q (w 0x9ac4a34ac7890e 0xa040db4ac98502 0x2b363ca83de9597 0x149a42dc85b05f9) (w 0x92567c6050a7a 0x92568c17502d6 0x250a4a0c9371282 0x29f64f1896d14fa))) (q (q (w 0xa744ae879b07bd 0x1de45624ad38536 0x2b045374ac5871a 0x2abe09d8aae9583) (w 0x2b5609881210049 0x2b0426886090c79 0x16c256bc5b30b62 0x2b54567c5b3159e)) (q (w 0x2b663f38a1495ab 0x2b6e2ca8ad50ba9 0x16540d18ad715a1 0x2b463f3890a8347) (w 0x235a56bc129037d 0x22fc4294add86ce 0x45417e882515bf 0xbf456f881695c3)))) (q (q (q (w 0x1fac1fb4817813a 0x2b7e12788ec87ef 0x2b8e2898a871165 0x2b02572c2a105cd) (w 0xa6c26184f30b2a 0x22f44044ae780e2 0x2bae008885715d3 0x111e22384550621)) (q (w 0x144c0088ae9111d 0x2ba63ad87dc88ab 0x1a6a576c3810741 0xe341da4aef8e6e) (w 0x2bce1c083c695e3 0x112622484590621 0x204a57ac2a90d39 0xe440814813902a))) (q (q (w 0x2bde1c98762902b 0xb9a555c1231555 0xe4c1884af98552 0xaa4369869c95f7) (w 0x29ce3c38a7295fb 0x13ca57fc34505ad 0x1ecc1884b018ac2 0x2c160a5819c9607)) (q (w 0xf74583c13f0339 0x202c40480109613 0x202e36985009013 0x672585c1cb0469) (w 0x23c4054b0d8112 0xb4457d83dc9017 0xe341d84afb8536 0x8160e58204961f)))))) (q (q (q (q (q (w 0x2bc2575caeb05f9 0x15e43404af187d2 0x215e42b82fc9623 0x1a62589c73f078d) (w 0x23c2804b158e6e 0x2c663698a3e962f 0xc42447c88f0a25 0x111418844418882)) (q (w 0x276448d8b1b88a6 0x2c7e3f38a5c963b 0x7343094b218fbe 0x2c963d886651647) (w 0x2c9e1d58327056d 0x25a594c0470765 0xc9c1d94b2b807e 0x2cbe0518208965b))) (q (q (w 0x2c3a598c37f076d 0xfa41f04b3387d2 0x98412a891a966b 0x20144018010966f) (w 0x20160e482349007 0x172259cc2550cf9 0x2cf63c38b3b82a2 0x2c0a59fc13f0901)) (q (w 0x19943ee4b038dde 0x19f25a1c7b11683 0x5340ce4b458c7e 0x2d261248b04968f) (w 0xf1257fc29b15fd 0x24ea1e2c3cd0e6a 0x130c27943cd8296 0x2d2e042819e8e6b)))) (q (q (q (w 0xf2a5a6c10f125d 0x1ed45904b4f8702 0x17243a083ca96a3 0x2d563a085c896a7) (w 0x6725abc78716a5 0x5445ab4b59811e 0xaf426b87e7144a 0x1f9c4e14b5b95a2)) (q (w 0x2d7e1688b5b16bb 0x2b043d283f308bd 0x2d7c27585df0b2a 0x1c414d878b0986) (w 0xbfc3ba8b510d5e 0x6725afc30b0612 0xfcc047813f166e 0x2b0456787a50baa))) (q (q (w 0x1e2c27585df0b2a 0x2abc3ba8ad10d5e 0xc2c261829b00e2 0x1dd457483b29583) (w 0x16cc3ac87dc96c3 0x2ba41db82b90096 0x1acc3c58b610f46 0xbfc14d8aaf0eea)) (q (w 0x13cc2b08b5f069a 0x2b0603884c31582 0xc44208840b0fb9 0x177c27985210ac2) (w 0x2bc43d283b3064e 0x2b0416b83e9071a 0xa6c3c584c3155e 0x1dd435986af00e2))))) (q (q (q (q (w 0xcb4208845e955f 0x2abe5578ad89583 0x67a5afc48f0fb9 0x1b4c1744b618222) (w 0x2a3c4524b638552 0x7241014a8f85fa 0x2d9e038873496cb 0x1f125b4c0a901d1)) (q (w 0x2db61d18b6b8e76 0x10b45b7c76f0745 0x2d9c2ef8ae696e3 0xc2c16b4ae78ee6) (w 0x2dce038829b15ce 0x2d6a5bac42d0941 0x2d7456c8b7309d6 0x2d6c3f3892e96b7))) (q (q (w 0xe043b7842d0bb2 0x2d6e5908ad116ba 0x2d6c5aec7e713b5 0xdc40744b5b8fd6) (w 0x2d763f58b5c96e7 0x4145bbc08f033d 0x1d8c3778acf16f3 0x1e941ea83cf0baa)) (q (w 0x130c27585df0b2a 0x1dcc35886af0f16 0x2b441308b5b15b2 0x8ec48843cf96ba) (w 0x23c0128b0501f6 0x29bc2d889230092 0x1ac6038829b0986 0x1dbc537c6150f89)))) (q (q (q (w 0x1ac42d64acf885a 0x1e941ea83d1159e 0xf721e8c2610ee6 0x662358c75b0faa) (w 0xf443d186b1027e 0x1e9c3ac82610f16 0xf3c5b385650fa6 0x2b645ad8b5d1642)) (q (w 0x2d621e8c6af15a2 0x1f5609f87d384c2 0x1ac43d18a6f0b61 0x1e9c1e881050faa) (w 0x2b643b9878b0eb2 0x10b43b78ad116b6 0x12821e8cb5d1642 0x1ac613087dd08c6))) (q (q (w 0x2d8a537c10f033d 0x18843e24acf811e 0x1e2c35887a707a2 0x10b456885610d66) (w 0x40a1e8cb210ede 0x2c1609286b18392 0xf445adc7e71351 0x1f721e8cb5d155e)) (q (w 0x2d1453c4b678912 0x13cc2ef859507aa 0x18841fb80710986 0x269c573891704aa) (w 0x177c3d283cf135a 0x2d4456884c309e6 0x2b641e88773155e 0xf3e3c580710d5e))))))) (q (q (q (q (q (q (w 0x1e921e8c09301c9 0x16c21fbc5eb0ee6 0x7341014a798c72 0x2b9e3c385c8955f) (w 0x2bca5a2c0fb0465 0x10b41d04b7b88d6 0x17525bfc76f16fb 0x13ac56d4b818b2a)) (q (w 0x10543b14adb8986 0xd9c2524415882e 0x144c54388a49707 0xd3c0714a878ca2) (w 0xf4605183d0970b 0x1f725c3c40f08b5 0xc243d982d7090e 0x1ecc5b34b898536))) (q (q (w 0x3461a780d096cf 0x16c25c5c4391235 0x1f9c4a84b8d8c7a 0x2e461fb8a14971f) (w 0x6be13581af1719 0x8e25abc13f16ad 0x93c5ba41af835e 0x14540d74b8d88d6)) (q (w 0x2e3c50a8b5709e6 0x1f743ac87b1171a 0x1e7c16b834f069a 0x1e2c14d82bd0f46) (w 0x1acc03884c309ae 0x1f9c3da83cf0ce2 0x2e445ae83bb1642 0x1f9c1e786af0f16)))) (q (q (q (w 0x123c5748a96835f 0x1e2c5c844f382de 0x270a3cfc3cf0d5e 0xf3c0d7879f07de) (w 0x2c043f38a250fce 0x1f720d7c0710986 0xd3456d8ad50346 0x16541f782d70616)) (q (w 0x1e2c14d877307ee 0x1acc35780710986 0x179459087b50ce2 0x6bc56c84eb079e) (w 0xfd43ba87a48347 0x1e7e1fa8b5a835f 0x11020d1c1a3079e 0xb441d984418896))) (q (q (w 0x68c1fb8ad88897 0x68e1e7878b0d5e 0xf3e22e830308c1 0x16ba16bc29b05ad) (w 0x16542d9445d8992 0x10cc12984a488c3 0x1f9c3f48a328f47 0x1a6a56dc1a315ab)) (q (w 0x1e92574c3a50e7e 0x34a580c7730bbe 0x23c1754b57869e 0x1dcc3ba899a971b) (w 0x2e4611e80ec971f 0x2e4e2e4873d0d45 0x3aa5cac0cf046d 0x4c0c44b97818a))))) (q (q (q (q (w 0x2a41044b99802a 0x2e7638c83109737 0x2cca32ac6550ba1 0x1102594c38d1652) (w 0xc42599c44f14b2 0xec2221c44308a2 0x2e7e181838f0572 0x2e86037807107bd)) (q (w 0x6f25d1c73d0d4d 0xfc1da4ba580c6 0x1aa25d3c12f037e 0x5dc5694ba98e0e) (w 0xd140b982da95a7 0x2eae1ed83dd0536 0xf7a5d6c4d70d7d 0xd625d7c5d70d5e))) (q (q (w 0xb441ed4bb1818a 0x2ed65d185c89767 0x10625dbc4dd0901 0x11f41ed4bb98396) (w 0x17745c04bbb8f2a 0x2efe264869c977b 0x2f0601e803f075d 0x28925e1c7671431)) (q (w 0xd1c5614bc589ba 0x2f1e09985b29587 0x2f263a4875f0769 0x2f1a5e5c7970d7d) (w 0x425e6c77b0b2a 0x1e4435b48139026 0x2f460468504979f 0xf7a5e9c6d1147d)))) (q (q (q (w 0x13743544bd585aa 0x2f66062823897af 0x117a563c48d158d 0xd441ed43098612) (w 0xf841a683de97b7 0x1a3c3524bdd871a 0x2ece3cc8bb297bf 0xed25f0c79907c1)) (q (w 0x195c53a4b2d965a 0x54009818c97c7 0x2f9e56383e097cb 0x1a9a5f4c0430411) (w 0x2fb626e8beb8d1e 0x2fb25f3c79517cd 0x1e541f04bed8f06 0x1a40714bef88fa))) (q (q (w 0x1b41ed4bf180c6 0x2b4e1dd8ad297e7 0x16ca5fac62f0b61 0x11ec1ec4bf78082) (w 0xe340b78a9697f3 0x10c19482b897f7 0x171602285c497fb 0x3425abc06916ad)) (q (w 0xa645fe40d180d2 0xb6614d82d897fb 0x13d238ec6eb0e39 0x130426a44f58986) (w 0x134e26084d289ab 0xb6a16ec29b05b9 0x130c27b42db8536 0x1c0e374870289ef)))))) (q (q (q (q (q (w 0x1c02382c6e90e09 0xa6415c47018dd2 0xad614c82b48573 0xada15dc2990575) (w 0x1e3c59a42b78532 0x2c9e14c8b26966b 0x2c02578c77515e1 0x1f345604b018f1a)) (q (w 0x2b061f28bee8f9b 0x2f325f7c3e717f5 0xa645614bcd8bc2 0x1cce09587329587) (w 0x1be237dc6e10df5 0xa4c16646f98dc2 0xe2e14a838a859b 0x133a2c9c4bd0b25))) (q (q (w 0x12ec27444cf8972 0x1c2e371870a89d3 0xac2384c6e30e11 0x258458e42b18522) (w 0x2ca61f48b28963b 0x2f1a1e8c27d07a1 0x1b145f64bc78ef6 0x298e3c18a6297db)) (q (w 0x2bea57ec77115f9 0xc345cf4afb8f32 0x203e4078010973f 0x42403c8070021) (w 0x214c17e4011901a 0x214e42a82fc901b 0xe2a17ec85905f9 0x21a41c5485590ce)))) (q (q (q (w 0x216644585128717 0x144a433c88d0a25 0x224c28948699122 0x144e44a85129117) (w 0x164a446c89b0b25 0x22fc41745939132 0x211e45f8846905f 0x228a440c8bf1101)) (q (w 0x22fc4584891917e 0x203645f880c9127 0x164a42cc8bf10b1 0x230440c4593917e) (w 0x209e46088269033 0x2272436c8c110d9 0x230440348959182 0x214e4608852900f))) (q (q (w 0x20a2433c8c110cd 0x22f44254829917a 0x21ee45e887a9097 0x2152442c8bd1109) (w 0x22dc40e4855917a 0x219645b8864903b 0xbf2008c8b70021 0x22dc43442fd916e)) (q (w 0x207e453881e90d3 0x20f2416c8a71059 0x229c43e483d914e 0x221e453888690fb) (w 0x203a44cc8a71141 0x229c445480f914e 0x211643b88449117 0x214241fc877107d))))) (q (q (q (q (w 0x21dc410485190ee 0x210e43b88429043 0x9243bc9fb0049 0x1314012451d8a3a) (w 0x13062608024898b 0x9244dc9650049 0x12dc012489d93f2 0x130e2618024896f)) (q (w 0x92263c4c70049 0x148c01245178a2e 0x22864f780248a47 0x92451c9e30049) (w 0x281c01248a79396 0x22de4ff80249163 0x9245ec9e70049 0x27cc01248bf9366))) (q (q (w 0x23ee47d80249183 0x924b2c9eb0049 0x235401249999332 0x9648f802491ab) (w 0x149a011c0230a4d 0x64293491f92d2 0x7e00f85268033 0x21da293c985123d)) (q (w 0xa3c44d4877930a 0x22764c1889c9137 0x131a25bc967096d 0x1dd459444c7853e) (w 0x22864bc88a0923f 0x229a451c96d1145 0x264445848a792c2 0x22de4c488b69163)))) (q (q (q (w 0x22fa45ec9711179 0x25f446048bf92ba 0x23ee47888fa9183 0x26624b2c97512c9) (w 0x232c46a496992b2 0x9648a80249197 0x2ba246acafb07b1 0xaa434f49158552)) (q (w 0xaa455b83a09333 0x10ac21689329367 0xe141c18aea9397 0xe7c1d182a713c7) (w 0x2cb401f82b893cf 0x1dc44d949eb876a 0x7c0118a029367 0x13024f7ca550032))) (q (q (w 0xf224f9c17302d2 0x7a4fcc46b02ba 0xeca4fdc6530cb6 0x1d6c3d98b2d08be) (w 0x281e1c083a293ff 0x1292574cac71569 0x13744d14afb8856 0x163c26f88089653)) (q (w 0x222a5fdc5c70902 0x2522326c64d0c96 0x1d1c4ff4bff8d9e 0x10b4219891693ff) (w 0x1d9c3b48a429803 0x1da43b589a09807 0x301e36789a0980b 0x2982604c6cf1485)))))))) (q (q (q (q (q (q (q (w 0x13242da4c0b8866 0xd1c1a980e2981b 0x304602383b0981f 0x8225cfcb9f071e) (w 0x30561d78c1397fa 0x1db434d87370f81 0xb041638aea982f 0xa8415e82e69833)) (q (w 0x2c3e1c68b0f07b6 0x2e7e1c78b9f0765 0x306e1b7836b0621 0x228a60ec1431011) (w 0x1d6c3e74c1f8246 0x2a405583b70e06 0x1de4610c20917fa 0x3096086819e9847))) (q (q (w 0x19f2613c2c517bd 0xe3c5dc4c298c86 0x6741e182ea9773 0xaac1c38aea9857) (w 0xb9a616c2e9078e 0x40a617c2930522 0x7241c8859d02f6 0x4441a4c318246)) (q (w 0x164619c165106b 0x1e6c1f28b0e986b 0x20c03c8812961f 0xe1c0a183c8986f) (w 0xb0c15f885d1026 0xbb417582ab054a 0x30ee1c483c89873 0x30dc61c4c3d8286)))) (q (q (q (w 0x11ec1ee4c37987a 0x1e6c1c683e50306 0x11f4241893a9873 0x31060a08198987f) (w 0x8e2621c7410791 0xcbc2e24c458186 0x1f3c10485b51846 0x17163bc86390272)) (q (w 0x4e41048bfd076d 0x1712611c7790c72 0x20aa2e2cc230eb6 0x43461a4c238022) (w 0x67c0ce82eb020e 0x311e02584d2986b 0x30aa624c2c50d4d 0x4e42d84c4b811e))) (q (q (w 0x313e09d85b0989b 0x229a628c107101d 0x314e00c801f0046 0xba262ac13f0ba9) (w 0xa5414883cb032a 0xb0c1e54c578526 0x316e11480e898b3 0x38a62ec7e5166d)) (q (w 0xf941ee4c5f8152 0x2cdc61c891898c3 0x51c0ce4c6384aa 0x1a6c4bb4c6580f2) (w 0x3072633c291052e 0x31a61e58c1d829a 0xefc1c4811b0335 0x20a417482ab18d2))))) (q (q (q (q (w 0x31ae0c1893c98d3 0x9541248c631221 0x1b9c3e18a5698c7 0x21ac21e4c6d8dc2) (w 0x31c6202880d18df 0xcc2639c47d0969 0x31a41e34c758566 0x1a6c17282df10ae)) (q (w 0x31a639d87370f56 0x100423982fd10e9 0x31e608285b098ef 0x1f243e086e718e1) (w 0x150402284d298e3 0x4e410485b518f7 0x1b9c3e04c7d8ef6 0x1f143d48a8698ff))) (q (q (w 0x320e3d587c49903 0x1e4c3ee4427884e 0x321e31589ee990b 0x322617982f906d1) (w 0xfea645c14708a9 0x32361d783b7071a 0x1e40ce805905d1 0x216445486fa991f)) (q (w 0x16542e24c918dc2 0x317422787f7142a 0x115c63e45c5847a 0x273459b85950c72) (w 0x1716130823d0b8a 0x217a62ec3191921 0x1a7a649c369101a 0x1fbc4ef4c95806a)))) (q (q (q (w 0x171464cca5d192f 0x216444b45c584c2 0x326e18c86fa912f 0x32761c683e50765) (w 0xf2a5d8c48b1761 0x67a64fc19d05c6 0x1fdc4e14ca1806a 0x12ec25c880a9947)) (q (w 0x2cc61508b30994b 0x1a6a653c69b0e86 0x1a5c4054ca98dca 0x20bc0b28c8f00b6) (w 0x1bec64888a90c86 0x67c0788ca50632 0x293a655c08f033a 0x32be5438cad8fc2))) (q (q (w 0x1152658c7e113b5 0x1a6c34f86e5099a 0x128420d8c8d0542 0x63c6578213028e) (w 0x133441a44558ef2 0x3294647869f02ca 0x23c0ce819f01e2 0x32be3f089c2906b)) (q (w 0x101e203885510ad 0xa6c3758351088d 0x111c3d787dc888f 0x32bc3cd838d07c6) (w 0x323420d84a108c6 0x115432188350542 0x4fc6558c671962 0x67c0ce810501e2)))))) (q (q (q (q (q (w 0x63c0478575194a 0x1de42a6863f0ed2 0x200c14a874290ab 0x13a440584cd0d22) (w 0x32c41ae870b184e 0x17f42ff88811126 0xc6437d8c911152 0x67c0788ca50a9a)) (q (w 0x3246047819d029a 0x1a64659c4cd100d 0x2a1c32886e5114a 0x216c20f811a996b) (w 0x1284008880f1056 0xba434f83c3099a 0x119442d4cb781e2 0xb7c1558c2d101e))) (q (q (w 0xd8c65a8511196e 0x32446338cb106ba 0x674078814d0292 0x23c2ba8ca5033e) (w 0xe5c3f288550f02 0x1a0433e854d0ed2 0x1cfc35348558b8a 0x319e6458a86985b)) (q (w 0x1f7458d87cd0e51 0x293438682d10d5e 0x128420387430efa 0x1a541f18c8d0836) (w 0x255441a848f0542 0x319c32185fd0bfe 0x176c26b880b099a 0x32ac08280f1027e)))) (q (q (q (w 0x23c2ba819f033a 0xe5c0c789c7071a 0x15342b7876906b6 0x28144c78a571322) (w 0x1e4c2ca877b14b2 0x1fbc4ef836306ba 0x10223e6c63f14ba 0x46c2328387083e)) (q (w 0x44407882b10b6 0x18042ff880b099a 0x5242ed8a8709ae 0x674078813f029a) (w 0x1f340478575033e 0x1fbc4ef835d06c6 0x281450c85950f26 0x215452e8a57131e))) (q (q (w 0x1a0433e863f0a9a 0x270a2e2c3970b8a 0x12d41f285ff8fde 0xf123e6cc3f089a) (w 0x176a41ac337066a 0x322e0c188558f26 0x24f44d784d70b2a 0x1f340478503139a)) (q (w 0x924130823d18c6 0x53401c88089923 0x1a4434981950322 0x20643a183c9013e) (w 0x30f443088630806 0xc6463b83691926 0x32de15582e89957 0x21c40ca814d0022))))) (q (q (q (q (w 0xcd421e8c3d078a 0x17f465582f7066e 0x1bcc5438c810f52 0x1e0462b87690632) (w 0x32ee19b83c69973 0xc5c39d8c6905be 0x31a63e487c1182e 0x32ac63b8c3d0b25)) (q (w 0x324c42f87ab0f8a 0x32f6379831906d2 0xaac21e880910dd 0x53439d82e90f8a) (w 0x21be1e283c7032a 0xbdc19b8335187a 0xc6465c850d197a 0x1e0462b876918d2))) (q (q (w 0x31fe3708c7e98d3 0x32e64fe87ef1391 0x97c33b8c9118d2 0xe5c12a82610492) (w 0x18fc3b48c7f06b6 0xa4c14882e898d3 0x32f618b87c89923 0x10846414cbf8dea)) (q (w 0x1e0461384e89983 0x426681651016 0x3c408d86431987 0x32940cf819d10ce) (w 0x1f0438586f3011e 0x209c41788811126 0x218442f87ab084e 0x32fc63f83691926)))) (q (q (q (w 0x209e340854d0ed2 0x1a5c619805b1015 0x67417480f10556 0x13a4405482f833e) (w 0x309c4098889198b 0xaac34b8781029a 0x674174882f0286 0x2a1c3d487c1011e)) (q (w 0x32e42a6876918fe 0x51c1558808905f 0x23c0ce82e90282 0x31fc4178643111e) (w 0x1da43408cb90a9a 0x14ac58a87c0905f 0xcd44174cc78de6 0x331c1cb88270676))) (q (q (w 0x209e3b48c690d02 0x209c417c08f1921 0x10cc661811a904f 0x3c43d486430f8a) (w 0x32940cf819d106e 0x221c45d870b011e 0x216c42e882d074e 0x1a04663854d18fe)) (q (w 0x20bc443c7691982 0x32fc1cb882706ba 0x46a413c76918d2 0x1fbc50a4c239846) (w 0x1a042bc88269987 0x24f2413c5c518d2 0xa846464c698cd6 0x3141748b1d1993))))))) (q (q (q (q (q (q (w 0x60c1f18239057a 0x123c3c9866b071a 0x23444d7877b0272 0x1f3404789cd127a) (w 0x95411e818f18c6 0x332e12f824904c2 0xcd461e8cb910dd 0x21be65f82f7066e)) (q (w 0xb7c1618cb30d39 0x31dc39e8591078e 0x32943e28cab10ce 0x21843d583870ae2) (w 0x21bc1b48c711926 0x98412a8cbf18fe 0x315c663825f0492 0x19f433d8ccb0f02))) (q (q (w 0xd6c1cb85c5104e 0x16c35345918ed2 0xcec19a8bde8b8b 0x21be65889de904f) (w 0x1da462bc68f0d35 0x154c2ab86a29957 0x32ce6118b769963 0x204a650c0831941)) (q (w 0xaac0cf819d01e2 0x1642e24cb985ca 0x32fe2a985028b8b 0x333611e87cd18c5) (w 0x326a667c66b12a9 0x118c1e34cd18a5e 0x3356347869899a7 0x32e264ac2ab1929)))) (q (q (q (w 0x328c4d74cb998ca 0x14d434f4ca3938e 0x3d42c94cd78a62 0xf9449e45938bf2) (w 0x1e6c1f183db0306 0x50c4034cd9871a 0x14d462e4cdb829a 0x337e30c811a99bb)) (q (w 0x33863f087e513b5 0x51c41288910ca1 0x141c30f8c230236 0x319a283c0f10bee) (w 0x3c42fb8cdd192a 0x218466d83ca9123 0x336e6498369070e 0x66a671cce11931))) (q (q (w 0x1412672c3cb05c6 0x1dec50c4ce78d2e 0x337422a8a5699d3 0x3c408284951122) (w 0x11562fb819d033e 0x22463be868f0b89 0x115266ec48f12a9 0x16443b48673197e)) (q (w 0x1156671826105ca 0x1f843ee866b12a1 0x1e6c1c683e3088e 0x1f2c2508463195e) (w 0x12543bc8c8d0836 0x1f2e2ca85b4888f 0x111c50c8caf8ef6 0x30cc02d880b0992))))) (q (q (q (q (w 0x41409f8615031e 0x32b452b444781e2 0x20ac66f8513195b 0x111c6328cb90022) (w 0x3c415582a1072e 0x984172819d033e 0x32e6335893a888f 0x115433f8571088d)) (q (w 0x111e67182610b22 0x111c29685070cfd 0xb94155819d033e 0x338c1308591072e) (w 0x115665582cc888f 0x201c45788491936 0xba40cf80f11026 0x2fae3be8bea8a0f))) (q (q (w 0x335c647808f0a0d 0x9841ae8b590ed2 0x22a442382cc8a0f 0x1a7c34e8c9b0d1e) (w 0x141c0418ca105d2 0x1da42238c8f19ae 0x338c1ae82610b22 0x11946568856888f)) (q (w 0x20241d7841b0942 0x67c0a1814d020a 0xa8417282ab033a 0x32ca283c36306ba) (w 0x216c23284a1083e 0x22bc64d869b0dca 0xd8c1ae8813101e 0x1434662484799ae)))) (q (q (q (w 0x22b444088990c46 0xb140868c9b1152 0x3284174819f0d3e 0x2d640a188470106) (w 0xfec2838c8f19ae 0xe5c0c784470776 0x98424a85910ed2 0x1f844c3444799c6)) (q (w 0x27f2286c98f0a0f 0x220650288478fc2 0x140a223c50d088e 0x1b846544899811e) (w 0x1bd418b87c29953 0x165409c8c0c995b 0x244c34e8cbf8ef6 0x3316148829712d6))) (q (q (w 0xbec636886d0879 0x21b61b48cdb10c2 0x21c421e8ce70f85 0xf1c0a680110e76) (w 0xbdc19b8835187a 0x19e4665878110da 0x1ed41ad839704be 0x18846528769198a)) (q (w 0xb7c17283150c2a 0x15e406d443d8556 0x1edc349874290db 0x21c658a87c28f6f) (w 0x140a58ac38d18c1 0x322442c8c618ae2 0x207443280a110da 0x2094415805b00ae)))))) (q (q (q (q (q (w 0x67c078811b1846 0x18741cb843d033a 0x32943b48cc50c2e 0xb9418a86150c42) (w 0x32bc50840578556 0x202c2b884c910b2 0x308c412805b0a06 0x67c08280f10236)) (q (w 0xaac02b8261033a 0x185c30e839705ca 0x18846528769198a 0x3c461140578c2a) (w 0x10f62a8867e8143 0x1a7a2a8c04b0981 0x119c0b2481d8f7e 0x21244278853074e))) (q (q (w 0x1a3c3df82cd0942 0x3284174869d0d3e 0x21b665480030106 0x21b4644c0a116ed) (w 0x18846628ca5072e 0x98464787690c2a 0x108423384a090db 0x9844368b58995f)) (q (w 0x32ce0a18cb290db 0x1a7c1e187bf0941 0x32cc0418ca105d2 0xd8c647886d16b2) (w 0x33141cb826106ba 0x18543108ca50ed2 0x21b62c8844700ae 0x32ce66283971911)))) (q (q (q (w 0xb341b4884b10c5 0x1a7c19a868f0632 0x20c65082e90d3a 0x2f406d48639966) (w 0x219c1d3857302ca 0x1a3c1668849109e 0x308c0178ca10d3a 0xd7c174819f01e2)) (q (w 0x33141cb88630112 0x332c6478b591952 0x20ec0e1402f86b6 0x324c1b4840910c2) (w 0xf0c39b83190f7e 0x1a7434f83350782 0x32240418ca105d2 0x2f60a181491952))) (q (q (w 0x328406dc5790a09 0x2f4044819f0142 0x185c1cb8c8f16b2 0x18543108cc5194a) (w 0x1bd45778cac817b 0x27c26680388387 0xda44308819100e 0x50c0a682e9066a)) (q (w 0x141240cc1950322 0x31dc3a187c30d22 0x33941e48593032e 0xda43d5838710be) (w 0x70c40c88351926 0x2f4124825f0cf2 0x32a4436802f0f02 0x18846528cc500ae))))) (q (q (q (q (w 0x1854223861d0c2e 0xf8a017c7690b22 0x1ca43cd838d0fb2 0xaf416286db1376) (w 0x134c17486a10a7e 0x2214013803309d2 0x223c09f805b0142 0x19e42b8819d033e)) (q (w 0x23c28285010ade 0x1dec09c87cb0992 0x185c3108a0d124e 0x28ec1ad83970c3a) (w 0xbc51f89ed12ee 0x9b463e40578c2a 0x2d1a05ec59508ae 0x1f84521419780f2))) (q (q (w 0x15e0178a3f00ae 0x15d42808ca1099d 0x16542ed84d7011e 0x4fc5ac4447941a) (w 0xac464788128b23 0x6740cf8ca101e2 0x21fc0478501108a 0x16442ed844709ae)) (q (w 0x27b44bb83970f36 0xba2158ca0d0b2a 0x67c16285938066 0x203c3cb80831472) (w 0x25dc09f8143088e 0x203a223c19713da 0x327c0ce83890106 0x217442d887f088e)))) (q (q (q (w 0x65c4f689771476 0x252431c80bc888f 0x107c0a48a43124e 0xe1c2508c9f0842) (w 0x26ec3c0844708ca 0xd741308a0d0562 0x18fc1b388dd06c6 0x2f6130867d0d02)) (q (w 0x64011801f1141 0x274c3f78a3e8563 0xbe0178057017a 0x11d202bc3191979) (w 0x15c433f40bd8426 0x214c43980bd088f 0x128c2008c2f106e 0x1c3440040bd894a))) (q (q (w 0x1c343ee46918fba 0x20ee19e8b8c9033 0x10c45ac84a3017a 0x32fc34c40bd894a) (w 0x2f43728a111256 0x187430b86210f7e 0x2f625286150ed2 0xc741738c8f08a9)) (q (w 0x21d4429884d054a 0x100423a8c2f10e6 0xbb222ac4a3094a 0x2f2422c2ab0106) (w 0x41c62040bd994a 0x216c435880f087e 0x23c176443f901a 0x319421f82a5109b))))))))) (q (q (q (q (q (q (q (q (w 0x128c2008c2f08aa 0x323221fc845094a 0x32a43bc82a116f2 0x2f7a22ac18f14ae) (w 0x20ec251485f8efa 0x20ec652843e9077 0x1da41cb80bd08aa 0x312c252841b092a)) (q (w 0x28205ec02f0946 0xbac0ce819f00b2 0x3294047843f985e 0xe5c3108455908a) (w 0x21863bc8ce89077 0xbb2431c79b1629 0x115c09c8c8d0542 0x21844ef89cd1236))) (q (q (w 0x20ee41d8ce290d7 0x21b622789911665 0x2f605e802f1075 0x67c17681051991) (w 0x23c65f85049077 0x98459b89cd110b 0x165409c85b49473 0x14142648cc3162b)) (q (w 0x2d1e33585da9667 0x4143cb819b027e 0xb142ca85b51252 0x2ccc63189211222) (w 0x140c26b85050992 0x19e451c808f05d6 0xbc30a82550492 0x66c08282029667)))) (q (q (q (w 0x175c2e8813f044a 0x24844a185f3089a 0x2ccc3a2874b0ef6 0x28e4047850309ae) (w 0x8f430a8671031e 0x2f433c824904aa 0x28e66098c8c817b 0x30d22a8c2990aa1)) (q (w 0x329433e8c2b0426 0x23c251819d185e 0x20ee0c7883a9667 0x206c300809d03d1) (w 0x15e440488130a26 0x3c415285750ae2 0xbac340867d00b2 0x6740cf884505da))) (q (q (w 0x2764629481b811e 0x11561cb845497bf 0x132428084d710a9 0x41409f863f0f96) (w 0x23c0cf819d0cfa 0x175242ac0bd0b2a 0x18fc1db87550ec2 0x19f4082813f0542)) (q (w 0x106c0cf819d05da 0x28442f9808f1036 0x115442a896b13c2 0x2f40178671031e) (w 0x215662a819c88ab 0x19f431f808f0be6 0x11543a2874b0ef6 0x115605e8671031e))))) (q (q (q (q (w 0x1c5424887a70fb9 0x2c7463487c50f26 0x4e43bd8a390836 0x27344ed893d10d6) (w 0x924047818f166e 0x21ae11e825504c2 0x30dc3d68c770f89 0x220c444886710a6)) (q (w 0x1404282857109d2 0xb0c63886970de6 0x9543c082c5057e 0xbac617824904c2) (w 0x31fc04782ed054a 0xdcc46747ad8ed2 0x30fc66c88899386 0xe5c3d68c630f9a))) (q (q (w 0x97c1248261047a 0x1f3604782eb057a 0x32943e6826119c5 0x1da405e845510d6) (w 0x10cc2524455805e 0x21ae23684a28f9b 0xcf442b883302c9 0x30bc2518cc11856)) (q (w 0x3c4175805918fe 0x20ea0b2c19d033e 0x27243bd8c810836 0x59663f8165139a) (w 0x84c63384a31391 0x3c415281650c86 0x30bc0ce819f05da 0x31fc33e854d108a)))) (q (q (q (w 0x23c3b48681198e 0x206a0b2c0bd005e 0x10fc20d8b3313ae 0x21840478ca51076) (w 0x30bc05e839702ca 0x250a0b2c02f108a 0x1b9434c48338ef6 0xafc61a4b338dc2)) (q (w 0x109c289885b0c86 0x304e1758c2f18fe 0x106c20285fd194d 0x1da440d851310ae) (w 0x1a042ba867d0a9a 0x204c17682a5020a 0x1640cf80f11012 0x329404782eb033a))) (q (q (w 0x32d2202cc2f108a 0x202c34a84050a22 0x1e0416282bf09d2 0x1bec4038883186a) (w 0x1534409880f1826 0x200c45487690cfa 0x67402c819f01e2 0x21146178ca505d6)) (q (w 0xbb415286810aea 0x26fc2894405811e 0x101432181491582 0x204c4078c1310c2) (w 0x4fc02c80f1054a 0x67c17682eb087e 0x23c6528575033a 0x1a0433e854d02ca)))))) (q (q (q (q (q (w 0xbc1cb8c2f108a 0x18f20b2c0bd0ed2 0x1afa202c5b30a7a 0x14f4026443f8e1a) (w 0x2f7c03a82a10a23 0x7d417582e7114e 0x1a4063860b03e2 0x336411c8235057a)) (q (w 0x24f46188183091e 0x1eb443741f198d2 0x8f41cb81f1135e 0x23444e48b370492) (w 0xc420f8c25f04c2 0x17f61b8836d173e 0x115405e802f03e1 0x20cc58741f182ca))) (q (q (w 0x30fc22688891872 0x97c1248c63199a 0x115465287ac88ab 0x7c40b280bd072e) (w 0x5941308ce3005e 0x8cc0fa80e8817b 0x30c00f86690b02 0x160407441658302)) (q (w 0x13ac2b641f1818e 0x19a406385810e1e 0x1a5615e83e288ab 0xbac4dd874d027e) (w 0x118c615883b033a 0x129420d8793011e 0x274c01782610946 0x22b437c402f817a)))) (q (q (q (w 0x1fbc017470f9116 0xbe36a80bd147e 0x220c15e8cb7100d 0x1a8438684e90d7e) (w 0x1ea43e240bd89ae 0x129464d861909d3 0x204c20d88af0a26 0xa841558c8d0142)) (q (w 0x287c34786990d3a 0x16c2a58575017a 0x1d4c3ae85010a0a 0x1dec2d785b10992) (w 0x27944b78a25072e 0x1b444e787691442 0x67c50480f1020a 0x63c2f8808f033a))) (q (q (w 0x2f60178a1d0ce2 0x19f41ae8363110d 0x2b9464647ad8da2 0x248c4438139067a) (w 0x128c3e6841b0862 0x216a3d6c7ad094a 0x323240dc35d06c6 0x1ada419c13908ae)) (q (w 0x1eb2388c71105a2 0x19f44b78397031e 0x1eb63bd86d1139e 0x28943d687e11451) (w 0xbc50e80bd0c2a 0x289205ec02f1412 0xbc05e87ad8fde 0x20ee3f789ce817b))))) (q (q (q (q (w 0xbc51280bd04c2 0x23c3398504805f 0x25c06980e6817b 0x239c13681dd0036) (w 0xc0c19085150a32 0x134c2b7857905fe 0x12c28282070572 0x63c51c8c8d17fa)) (q (w 0x1dec0478b150992 0x185431089310272 0x21be0178a17144e 0x19ac0c1826d17b1) (w 0x239c41b8caf12a6 0xccc4c5836706c6 0x111c5008a53091a 0x18744e289dd017a))) (q (q (w 0x1dec58a84c90c2e 0x289c30a86211262 0x106c58d84a5142e 0x2634310893110de) (w 0x2f601789dd14aa 0x2caa437ccc1106d 0x220e5fe80ed17e2 0x27bc05486ff0661)) (q (w 0x31406388830622 0x8d41f182390396 0x254c0c1848f04da 0x15d443785f50c86) (w 0x294c4c5898d031e 0x1db452d8a0114aa 0xe34513879b1482 0xd8c1ae835b0c7e)))) (q (q (q (w 0x15bc017836711ce 0x1bcc3e448838a9a 0x21ba443c4330eda 0x10cc44384e989d2) (w 0x1a042a688831262 0x294c4c5835d06c6 0x2714520876d1402 0x21d423a4883805e)) (q (w 0x1bfc1b88c74910f 0x280c4f783110146 0x30c06280c70396 0x9b42fa8239046a) (w 0x2a1c6188183091e 0x2954529898d12a6 0x222631f8a271402 0x1084218886b106d))) (q (q (w 0x2804529898b094a 0x1a042a688890c86 0x1f344984889938a 0x15d42bc88e71112) (w 0xbc52d88830d02 0xd8c2ba84e88f9b 0x2804529898b06ba 0x1a042a6841b0eda)) (q (w 0x29043e6841b094a 0x277405e867d005e 0x23c28240bd805e 0x285c442893089d3) (w 0x1f3630a86210ce6 0x3b2441c76d0f89 0x18dc0b28bfd1656 0x1dec09c8a39191a))))))) (q (q (q (q (q (q (w 0x24c450b888584da 0x254c441841b0866 0x21bc2fa87a90c86 0x1a042b7854d0aea) (w 0xd9c1ae836311ce 0x2954529898b06b6 0x63c3b68a5b1402 0x290451389dd0f9a)) (q (w 0x11a42514883805e 0x1dec2fe88849113 0x17d43218953142e 0x10c4498888910de) (w 0x1294473841b0866 0x15bc2a685750af2 0x26343e688830d02 0x280452a8a531316))) (q (q (w 0x29043b68a5b144e 0x2f41dd83fb13ba 0x12822fec02f031e 0x216a3e6c42108ca) (w 0x206c44484a50862 0x19fc2b8888b0f9a 0x294c4c5861d0c2e 0x27742fe867d1402)) (q (w 0x1f7205ec0bd005e 0x1b4c05e45fd8eae 0x176a05ec02f1482 0x1f8452f486f8b2a) (w 0x221641180c09107 0xbc52d80bd1105 0x28e63c28c26817b 0x1134141863718f9)))) (q (q (q (w 0x2cae3f78a5a961f 0x140205ec0bd005e 0x1a3c34e4bf1899a 0x113409c8c9c9827) (w 0x15543534c2b8ef6 0x1e1434786c7184e 0x6c0694c27858a 0x31f45878c86986b)) (q (w 0x3a261bc44d0b2a 0x31c2c0851d0146 0x30dc587862b02ca 0x29544c6859518fa) (w 0x285c1b98c31089a 0x24c44ee895311ce 0x954130824904be 0x289c52d80bd047a))) (q (q (w 0x14f4269402f805e 0x5962d885b3017b 0x392587c015024e 0x31c2c0863d04da) (w 0x177c42a4c378a3e 0xba42ac78d0b2a 0x642694c3f8fce 0x16c42d9853d1883)) (q (w 0x188421987c49897 0x31560a4819c98a7 0x177c2d686150cf9 0x19ac4a14c638b2a) (w 0x319e26b880a98cb 0x31c62ca85df0b61 0x2f7a05ec5b3017a 0x3122331c6630cd2))))) (q (q (q (q (w 0x1b1c34786698f0a 0x31d60c18a969893 0x30fc04788551429 0x4ec5784855805e) (w 0x2ebc0c288b70aa2 0xfa458086d918c6 0x177c58789c3071a 0x1e343ba8a150b2a)) (q (w 0x30fc01788550c7e 0x19ac62a89509603 0x215461f8b01011e 0x2c062b187dc90ab) (w 0x19f25d7c5770d01 0xa641d84c638c42 0x1d6c1da43b1853a 0x4fc26b85da9903))) (q (q (w 0x31c2ad80e4990f 0x2f7c2e880a30082 0x14f4315866309a6 0x177c09c85b318e2) (w 0x27343c687750b2a 0x8f459b893d11a2 0x198e12f824904c2 0x2f7e09c813b0049)) (q (w 0x215401787eb0cc5 0xedc5fe81fe805f 0x8c00f88b68cc7 0x49c261485594a2) (w 0x32363d487c09913 0xb5a5efc12717bd 0x323e35d86b506a2 0xb9a608cc110765)))) (q (q (q (w 0xf1264dc2a1058a 0x16742624c9f827e 0x328605582088b3b 0xbe0178c3f1449) (w 0x30fe1b680c501d1 0x329e09c8b1b0765 0x32b65fe8761076d 0x1f72659c1491289)) (q (w 0x22c06d4cb58926 0x13fc2a9867e81b7 0xd844354cbd8ae2 0x209e41384a290d7) (w 0x1db426586f30d31 0x331607981c4997f 0x22b2664ccb10cfd 0xb241e34ccb90fa))) (q (q (w 0xf2a666c78508d2 0x203c60e8cd98596 0x1a8a66dc85b10ae 0x332466fc54f0a96) (w 0x3396459870a9993 0x339e25d84b909fd 0x33a6075803b01d1 0x1a9a675c6490cfd)) (q (w 0x1742272c4e50596 0x1e142724ced8cc2 0x336e3c28cda89cb 0x1ada677c7390f89) (w 0x2b6e3c486b515b6 0x13d2678c42d0f85 0x3f40ee4cf38ac6 0x33de2bc867e99eb)))))) (q (q (q (q (q (w 0x1dcc2d94cf984be 0x33f631f85c299f7 0x17525eac79917a9 0x24c0df4cff82ee) (w 0x340e2b084f49a03 0xae2682c34b06f1 0x1840df4d078096 0x12c41d74d098372)) (q (w 0x342e020804b037e 0xed4686cb2d0571 0x344605480ec9a1f 0xeca689c5970b69) (w 0x2e8c5314d158ef6 0x1ad40d186b69747 0x93c323867e8347 0x4a404981b49a2f))) (q (q (w 0x3141a280e29a33 0x2f6a68ec2d71a37 0x16542eb4bdb86aa 0x348615e8bec9a3f) (w 0x2fcc59a4d2387b6 0xb6a692c38d0f1e 0x53c4094d2780da 0x223c2898bfb028a)) (q (w 0x341e5968d069a53 0x34ae13c8c1b0969 0x347a696c5dd1565 0x8941004d1f830a) (w 0x190433e421f843e 0x15c2524d2f8c2e 0xa541e34d318862 0x12ec59d4d338526)))) (q (q (q (w 0x34d63bf8b3b897a 0x34de1c087810791 0x278269cc7fb13f9 0x3f42ea8d3b8bbe) (w 0x34f63c6860d0c1e 0x34fe2d680490b61 0x34ec4f08d418ee6 0x182c3078d3d096e)) (q (w 0xecc1c885509a77 0x73449f4d3d875e 0x5443e94d43923a 0x351e69e85b49a8b) (w 0x2cee4f287871675 0x12da69ccd3913d1 0x16c46a080fb81f6 0x182c30785eb0ee6))) (q (q (w 0x26c459d88f913c2 0x4c407d4b3b9a76 0x34ee3f789fc81f7 0x12e425d86d509fd) (w 0x352e2f48a829a93 0x350e127825b1a85 0x182c30780fb0b61 0x353e3f689fc9a9b)) (q (w 0x10c442980d71109 0x32bc41a819d042a 0x258c28584a30942 0x91c235800b13ea) (w 0x12ec53f40d78292 0x11a45474885897a 0x330469884a10ca2 0x247431084330cfa))))) (q (q (q (q (w 0x34d406b893f039a 0x143c4fa89630a16 0x35e6a187670382 0x24fc328c46b1a6d) (w 0x265c2ea813f02e2 0x17846a68a830e8a 0x183e305860d0c1e 0x11a406cc0d9102d)) (q (w 0x330469884a1094a 0x1884219868103d2 0x221449f81cd123a 0x35c47c860f13ca) (w 0x353c4f48d4313c2 0x34ec4e488810ece 0x258c59d8a010f02 0x26c4284800713ea))) (q (q (w 0x36425240d78382 0x10cc34081e91a62 0x27d44b1862104b6 0x206206cc509000e) (w 0x1c2c35589f10f22 0x12fc28584bb13fa 0x34c4307c85d1176 0x11a423189f512c6)) (q (w 0x1aae3c0876708ca 0x13444fe85870a8d 0x31c37880190c6e 0x126446987c90146) (w 0x1d9c4fb86ab04c6 0x1aae231826b0472 0xd9418880c511a5 0x183c4fb89670626)))) (q (q (q (w 0x1aac33a87bb094a 0x9ac0e48239096e 0x1e9c06c891d0396 0xefc1e1863f0e86) (w 0x1d9c2e485c3027e 0x27d44b184bd0976 0x118c3c081c1097e 0x183a06cc46508d2)) (q (w 0x183e4fa896306ca 0x3664f080d91101 0x2b82355c6d10d39 0x96c33a8057066a) (w 0x128424f83a30f56 0xe042168af30e86 0x1c4fa8963097a 0x3522003c4bf001e))) (q (q (w 0x161c00c400f8cee 0x28c07180ed018e 0xd9c4fe88d30126 0x12dc135835b13ee) (w 0x1284219891d0392 0x28142e1800f0946 0x12f425d80d9108e 0x27244d8878101ae)) (q (w 0x3c442893e801f 0x19f2007c9b10f02 0x214c210841f0c46 0xd9c0608823112a) (w 0x128c10b83170672 0x27d44b1850b0942 0x70428785090016 0x3102005c24f08d6)))))))) (q (q (q (q (q (q (q (w 0x2f34400871309a2 0x105c20989970fba 0x3f467a842d096e 0x17844238a75140a) (w 0x1e4c3ce89f70b2a 0x24fc127846b0942 0x18fc4f089c913d2 0x27244f4893f0016)) (q (w 0x16542f08a768183 0x3044f289e101b3 0x26c44f4800f13ca 0x1b54280400f81ae) (w 0x12da19cc0750183 0x3a20bc0230032 0x6d2007c9fd0fda 0x15e446982870672))) (q (q (w 0xfc425c84bb1a92 0x103c22681da8673 0x27b43b486aa8a13 0x12e428483af0542) (w 0x14261f880fb097e 0x6e42f4833913d1 0x1ccc20781d904ea 0x142407e81010766)) (q (w 0x3ee07d877b07e2 0x40625c84bb0181 0x1aaa0ecc7970bad 0x1dac25f84b90552) (w 0x3ec4cb89ed0a13 0x3e00780d713c2 0x40206bc7170d7d 0x32944f640fb811e)))) (q (q (q (w 0x3c287c8f90a17 0x1ddc31c87ce801f 0x12fc25c8af48d57 0x12f425d8ae68e67) (w 0x1e342ef85d48f77 0x20661fa83b2902f 0x16ca44ac7e713f9 0x16c24fac5b10a7a)) (q (w 0x2c444694405880a 0x98c4694a778126 0x280253bc09314ee 0x299a007c00f112a) (w 0x199c40b4a7f89d6 0x2b86127867c951f 0x206257ac3670945 0x1bc2ea48198eea))) (q (q (w 0x93c2514b3b8ba2 0x177c59d4ca588d6 0x176a6a1c78d0b2a 0x1e9c3a14d498302) (w 0x2dbe1c08b6e9a9b 0x3ac19284131519 0x9cc06180e50472 0x15bc2bc807511a6)) (q (w 0x259c25d8ce70a02 0x18fc36a84b913ee 0x1eec2e1893f027e 0x12ec69a88f9110a) (w 0xe8a546c781097a 0x2a340074d358856 0x2a364d888951402 0x35463c0873b0791))))) (q (q (q (q (w 0x29e26a9c4ed0bb5 0x16542f08777025a 0x6dc25981ba94f3 0x12cc00589c88967) (w 0x18fc30681d7025a 0x175c49f8a7500ca 0x6c2ca80d90bc2 0x143c4f0879302ea)) (q (w 0x26c40078a8d13ca 0x185411e867c8017 0x3ee07d88f8801f 0x2e0058d4f13d1) (w 0x12820ebc4391239 0x402259c46b048e 0x302c49f450f811a 0x7c20b4a8d9392))) (q (q (w 0xcbc382441793ee 0x194c3d886128e0b 0x18cc138868a8c27 0x355e2cd8b3a9aab) (w 0x1cca6acc121096d 0x118c11a47338ee2 0x35660988d589ab7 0x161c6aec0ab01d9)) (q (w 0x358612d84a09abf 0x358e23184831392 0x35960ba816b096d 0x2802003c0071391) (w 0x35a644a8d678a12 0x27a42318483000d 0x142c4d887811a9e 0x1e44a8a010ece)))) (q (q (q (w 0x27226b4cd6913d9 0x5c41f8893f15c2 0x353c4f481b7037e 0x134a6b5c50b11f2) (w 0x2f344fa8d6b0082 0x279411e85e10b2a 0x12f425d85c30cfa 0x28043c08d4f13d2)) (q (w 0x23e409989b1112a 0xf126b5c77b0a16 0x24fc4e4846b05c2 0x5c41f8869d0202) (w 0x6dc0df86cf027e 0x12e44f684d30082 0x22545008767097e 0x16544fa8bcd1362))) (q (q (w 0x142c47c81330ef6 0xa1c546891c9adb 0x23e44d8827d04e6 0x15e44694a8d8a16) (w 0x35b411e8681151a 0x183a6b6cd4f13d2 0x12943d384690786 0x10cc3e28d630942)) (q (w 0x234c48e89c9084e 0x8f4546826b04ea 0x24fc3dd850b11f2 0x1d9c6a789e9110a) (w 0x26c444a8a010f02 0x12dc2cc88148c1f 0x120c02f89c914ee 0x183c11a8233036e)))))) (q (q (q (q (q (w 0x22143dd893f027e 0x27a40058d6d13ca 0x142c47c81331a9e 0x28043c08d6b0c7e) (w 0x234a6b1c9b1112a 0x2804061850f8a1e 0x2942874d6d912a 0x12dc53b82b3009a)) (q (w 0x272418888151ada 0x8cc19c84910912 0x183c49f813f046a 0x169c4f288850f76) (w 0x18fc6b185e10b42 0x35a44cb81331ad6 0x27a400589f712ce 0x23e44d887811a9e))) (q (q (w 0x211c50286150a16 0x19f219cc8951402 0x1686121850f8c8e 0x278253bc4f50ba1) (w 0x1b5450043398672 0x128a6b6c8951ad3 0xb9449f813f1ab6 0x19dc30788850f76)) (q (w 0x272467389e50202 0x18fc6b18d3b0bc2 0x142c47c800b1ad6 0x27a44d887810d3a) (w 0x27b425c84bf1a9e 0x2254500876713c2 0x19e417284a48c1f 0x353c4f48ce70202)))) (q (q (q (w 0x11344e488951402 0x1efc1bf891d076e 0xa8430787b70c42 0x12e425e869d0d32) (w 0x1d9c4d88781097e 0x22545008d4f13d2 0x1dec28588f90266 0x28146b689e113da)) (q (w 0x4b40eb8a0685cb 0x1d9c28588f9020a 0x26c4172899713c2 0x75e44a8a01140a) (w 0x11ac07683731391 0x3646b2893f008a 0x4fc1e487bb13ca 0x15e44698a8d036e))) (q (q (w 0x13fc4fe80750ade 0x12e425d85af0202 0x278419c850b11f2 0x1e046a789e90702) (w 0x28144d882e5132e 0x4060eb88951402 0x18fc54680070469 0x170c469893f027e)) (q (w 0x27942bc88850f76 0x12ec08085e119ce 0x142c47c800b097a 0x1e04172899713c2) (w 0x353c4f48a051362 0x211c6b688951402 0x4cc2f08ab2800f 0x4062cd85d48017))))) (q (q (q (q (w 0x13ca0ebc33f0e15 0x18fc323893f0e1a 0x27c42e180070f32 0x1dfc4fe84bd0976) (w 0xaf454a893e85cb 0x17245f58647027e 0x1c25e84bb0b86 0xb9617286c30efe)) (q (w 0x27f417287e71401 0x359c4cb42e593da 0xb9419cc3e707de 0x1a172c9ed000e) (w 0x18dc48e43398672 0x8f4502841718c6 0x16bc0dc87770c0a 0x158431f83390b66))) (q (q (w 0x5dc2ca85d50bae 0x27942f080070f36 0x16b220bc9ed05ca 0x1943a681bd001e) (w 0x18fc20b8d591742 0x17842ca85d50bae 0xce400381770f36 0x27844f682e513ca)) (q (w 0x1ccc4f642e59a72 0xb946b443398d82 0x27b41728d66882f 0x18bc3bb85ac89e7) (w 0x4cc3bd83b48a17 0x183c150869c8c1f 0xe341f3841713c2 0x28043b484f3132e)))) (q (q (q (w 0x12fc25c89ed05ca 0x1240dd42e5800e 0xfbc1fb44178082 0x1b444d944bf8f1e) (w 0x27244cb8a01085a 0x12e41f583e707de 0xce41fb44b9800e 0x1c2848a010f1e)) (q (w 0x341c30743398972 0x265c1c681330ef6 0x12e417280070672 0xce63cd8b8085cb) (w 0x278444082e513d9 0x12e642582cc85cb 0x1a8a15ac3290569 0x1e545af44f38d92))) (q (q (w 0x1e5424783e28a13 0x3ee17280fa8d33 0x228a399ca6d0795 0x284c00f80190046) (w 0x1efe2448bb88f77 0xdb41888b031636 0x4bc451484786e2 0x13c42ce4881823e)) (q (w 0x16763cb85d30baa 0x221608e81291145 0x225631980ab0401 0x1cd2469c7910d69) (w 0x247635b86b90f2e 0x19fa4d8c79915ed 0x231a4e4c503032a 0x2b7a4f6c263049e))))))) (q (q (q (q (q (w 0x1cac1e449f184c2 0x8c47d472b8e62 0x1cc64848019003e 0x2a362cc81271029) (w 0xf22559c0f91689 0x102c1884adf94da 0x24bc31c8a1495ef 0x6442a4b45821e)) (q (w 0x18dc315885594a2 0x278e4f183a296bf 0x166e3c9859b19d9 0x19fa5c0c16d1575) (w 0x2cb25d0c579049a 0x17b40dc4bb9825e 0x5dc2f185d299cf 0x31660af8c5899db))) (q (q (w 0x1c72683c85b101e 0x172238ec3570ad6 0x34e60af83cb00ba 0x2df269dc7e7130d) (w 0x353e3b78291052a 0xe343bd844b07b5 0x1e644c0828f07ca 0x112e26b848087cb)) (q (w 0x2d226acc6d312ed 0x13743534b49811e 0x356e14b82930f06 0x175a6b1c5eb178d) (w 0x9040cc4d6582ee 0x4fc0bf895f126a 0xf7e3ca83df1776 0x10cc6b3c2410941)))) (q (q (q (w 0x257c23189351ad3 0x1b45608ab5152e 0x4e4477891307be 0xf7e1c681050266) (w 0x2cb45f38ac717e5 0xe344c0828f07be 0x343a1efc77b0f2a 0xe341ef889b024e)) (q (w 0x224c38543df8ef6 0x2fce41788ee9127 0x1b041ef8d6b87ce 0x96c63143df92d6) (w 0x18fc3f689731adb 0x329c18889131712 0x1ab41f282d112be 0x2b1c36e86db07b6))) (q (q (w 0xe344c0828f165a 0x4ec00987951a76 0x35ac4b5877b07be 0x226a1efc50d0d82) (w 0x25ea1f2c11f025e 0x12341ed82d11ab6 0x5dc4b789770da2 0x34ec4c58bdd11de)) (q (w 0x171a356c795071a 0x226e3bf87dd0c7e 0x1ab44bb86d1105d 0x25aa356cd3b1316) (w 0x35ac3564b898ef6 0x1ab669d898b0daa 0x263a6b5c13312d5 0x106c21983b30ef2))))) (q (q (q (q (w 0x9f44af89130942 0x2322489c23d050e 0x35ac0da8913011a 0x1d41c683e108c6) (w 0x3564148829305d2 0x25ca489c79507ce 0x1ca43f6856f1a2e 0x261c6ad897b0e1a)) (q (w 0x2e2464e4d6f86b6 0x1bc46b7895f0882 0xf944b787690d36 0x5cc0bb8977126a) (w 0x2604147891302de 0x1ab41ef82970522 0x356469d898b185e 0x67a147cd5917e6))) (q (q (w 0x1d841da40898112 0xf963658d5a87bf 0x1ab63ee87590bb5 0x18fc2de8d4d0fb9) (w 0x256c3c08297052a 0x34ec4c58767051e 0x1f0a2dec507131e 0x1a7445687390df2)) (q (w 0x13f430b888b0b86 0x19f42b8857509f6 0x125c38685bd0cfe 0x30bc4c3897b0936) (w 0xa4436a83e51922 0x25fc4b182ef052e 0x34cc23182950796 0x1e04283898f0ece)))) (q (q (w 0x256c69d898b0526 0xf944bd4297851e 0x34ec4c582970f22 0xf963f68986852f) (w 0xbc14bc29712e6 0xf9647783e512e6 0x11ac49a80d912d5 0x34ec4c587811a66)) (w 0x25bc1f2828f12b6 0x297852e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(5,9003002018100078354585),(7,121506840191070),(8,14794586003383372529668),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(23,99512312578073),(43,563013731270139949),(68,17593863929873),(80,163423802475829896913564516356),(94,616567892009077700153914327172),(96,66525151657992),(104,113260906021007),(107,9076838540037729075366),(108,118211795476633),(109,468427692124086289),(125,991299),(128,9076798003793396162710),(178,9002984002601855647876),(203,30238717452295),(209,75264709141079201391853665),(215,9187586561773535666329),(225,37783211976012152197980196),(235,201218077605927),(236,8523368657784919343254),(248,72845418376549429549342860),(258,66497856896837421320347788),(271,67405731727066671241920652),(327,12282404899),(331,12147236899),(344,1053962173398220900),(346,98967120617604),(347,12081004709),(348,11544076420),(349,12080947332),(358,10847144912193109417990),(363,100067236438150),(364,126456052433063),(365,126455515504774),(366,1035927981531652230),(370,1253443),(382,14794766160564486242338),(388,9298023808193663434908),(412,8191327264458348617878),(453,14905230450026009223186),(463,32988905898004),(467,3318039),(471,846777897163456660),(472,1098981675520925859),(476,828761848849604741),(482,34088551759894),(486,6715326459403781218327),(487,1135012671898681500),(488,7674552683927042113669),(492,855785096552431766),(495,9002961468658854166676),(496,9076653869361651949718),(507,9187586561773334364313),(514,5111771402567281864138860839272596),(515,2150091414754444278743078294274066),(522,9076897086833086128283),(523,7969880750134456926341),(531,563013731270221853),(542,436900846203305999),(543,9076883578784056918182),(544,8633945525140149616802),(545,8633945525139679756445),(547,53332622827552),(548,9335106447525364908189),(549,109407715909654),(554,8892371093253319286929),(558,990910679572709445),(560,9002984003701568995476),(571,8633945526239057166495),(572,1053948428495978658),(576,51682885550102),(601,292766964819157017),(603,80273342496835),(604,14647174191377277050886),(607,1121523864859762841),(608,887298196832829572),(609,896305396087570564),(610,950348591616016516),(611,124804368744580),(615,1459221259950268420),(617,13691822212),(618,116561924366468),(626,3837386691974577709063),(628,57179973910553),(633,4464643551073793753158),(634,126457663250566),(635,126458200121478),(644,1126030763625996447),(645,9335065929974743187652),(646,1015843),(647,436899747228549151),(648,66800715437450194964250757),(649,15053020595190753755202),(651,923326993851793540),(654,932334193106534532),(657,986377388634980484),(659,119860593524899),(680,108312969494662),(712,10133700633),(713,468395253376811013),(717,120411020517574),(718,69823657410009289765077124),(720,436899747228540957),(727,990910679573102740),(731,9261364524272049627284),(738,4353900032388126400519),(741,436896997308620825),(745,999917878962077846),(748,4279914870218672021529),(766,1108016365452378302),(767,12953501750),(775,7859141737249454194841),(777,1013430877135978650),(806,122407650373614628820762655),(808,4464404830053617360918),(810,74357239914028594649227462),(817,604171565363310545109981020308),(820,468430992672604215),(840,5111786265102341291618104942002366),(842,9076653868811560337447),(844,824256599485046934),(853,9335178530960543547549),(854,74357719556396108056346774),(856,63475173286816934754680979),(892,1639370194458083372),(893,1639378441399271468),(896,138554573168812),(897,131957301805228),(898,1135039063399170189),(900,201218077802542),(901,201218077605934),(903,269902968788186869195566759980),(904,74357830281905344559374511),(910,131957436235919),(917,64325591425046),(920,981897982155882520),(921,4353854987592874115094),(922,117661570228358),(975,136901614051380),(977,562985690770677785),(982,14362878038),(987,2535593389368600766685292511248421),(989,119860996194508),(991,9224218816401206665373),(997,9003002018100078477460),(998,562985691509088288),(1001,53330676228118),(1002,83019637989401),(1025,14351864145614343290884),(1026,67102393472023290916814995),(1027,14499438098204019703812),(1028,14647012050793696116740),(1029,55530035380249),(1030,14352044302795457003554),(1031,14942159955973048942596),(1032,131951664209972),(1033,15089733908562725355524),(1034,7748447747163028619411),(1035,9187478466036428849302),(1036,9187325324955051303060),(1037,14905446628855839596578),(1038,309520072507491574996653285412),(1039,3318029),(1040,3350797),(1043,292185285143143903719556767776),(1044,3252501),(1046,3318037),(1047,6979608601),(1048,118477903297335521668382726),(1049,5132063721735692340133429731631256),(1050,30239858483222),(1051,2150158270771006118241827568320546),(1052,3350807),(1053,132505513148480),(1054,3318043),(1055,3350811),(1057,3350817),(1058,468429889805164549),(1059,596757827774519329196113895569),(1061,3252519),(1062,57177826164761),(1064,3350823),(1065,14499618255385133416482),(1066,131956026753228),(1067,14610298719827390726178),(1068,14352044320389790793794),(1069,14905446625006743552034),(1070,15089914065743839068194),(1071,4464607518978239930406),(1072,16443154556),(1073,7932969250889076744342),(1074,3285297),(1075,14499618272979467206722),(1076,14794766178158820032578),(1077,292759816450072593),(1078,869298644079460476),(1079,9076798001594171441302),(1080,37783211994028203464753212),(1083,129202415255684),(1085,3252549),(1086,3318085),(1088,954862637073735814),(1089,136355616096376),(1090,954849442934202502),(1091,14757679017633627095070),(1092,292764215570456608),(1093,14942340130748496445506),(1094,1801489334743490578),(1095,14610298737421724516418),(1096,4464580496830585036807),(1097,213862461325358),(1098,68009641239055374371422353),(1099,12433582936723997425730),(1100,57179973926937),(1101,619044377362102366685046128662),(1102,80273342496875),(1104,80273342496868),(1105,116558031536260),(1107,864771401797632064),(1112,1134987379439861884),(1115,131951194325124),(1118,963850593599782998),(1119,819735405523927094),(1120,1035908187637710950),(1125,657604719426961424),(1129,1071984270166999238),(1130,70730683699002957085638806),(1149,684627416702812184),(1162,4280131071041755062292),(1166,71939646596776409689276550),(1167,1121499673590669445),(1184,711649014467035166),(1202,1008886589873487968),(1204,810728206269186100),(1228,4280131071041755185205),(1240,75566866777478066511241399),(1241,468429891147628597),(1252,31435650401713008331137047),(1253,1134992872366907445),(1265,157908631861047199848010695431090132271108),(1267,19275956037725488262696618094615494662),(1269,9002839869819446263945),(1270,711647912471830561),(1271,1117012568181407864),(1272,711652310518341665),(1273,7268841412844082880644),(1274,9002984002601856114836),(1276,4353823450300854714399),(1277,1053966022829768839),(1279,76171587766038935874273428),(1281,1116972980930379896),(1283,522450545815232532),(1308,495453140528439351),(1328,292766964819157021),(1329,56631157776466),(1330,6383316631413488566420),(1331,972895731106570438),(1332,35667149065308140458000406),(1333,544759509646406076895413289100),(1334,51682885394454),(1335,238708374383042568),(1336,531458844581601302),(1337,391847256133115935),(1338,999917878962176150),(1339,609136020754362200886062203014),(1340,1139528917520195737),(1341,56826191963905616159858828),(1342,954847243776589854),(1343,1040450275608510671),(1344,4353927054535982620742),(1345,8117540287063797440665),(1346,8322482240),(1347,262472003637517751443241058334),(1348,7121159369465303056526),(1349,68010047062919197062496392),(1350,959366236768223379),(1351,9187446939739324276886),(1352,7969961812728524210206),(1353,7969804170244596858910),(1354,828762947891486870),(1355,828762948696793238),(1356,118476722705714804257079302),(1357,57429843203460139597349006),(1358,84122639171612),(1359,9113790554088039424148),(1360,55616454474037645878132872),(1361,116561186119852),(1362,67101249760377172994998414),(1363,544965795038658580),(1364,1085498914319466658),(1365,9002857885867424587923),(1366,9002970478057333629075),(1367,66499000599473590939918484),(1368,6641553032397376192564),(1369,8191075032088595030158),(1370,855785096552530070),(1371,4280113054991763529764),(1372,105007722922016),(1373,65287861030954679275782280),(1374,86321931657268),(1375,9335025395928627650708),(1376,106115154485398),(1377,1053947328648847525),(1378,9334881264245931221140),(1379,1053947328447479970),(1380,725165861937872926),(1381,68010047053911997807755400),(1382,828762948696850582),(1383,55528894283801),(1384,16711352344),(1385,968375087236669593),(1386,2039904),(1387,65288783381671362859958405),(1388,2040020),(1389,1121527164670107874),(1390,116557896753201),(1391,4353854987593344016406),(1392,436900847075991583),(1393,13540387581146570522690),(1394,90716689006630),(1395,391858252256043030),(1396,70728949673531531723030678),(1397,2150098843603384418178676142686212),(1398,522450545815232548),(1399,4538421519069932724260),(1400,1121496924677243028),(1401,531458844581601318),(1402,35738288914449),(1403,8633936517940425097378),(1404,468429890140897318),(1405,292763116058705949),(1406,55531914428469),(1407,100067437764742),(1408,9224480044422792798398),(1409,138000387637410),(1410,64383048328718116948459667),(1411,83015275585544),(1412,609123930094064865851774017544),(1413,67102393593621030745907350),(1414,17593863946257),(1415,9002984002601855918227),(1416,53332488224785),(1417,531479186016493606),(1418,73752592532275842887622813),(1419,57179302821913),(1420,1966185),(1421,8633927506343123763357),(1422,7084401004151520624668),(1423,16913473660),(1424,2039932),(1425,75566055071195379098968221),(1426,990912328638914717),(1427,12685090981),(1428,1035926876180766772),(1429,16644579448),(1430,9002839869819446468756),(1431,66497856775238581375606917),(1432,9002857884215941685285),(1433,522476387627212868),(1434,1121500773102297238),(1435,864776896871931929),(1436,436900847075696665),(1437,9076798002144061571207),(1438,391858252256043033),(1439,83019436843078),(1440,9224480053219691053215),(1441,1108016364915245215),(1442,9335133486707193880597),(1443,9076766473646993825942),(1444,53332152672281),(1445,17593863929861),(1446,1080949676032860181),(1447,531454996156563478),(1448,2072825),(1449,4353823453049633685526),(1450,531472589483565078),(1451,113260906135695),(1452,2147688470),(1453,16711581748),(1454,2039872),(1455,1080985420899664029),(1456,238708374114467845),(1457,55528894283784),(1458,66497856775239681491239059),(1459,1108016365116547231),(1460,62870636653085369849487502),(1461,563013731270230067),(1462,4612208486565724725268),(1463,562982942461566996),(1464,562985691106394132),(1465,72845455256526777146785932),(1466,562985691710398496),(1467,2147688468),(1468,9999482905),(1469,4353724365611360108575),(1470,4612208471721847963684),(1471,562985691106394148),(1472,65287861030954679141466247),(1473,35738154696721),(1474,53199193175658590463164552),(1475,9298023808193998979227),(1477,7084252354570109820981),(1478,57177826181145),(1479,16712114228),(1480,7674638247921580048417),(1481,35667370430758768689594390),(1482,67103020796438582157107354),(1483,62870636662092569238446216),(1484,963857191877664901),(1485,66497856833787026402869393),(1486,8818597636552047034530),(1487,1098981675722277045),(1488,53332622434321),(1489,35667149065321336745279526),(1490,65288783413198209519108231),(1491,604180027954741832651149353093),(1492,8818075149170712821798),(1493,609136019573626447386241278105),(1494,9076870067985174544455),(1495,436899746557460497),(1496,71937838568131166416920721),(1497,8523251547150365376687),(1498,35667149065317487313469462),(1499,56631157776406),(1500,73751264213560905472090245),(1501,869295895434641574),(1502,9076811516241478590614),(1503,7268539639779721756708),(1504,846777897163235461),(1505,138552693170293),(1506,131955757473863),(1507,7969952822025031950489),(1508,1022418282630906004),(1509,8781690634858913120422),(1510,968391031027835033),(1511,1071984270166999206),(1512,57179973910545),(1513,16107118697),(1514,8523224525002509566087),(1515,4353927054535982506022),(1516,67102393539577835217404049),(1517,9076874545743393079471),(1518,9076626847213997645974),(1519,959366236432547868),(1520,8523251547150365401238),(1521,1013428677844287638),(1522,963870386419851397),(1523,70728949673533180990472342),(1524,66497856797758229383905413),(1525,4464580496830585421862),(1526,56631627538470),(1527,100617461948569),(1528,468429891281420293),(1530,76473561115161943271424148),(1531,73752444949314401467441285),(1532,7121271975399778410646),(1533,982960057972650305141701001220),(1534,1351821),(1535,86869539627038),(1536,810733703222796349),(1537,16912425077),(1538,12080586869),(1539,98964167532596),(1540,138546787590249),(1541,562985691240456221),(1542,9003002017000365129797),(1543,7047444454062500708488),(1544,9002857885867424759941),(1545,4280113056093489889316),(1546,66497856883338167377436820),(1547,4612172464368527310884),(1548,2150190453584585897408795909439492),(1549,8633945523490613641361),(1550,119988322814686348131360772),(1551,7822234725107067043972),(1552,42041784868918972202018689185681146001),(1553,163423802475829895813851561988),(1554,144131132672245765),(1555,56631627472951),(1556,436899747496984607),(1557,959372835784401053),(1558,4353900032386247581734),(1559,6979715107),(1560,968373436358566035),(1561,1744450650320982405170890815881220),(1562,927837191354343567),(1563,41875570482603268438297033363745243272),(1564,968380035039142047),(1565,531458844581347347),(1566,531458844581371923),(1567,72845455265533977341075596),(1568,1053962173398220997),(1569,531470389923471382),(1570,67102393472023290447011975),(1571,13691822245),(1572,56631627399223),(1573,604185469375466340726452371604),(1574,73752592536779443454517405),(1575,73752592536779443454517381),(1576,1002751380351690879196421210116),(1577,4612235521360111607837),(1578,247715573772001288),(1579,4280131071041889673252),(1580,531472588476923911),(1581,552184128157874140629813043340),(1582,37480722203628425615786033),(1583,53199119357155448965939336),(1584,468427692862652424),(1585,563003286043754525),(1586,122609976639518),(1587,109408185516057),(1588,1004420927289032734),(1589,7932964743439010234398),(1590,138546250604604),(1591,117268165960611931365933084),(1592,9187577547977144311956),(1593,7121289990349184696480),(1594,968375087236792479),(1595,262462633466178950501803245598),(1596,9003002018649834405909),(1597,1613965),(1598,66498779337639292866658461),(1599,68727262240860),(1600,9261364504478491115668),(1601,563013731270230075),(1602,1126030763626258622),(1603,9076798001593969074199),(1604,64382642513860942950875268),(1605,8191322758108935544991),(1606,563013732344234075),(1607,74357498236005667501949062),(1608,6979608584),(1609,262462633281657466569179283472),(1610,4280131071041754800133),(1611,138554639351872),(1612,16912449600),(1613,743151120033439792),(1615,83017289097254),(1616,66498484090639526938181777),(1617,100063880151094),(1618,436884901674221599),(1619,4949487363611482252959311539224733),(1620,522476387627212836),(1621,4464598511778985189412),(1622,9002961470857877291149),(1623,562985691508899871),(1624,4353900032388126990415),(1625,7895918079571503816727),(1626,5071211539351523499314621378314398),(1627,468429889133936645),(1628,1004420926617862174),(1629,4353679326866038972454),(1630,468427692862636064),(1631,563007134804754509),(1632,563013731270271035),(1633,1736897),(1634,10404369013426366930965),(1635,37783211976012155083956301),(1636,35667149065323536439697440),(1637,2990405),(1638,463906499438460975),(1639,1135029716073283614),(1640,1639378441399312433),(1641,860252403705200678),(1642,4280131071041889673284),(1643,4280113054993441464356),(1644,4353895502396998729735),(1645,1182079702824601934319425318565267198053597188),(1646,1135012121739755550),(1647,4353900032388126875727),(1648,2072640),(1649,1015872),(1650,215511728767022),(1651,5030592243528567713122289458528404),(1652,7674638256168252850309),(1653,436893149621911583),(1654,8302034750497363517593),(1655,563013731270418492),(1656,4612235521360849805365),(1657,131407076188294),(1658,981886983952621719),(1659,53332622442513),(1660,53332622385169),(1661,9187451443338951557268),(1662,1004367593928802374),(1663,74357129233564152391721113),(1664,65288783381669163501232261),(1665,126458804101254),(1666,1080995314088116368),(1667,1315888260893574480071586109002096882510610436),(1668,7969822190145161560199),(1669,534849643689172273542670221445),(1670,73751264213560904935178372),(1671,9002839869819446263940),(1672,62870636653085369849487496),(1673,9003002020299101733012),(1674,7859159753297432559764),(1675,436896997979987999),(1676,55616491367525793297211525),(1677,52896666541324006669254792),(1678,450660652856521586483122995334),(1679,74356907868130567932797063),(1680,91816133959767),(1681,609123930094064865856539369559),(1682,9187334333803909259399),(1683,126455515504791),(1684,160630891364396463137371789455407859310596),(1685,4746561749540568281227065086435473),(1686,9003024538847128756372),(1687,563003285842878496),(1688,4612208486566060204064),(1690,4279937388216808874004),(1691,544969643463712790),(1692,4353823459646703550471),(1693,2039843),(1694,73751743860435318383739014),(1695,9003002018649834406021),(1696,9187469459386929922181),(1697,1121518367436087431),(1698,436896996973273113),(1699,4949452701291341524531943656554630),(1700,74357129229057803179778183),(1701,8302025742199402438809),(1703,68723839246371),(1704,554009278781251606),(1705,74357129229057803783684231),(1706,68010268680583500598075549),(1707,9076798003793396162695),(1708,860195),(1710,62871706577752443885592712),(1711,72845344589573134576918664),(1712,436884902144081949),(1713,9187437930889862357145),(1714,74356907868128918665355417),(1715,292768064666329117),(1716,562985691710218269),(1717,99516071190563),(1718,563003286044024861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733713,get4 s2733713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2340da82871191 0xf2c648813f00ea 0xfc43c082950526 0xa3c4ad829712be) (w 0x1b546b58d3b1316 0x20ba147cd3b1316 0xa3c149c8ef1ab2 0xa5e571870a851f)) (q (w 0xf9635b85630e69 0x3244617808d06d1 0xbbe17a82ef0daa 0x219417787eb1315) (w 0x257c21c81151056 0x63c6a783a50742 0x1dbc148800d000a 0xa4c14a828f12ae))) (q (q (w 0x36124850e800b 0x1c0a147c39307b5 0x16d2148c545065e 0x41422e42938eb2) (w 0xbbe2968622852b 0x2fd2002c0050a19 0xbd62ca87770bba 0xda61048c7b0b5d)) (q (w 0x1c12172c2e511f1 0x1dcc638445d8a8a 0x141e1f48d2489fb 0x2202286c595102d) (w 0x1dec00545bd8266 0x1c163bd8b148017 0x217a40bc6c317d5 0x1b0c448482f8d86)))) (q (q (q (w 0x68e3c581a290bf 0x347a432c595151d 0x1dec62748818f36 0x225614288949123) (w 0x2662456c78713f1 0x1ebc4ff48c98ee2 0x23e63618caa91df 0x21aa489c77b161d)) (q (w 0x1dec653486b8496 0x255e3978cee926b 0x351a4adc0491a15 0x1e0c5c9495f8ef6) (w 0x25ae3c38d3892c7 0x21c248ac7711229 0x1db466348718eda 0x70e18a81c292df))) (q (q (w 0x30da3dbc7bd0f6d 0x1e1c39947bd8a2a 0x1a463c886908e67 0x26604c80130135) (w 0x26e1bd82ff06f9 0xdee35c87510d79 0x244a1bec6c71471 0x1dac50346b98b32)) (q (w 0x244e1f8895a8d7b 0x70a4adc52d12dd 0xaa455341c38eda 0xaa43b8869c92df) (w 0x43462849738d1e 0x31ac4d74977800a 0x25fe361897292f7 0x2baa148c2910411))))) (q (q (q (q (w 0xcdc20080f10b8a 0xf2c17383a50742 0xb143c2838115e6 0xc5c1d045c5800a) (w 0xb141c085c505ce 0x171401483a48b8b 0x17161dd80070702 0xba41be86e30ee2)) (q (w 0x260634782c50d8e 0x17224c3c2af0749 0x13744c5c58f028a 0x2c4c352498f8f06) (w 0x27e619d83371333 0x1a3c4ffc4dd0d45 0x13fc2c58c0c940f 0x5440cd4a398b86))) (q (q (w 0xac651e82b0951f 0x243c4e38bef12a9 0x5142e34ae3935a 0x219c452864e95d7) (w 0x1e0c26e85c88c9f 0x2c3e09d8c88914b 0x8e411d826b03b5 0x55c1c483ca9627)) (q (w 0x2e260978d00962b 0x2e4e0b5811f0371 0x4cc3bd8d0d0c1d 0x2fce38c837a97d7) (w 0x2fd63bf8781136d 0x289a606c7190fb9 0x30be5fa89c50f0e 0x1e4435f86eb1739)))) (q (q (q (w 0x6401188ca973b 0x142a61bc8e3003e 0x10c43e2450b8bba 0x2e562488b94989f) (w 0x80c1a9832b15ed 0x2a9611a8aa50402 0x2bde03680710ba5 0x192e0a5864b0b8d)) (q (w 0x31462c2857f0031 0x31ae3a4875d0b69 0x31c60a582470339 0x322633f852d0cf9) (w 0x30624f3c00513cd 0x144014c19800a 0x4600280109007 0x204a403c005100d))) (q (q (w 0x144044813800a 0x203e002880e9013 0x217242dc00510b5 0x1442b485d800a) (w 0x2036002880c90af 0xbf2429c00510a5 0x145fd42fd800a 0x30ce0028c3297f7)) (q (w 0x101a41bc005106d 0x1440d4407800a 0x32460028c929037 0x282611c0051845) (w 0x1463b40a1800a 0x30760028c1c98ef 0x34a2649c00519b5 0x144f14c9d800a)))))) (q (q (q (q (q (w 0x160028d0693c7 0x20da653c6050cdd 0x17845134cab8ae2 0x17ac47f4cc7921a) (w 0x2852663ccc70bbe 0x33be4858cdb8bd6 0xbbc44fc869113d 0x3406407885a85df)) (q (w 0x2592683c57911d1 0x28c40118019003e 0x343640985129a17 0x128425284651035) (w 0x15c426c84fe9a3f 0xf2c39f86a49a4b 0x34ce15483a49a53 0xcb6197832d0411))) (q (q (w 0xce2197c3e717b9 0x201c54c433982ee 0xac18a89e29533 0x6640cf839f029e) (w 0x51c23a4bdd8ed6 0x215c17e880910ea 0x1914320888e90eb 0x34ee56387dc9a73)) (q (w 0xf226a3c2bd1759 0x35361c0878702a2 0x1afa57ec73f15f9 0x19439a4d4f857a) (w 0x356e1548a3c9ab3 0x2f1a6b5c2a905d9 0x34241d98d3d0ec2 0x1ad25e3c77b0266)))) (q (q (q (w 0x1bb437586b700e2 0x35262788d489adf 0x284a6b8c5e11425 0x1dec5094d738266) (w 0x6f407c81be9aeb 0x35e63a585da9aef 0x35ee16281490789 0x35dc0de817510ed)) (q (w 0x350c2ca8a76837b 0x48443b4a778f1a 0x35f63f78a509aef 0x35fe0df81310379) (w 0xf726c0c2c505d5 0x2962693c3db1a4e 0x1e6c3b14d838fca 0xe3437686ef0b2a))) (q (q (w 0x2cfa6c3c77b1b0b 0x1e6435f83e309ae 0x2964355892c967f 0xf2c3a08b3c9b13) (w 0x36362c787429b17 0x1a026c7c1570b8d 0x1b45d24d918c2a 0x68c3fd8a30974b)) (q (w 0x1d8a6c9c6ed0dd6 0x1bb4377858b1aea 0xc143f683769b2b 0x253a6cbcd7d0616) (w 0x123c6ccc4a3049e 0x17343ee8d9b88c6 0x148437586ef0e6a 0x17366be89d906b6))))) (q (q (q (q (w 0x191c3ee848f129d 0x367637586ef0c7e 0x1adc6b785cd05ad 0x28c418586ed0dd6) (w 0x234a2e6c7911b2e 0x1cd26cfc6ed0dd6 0x1e446b785210b72 0x4a408e84c29b43)) (q (w 0x29626d1c27d036e 0x96c25287e10866 0x24240bb8da3125a 0x1b541758075011e) (w 0xaf416b8da11446 0x17343c886b71ade 0x29546cb8a311b3e 0x1bb44c286eb1b26))) (q (q (w 0xddc1ba89d906b6 0xdd61858d7d060a 0x17361c683e717d5 0xc141bb872706e9) (w 0x2cf21bacd7d0616 0x1f72621c1511886 0x1bac37784630f22 0x142e2ca850a9b27)) (q (w 0x18bc3bb85951a7d 0x35de0988d769b2f 0x36225dfcbbf0b69 0x1bbc20d842b085a) (w 0x11a441b4d898dd2 0x368633587dc9b3f 0x1bac37786570fb9 0x197c33f8a309b4b)))) (q (q (q (w 0x118c24c87dd0c7e 0x253a6d3c6eb0dde 0x1bbc231846b1b42 0x30626d4c7930dd6) (w 0x20da6d5c383070a 0x36245094dad8862 0x27641c689a71b5f 0x4fc1f14db19afa)) (q (w 0x128c0ce8db108c6 0xd6c130808f094a 0x36ce6be89d90f2a 0xf641f38d5b134d) (w 0x27641ad8d9a9b6b 0x5dc3374d9b9afa 0x36de292852102de 0xdfc6d883a1134d))) (q (q (w 0x36d41ec83e307ce 0x1f8452c8db70ece 0x36cc4848d9b0fba 0xddc37586ef0ce2) (w 0x1e546be830b060a 0x36c65f68a3c9b37 0x20c26d9c7931446 0xe24353880709ba)) (q (w 0xf141e3820b0e7e 0xc3c18584630926 0xdd45238d7d13ee 0x13745d148319382) (w 0x19ac6d48d989747 0x1f7431f8ba31446 0x21c0478db31062 0x270416282eb00fa))))))) (q (q (q (q (q (q (w 0xd6c37586ef1b36 0xdd452386cb0efa 0xc141bb87ed1462 0x20c66be89d90616) (w 0x2ed6273815f1769 0xddc41887e714a9 0x20c66be830b060a 0x128a6ccc2c51745)) (q (w 0x30b41e34d9b84c2 0x36ce3a085c2985b 0x1dac4d38d851425 0x1c444047658eca) (w 0xb7216cc2db05b2 0x17745f18af707ae 0xdd418586571b4a 0xb762ca87931062))) (q (q (w 0xdd4418830b05b1 0x1d8c1c689c085b3 0x269c251877b1b52 0x242413084a51b12) (w 0xb7451882d90bc2 0x1bb437787930b2a 0xb666be89d906b6 0x291c41882bd1b61)) (q (w 0x284c16c8a2306ea 0xb761ce84a485b3 0x1d3455a87db14e9 0x1f9c52843758e96) (w 0x21dc04881bc873b 0x6f61438b931712 0x6e21ebc44d1259 0x1dc41d04831825a)))) (q (q (q (w 0x1ac27a48818552 0x2e4e01a8c2295ef 0xe826c2c6170cf5 0xe1c1e34d898706) (w 0x29443f789d89b4b 0x17c463c8bdc9b6b 0x1d143a987931446 0x128423183370fba)) (q (w 0x1bac377842d094a 0xe7452a89f70dbe 0xd40504bdd9212 0x67c28284e118f3) (w 0x2f740478899033a 0x18fc30a86211426 0x1ca42b7867f0d02 0xb644fb86e90dd6))) (q (q (w 0x1b24338826114a2 0xe7452a89091b6a 0x1ba61ce86a10db6 0xe841b1838310e9) (w 0x129425083350786 0x10b45b08b630552 0x3c43b389f70dbe 0xe7452a819f033a)) (q (w 0x32dc6114875811e 0x367459f8d6d057a 0x253c4e0838d091e 0xbc6388151029e) (w 0x3c451e8875134e 0x1b54047819d033e 0x9843748a470f22 0x36d44fb86ed0dd6))))) (q (q (q (q (w 0x1ba6484839d14aa 0x22a243ac1c31a01 0x203c40d4909901a 0xa941b182ec967f) (w 0x15ee44b857a97bb 0x294437487ed1461 0xe540bc8b048dd3 0x139c40b48978b32)) (q (w 0x14c43404b05858e 0x294265bc5750a0a 0x1ba452c8db58fc2 0x36de19f885c8dd3) (w 0x36e642b82c31011 0x36ee3d485f70f81 0x36f60a2814f1025 0x36fe3d584250f85))) (q (q (w 0x2ce26e0c26116e9 0x1e546ce4b398c42 0x370e06882389b3b 0x16ba6b9cd730dd1) (w 0x2445c04dc58082 0x371e3f68a509703 0x1afc52382c51b61 0x1bb429086eb1ab2)) (q (w 0x371c5184d598b72 0xe7436a8a549463 0x141628b149b63 0x55c5fd4dc7948e) (w 0x29b426f8a989b93 0xe8426683851b66 0x63c4fb82a91366 0x36741dd877f0dd2)))) (q (q (q (w 0xe7452a876b1462 0x1f8452c842d147a 0x36ce4d3820b14a2 0x118c3ee866f17de) (w 0x149437586ef0f2a 0x1ba433885b90a42 0x20da6e5c9d91462 0x1f8452c8caf0c2e)) (q (w 0x32241b1835d14a2 0x345c2a584a30cfa 0x36544a785c3049e 0x27dc36f838d17de) (w 0xe7452a877f0dd2 0x36565188d9d0f2a 0x36764ec8dcb1b66 0x253c1278daf0941))) (q (q (w 0x28c46ca89a71b3a 0x36566be8dcb13b2 0x1e441db8c9b148d 0x36544e087450eaa) (w 0xf0c2258b9c9937 0xc3c4c28305057a 0xa9451e444b8dda 0x57c015880f10b6)) (q (w 0x2c5439982e705d6 0x1dfc4fb86df0896 0x11a4232839d14aa 0x291a225cd951382) (w 0x126c2258d999b32 0x29546ca89c10efe 0x15c4445444b873a 0x19f433f8c890c2e)))))) (q (q (q (q (q (w 0x27dc36f844b1a3e 0x112e5188d951382 0x1f24015831b1a01 0x126c33a8d8105ce) (w 0x1d9c51889f70dbe 0x11a4232839d14aa 0x18fc6c98a47058a 0x1a0429787c88937)) (q (w 0x126c68f888b0c3a 0x291c1628bb5162a 0x18fc32286411b26 0x1dfc4fb86df0896) (w 0x1d9c5188d951382 0x3aa225c39d14aa 0x1cd4035849b8e4a 0xc145ce86b71ab2))) (q (q (w 0x148418789850dd6 0x27042dc82d90dda 0x126a035c7911b2a 0xb5c0318d6f00d2) (w 0xc2c3c8806b80d6 0x366424dcd9505b2 0x238c250823d0efe 0x2954225849f06ce)) (q (w 0x14866ca89c1073a 0xb7c1718039101d 0xf1c4b58157022e 0x35442998537105a) (w 0x1f2440d88370e76 0x19d466089570f8a 0x27dc36f86450c82 0x1d9c3bf86e9031e)))) (q (q (q (w 0xd741b18db514b2 0x2704250825b093e 0x28c41ce8a551b2a 0x36d452c844b0a42) (w 0x148630b8caa8897 0x1f7431f867d1912 0x125c24c8c9b1b4e 0x1bac377846308d2)) (q (w 0x36544e089f70dbe 0x108420d8a311ae6 0x9ac24d44978862 0x98c4718d990dd2) (w 0x29546ca89c10efe 0x10cc4968a31073a 0x291c39e8cc88ddb 0x238c2a5849b0b86))) (q (q (w 0xd9c1ae8617106e 0x128c33f867d1912 0x1dfc4fb86df0dda 0x10841ce8a551462) (w 0x10cc496826b0862 0x1aa24dc4970dd2 0x1ae6ca82d90616 0xb141e38b3105cd)) (q (w 0x326c6ba806b148e 0x1dfc131849d11c6 0x29546b98d951382 0x9ac20d8a31073a) (w 0x125c3748433125a 0x15d4340406b94b2 0xd7441b849d8c3a 0x1914320806b0946))))) (q (q (q (q (w 0x108421884970936 0x269c4fb86df0896 0x1ae6da8a591462 0x191c0ae8a6d1159) (w 0x125e32088368897 0x222224dc61d175d 0x1ac528436186c2 0x28c44ec844b129e)) (q (w 0x1ae6be8d951382 0x11a442b8dc90009 0x127c15382a308ca 0x1dfc4fb86df0742) (w 0x1dac6ca89c10702 0x1bb61ce8a5500d6 0x1ccc444c15f1011 0x119442b496b962a))) (q (q (w 0xd7416f896b15e6 0xe8437682a70546 0xe043bf89f70dbe 0x1ac3b58d951382) (w 0x27646d7839d14aa 0x364c6e346ed80d6 0x27dc36f846508d2 0x25ae1ce8a550efe)) (q (w 0x261624f82df15e5 0xe8415382a312d6 0x29541c0876b0efe 0x1f8452c496b873a) (w 0x1bb431f896b085a 0x27045288d7d13b2 0x2ed2035c06b1b2a 0xd0435242cb8596)))) (q (q (q (w 0x30c443b46ed867a 0x291e6c38a1292d7 0x1a52598c06b1446 0x9f41b4469586fe) (w 0xd9c09685e111c6 0x129430a892d1426 0x116c1278ae11ada 0x19ac3f0894f14b2)) (q (w 0x1bac37783050fba 0x288c3cd86e9061e 0x28c4528846300d6 0x3682182c9d91662) (w 0x288c3cd86eb0dde 0x1284127894f00d6 0x123c4ec83051462 0x28c4250824f129e))) (q (q (w 0x284a182c30513b2 0x1284127894f01b2 0x288c6d48a310dd2 0x276418289c100d6) (w 0x2bcc16f83a0860b 0x10426a445b893e 0x146c0dc81b50bc2 0x356c1d044d58dd2)) (q (w 0xf744d3837f14a3 0x5dc3cd83eb10c6 0x1ba41ce8a550eca 0x1d96182806b1446) (w 0x8f412c83d70969 0x1ba41f88a3105b2 0x18540058a1285b3 0x28c437482d90cfa)))))))) (q (q (q (q (q (q (q (w 0x238c6b881bc85b3 0xfc40358a2305b2 0xe0452841bd8dd2 0x6f44d382d98ed6) (w 0xe7452a87651382 0xc121ebc30508c6 0x11f418241bd837a 0x3c26a41bd837a)) (q (w 0x1ba45e681330016 0x1ac5118a131462 0x3e374830507e2 0x1f0c51e86f510b5) (w 0xb0c6c18027101e 0x21dc1c38389057e 0x1cac1e48d51078a 0x3c09f817502d6))) (q (q (w 0x1ac51189f70dbe 0x27043c086e907ae 0xe740de830514aa 0xe7416c8a54801f) (w 0x270423e8764837b 0x3c4d38305037a 0x104048896a801f 0x6dc4a7892d11c6)) (q (w 0x8f4127825b04c6 0x2f3400586150cfa 0x288c3748a130bc2 0x269c6b98a3100d6) (w 0x128c18b8856837b 0xb0c12780271012 0x21dc1c38389057e 0x5ac1e483c5129e)))) (q (q (q (w 0x6f409f817102ea 0x291c4e087811b52 0x288c37489f70dbe 0x269c518800f00d6) (w 0x20da0dec39d14aa 0x6f216cc86b0ae6 0x3e00789d91b5e 0xaa434785c505d1)) (q (w 0xc166bb86e8837b 0x20c2007cd7d001d 0x21c59f439d84fe 0xe5435843d780fa) (w 0x17161318af489ab 0x321236fc0650bb5 0x1ac51186eb0dde 0x29d2375c00f0c7e))) (q (q (w 0x1ba450985950bc2 0x3c31f806b1446 0xc2c24986ea801f 0x7fc31e430b861e) (w 0x35fc020803b0b5e 0x12ac50985e1060a 0x1bac25384a90fca 0x5ac67a830b10ee)) (q (w 0x3c0b8817702ea 0x146c187806b1446 0x28c433886e90a4a 0x53c0cd400f9b62) (w 0x57c409403b80f2 0x204c27385c880d7 0xd3c16d43059b7a 0x123c11c80690617))))) (q (q (q (q (w 0x2442187c2710d32 0x1c2a254c9190d32 0xc3a255c8170aaa 0x1bd43e1430f8cbe) (w 0x14963f189d08a37 0xba417683350599 0x1ba602e82e88aab 0x1a62239c87308e5)) (q (w 0x1bae4e38955071a 0x1552377c7ab0f85 0x2a5c49c472b90a2 0x203c1c547659326) (w 0x146e218851a8717 0x243a418c3e717c1 0x251a431c9010fc6 0xa6c5f3487797de))) (q (q (w 0x3c1f3838d159a 0xb5408f896491c7 0x238c5668bb9165a 0x24b651683e7071a) (w 0x216a4a7c4531829 0xf9c562496b870e 0x21dc4dc49a78256 0x27061f38acc90ef)) (q (w 0x215a4ecc4210ddd 0x2fbc4a844b98972 0x1f9448749f79386 0x164e01485929427) (w 0x288e014803305d9 0x28c648783e7138d 0x1d0a4e0c38d1381 0x155251ec6e70dca)))) (q (q (q (w 0x10a41cf4a479092 0xc641764a518546 0xe7c18e86fa94ab 0x1ca37dc2a9122a) (w 0x1e541f14a598186 0x11f44b08ac6958b 0x10946c44acd801e 0x119c23688569663)) (q (w 0x144c42882cc975f 0xbb2166c4d909ba 0xd0c42b44f989f2 0xd0e1c383bf0782) (w 0xeba1dfc3f1075d 0x28ca428c3f110da 0x1a416d486d8fc2 0x8e42b587dc80d3))) (q (q (w 0x326e13b8910976b 0xba2374c0550dd1 0x1ba42e4805900a2 0xad602182b48dd3) (w 0x32ae26f807d0a01 0x2eea6acc2c50d51 0x5cc4584bbb87d6 0x21de43b89009ab7)) (q (w 0x35be4dc87f51385 0x35c647b8bef1279 0x11e261dc1571875 0x3c1884479801e) (w 0x11de00784768623 0x112246ac00f11a9 0x3c58d4449801e 0x110600784409637)))))) (q (q (q (q (q (w 0x2b0a221c00f0885 0x3c5634ac3801e 0x2f9e0078be6958f 0x62574c00f15d1) (w 0x3c60d4019801e 0x7e007801e9837 0x27ea011c00f0045 0x3c62549fb801e)) (q (w 0x31060078c409897 0x34aa49ac00f1269 0x3c4234d2b801e 0x31460078c50908f) (w 0x34ea552c00f1549 0x31fc52b400f801e 0x35ce3f789a89a77 0x35d617280f11531))) (q (q (w 0x26ba6bbc1671161 0x21dc4cf4d719ae2 0x35f600c896890ef 0x24426bfc17f07b1) (w 0x216a6c1c91917de 0x1c344694d8788d2 0x2eee5dd88be91a7 0x1c0a637c80d18dd)) (q (w 0x1f843e78545065a 0x8c45845458412 0x1ebc3bc85448e07 0x4ac135854588ae) (w 0x276c137892e8ef3 0x364e3f78a329b13 0x7c6be4d958fe2 0xa6c5dd4d7d8046)))) (q (q (q (w 0x8414e8017003a 0x366624883109777 0x1f7254fc745153d 0x2aa63ad838f1552) (w 0xe826cec42d0f91 0x7c3814da18e76 0x10a442d47038032 0x9744624da7883a)) (q (w 0xa7414c83b49b53 0x1e442488c0c9b5f 0x2b2464d8924981b 0x9ac13988c49593) (w 0x244413e88c69937 0x10842504db19936 0x36d612588c29b67 0xc426e3c467106d))) (q (q (w 0x82410180a90396 0xa0448d44498892 0x121418842818516 0x7c01244858916) (w 0x2a926e4c0190046 0x4d447d4aa58392 0x29726e5c8eb0246 0x373e3f18dcd8fda)) (q (w 0x2a926adcd5b138d 0x1e641974aa582ce 0x5e40bf89649ba3 0x2a960108aa49ba7) (w 0x37562428b0b0621 0x1aea6ebc52d09fd 0xc7463743e587ca 0x376638e823698df))))) (q (q (q (q (w 0x280a6edc0af03fd 0x1efa6eec16702da 0x2c423dfc3111606 0x5440cc4ddf84c6) (w 0x378e33289ee9bc3 0x379645081671291 0x379e0958b1b075d 0x8a6f4c8091a71)) (q (w 0x1326f5c6270c66 0x1c6c3ee4ded815e 0x52c54b89509bdf 0x19b46f14df1827e) (w 0x22e04588cc9bc7 0x144a6bbc16d1aed 0x1c743ee4df39b7a 0x137c686471d8472))) (q (q (w 0x367e2328d9e9beb 0x37de1e5833d18ed 0x2c2a484c9090df1 0x20245d74b0b8912) (w 0x122e24583e29bf3 0x8026fdc2470331 0x138c6864dfd839a 0x1d7c35f44e389ce)) (q (w 0x2a163da8a8489cf 0x361a686c7350d7d 0x52c6fd4d8788ca 0x2b9e26f8ae69bf7) (w 0x2f426ffc04303fd 0xd441ec4bd18af2 0x27fe3c189fe86a3 0x1aea700c0cb0621)))) (q (q (q (w 0x1b445154e0380da 0x381e36889789c0b 0x315a5cbc36d172d 0x94c4924c578d8e) (w 0x382e15e8b629c13 0x19fa244c4891b31 0x203c6d34d998ae6 0x1e603c819c9c1b)) (q (w 0x20da707c26116ed 0xa140754e118706 0x122e168848a9c27 0xe8270ac7170a11) (w 0x4a45974e178546 0x122e3cc848a965f 0xbaa70cc60d03b9 0x2445014e1b80fa))) (q (q (w 0x2b9e0af8ae69c3b 0x33c06583571a19 0xd5e09688848197 0x365a19cc5e10671) (w 0x1b1c4b948858bba 0x2e563368b9492e7 0x30ea58ac7871629 0x1e643884c3b8f0e)) (q (w 0x192e2c6864a8e23 0x281a4c3c771130d 0x1b2c6c04a078f06 0x3e3ca800e9b2f) (w 0x2a6253bc5df14ed 0x1dfc2e14a9985ca 0x35663c28d589c3f 0x33c23dfcb1b0f7d))))))) (q (q (q (q (q (q (w 0x1dbc6ce4cf18ede 0x388636882e69b3b 0x310a5d1c7831745 0x1e1c1654c438f0e) (w 0x2aa63aa8aa88597 0x32a271c4bb09c5 0x1dfc2e340cb869e 0x38963b387c49c47)) (q (w 0x2602164c2c913f1 0x137c16649818552 0xc163c18304859b 0x281a002c7870009) (w 0xa7455449f98d8a 0x47608e8aa4940f 0xb32164c7850591 0x23c54742cd8976))) (q (q (w 0x22612e8088951f 0x1e3e3c783ef0f49 0x1d3e3a7875b07c5 0x12162428bd91ba9) (w 0xe92552c1cd0469 0x9844754aa9854e 0x115c6104bd984b6 0x19b42488dee88af)) (q (w 0x37be04981b69843 0x6ea713c60d0401 0x1b0c4d14e2993d6 0x1b0c4be4e2b9342) (w 0x8c4a04e2d92f2 0xa7c3868bce9c5f 0x1a644a84bcf8536 0x38ce130819e9c63)))) (q (q (q (w 0x1ac271ac3850749 0x1fcc51946b18b32 0x242c3f08e0f14b6 0x15fc3454e378fc2) (w 0x4942cc8abe9c73 0x38f632082cc9c77 0x2a12023c0470b5d 0x32c1ac4a859c6e)) (q (w 0x25a448a88a09c6f 0x24542f88d3e922b 0x1aac37886fd17a6 0x1d6c3b0839505aa) (w 0x23541ee83d908b2 0x1ddc3ce83fd0f32 0x1bf620e881a88b3 0x16e422cc48f08b1))) (q (q (w 0x24564e686390ce2 0x4fc71fc08f0335 0x98459b893d122a 0x1a541d249158492) (w 0x1dac51f82a916c6 0x4fc0ca87991352 0x2ddc48a847b0fee 0x1fdc4a88e3f150a)) (q (w 0x2ddc1248a85122a 0x1ed45bb82611946 0x6543f0890a832b 0x1a563fa8a14832b) (w 0x18e422c49159416 0x94c3f18947124a 0x328e153855488b3 0x16e448a84590a49))))) (q (q (q (q (w 0x4fc5bb814b032a 0x4dc1044459950a 0x116471f45258146 0x88462880e488b3) (w 0x11646b74915839a 0x31c11c4459832a 0x35be2ae80ea950b 0x28ca720c0c70472)) (q (w 0x1fe40ca84590fee 0x1f8c480445988b2 0x221a0cac459032a 0xd1c18842fd85fa) (w 0x18a431a8dc888b3 0x9c448a47f98c72 0x10bc42d48878146 0x10d442d4915883e))) (q (q (w 0x133455b4dc98846 0x134a55bc2af130e 0xe0c1d14e438a72 0x391e09289689c8b) (w 0x2d92724ca8f0329 0xc542524b65824a 0x34ca725c429073e 0x1f8452d4d338ee2)) (q (w 0x393e3f089a89c9b 0x654486896f1205 0x12020cace4911e6 0x1e1c0af83cb00ba) (w 0x6563ef81949c93 0x16d2728c36705d9 0x646208023098a 0x26ca729c527003e)))) (q (q (q (w 0x9842504e558992 0x39662648c6a9caf 0x141428184cb1be9 0x291e4038a469beb) (w 0x140272dc879099d 0x53c03c4e5d8a56 0x397e1618c2280f3 0xbb2730c2a30009)) (q (w 0x1f8c51942dd85ba 0x1c1c08e609cc7 0x1f847314e618776 0xff40478b089cc7) (w 0x171a584c791091e 0x2c244a8814b0c8e 0x1f943bf89db04c2 0x17c455f858b0ec2))) (q (q (w 0x2d3408286710b72 0x65652d81951cc6 0x6544ed8d451385 0xf320cace630fca) (w 0x65450a43cd82a2 0x19ba0cacb510fc2 0x361a28cc5150a32 0x6547274abf92ee)) (q (w 0x11402080e49613 0x2d462c685c6969b 0xb9440188250229 0x20240ad8bfa9cc7) (w 0x363e2c78d8e82b7 0x242a224c26d0891 0x1ca584c7e11612 0x399627786bf0ad6)))))) (q (q (q (q (q (w 0x399e090813112c9 0x1af2734c08d05d5 0x39ae45f80250856 0x6fa736c0c301c9) (w 0xaa434d4e6f87f2 0x26cc14a839e9ce3 0x42c089880e852b 0xe044404dc99b92)) (q (w 0x261e08989869ce7 0xe0473ac2c50795 0x1afc2b087349cef 0x39e600e829b053e) (w 0x215273dc2c51745 0x39da73ec6290c6a 0x1cf45df4e7f82a2 0x1dfc56f4bbf8b16))) (q (q (w 0xbfc181849295bf 0x3a0e12a819c9d03 0x3242742c2bd06b1 0x23c6384e87866a) (w 0x3a2e1628bec9d13 0x1a72397c72f177d 0x2efe36982ab099a 0x18a631486351a15)) (q (w 0x362a428c13310a1 0x1e1c16284dd02a2 0x29be1298a6e9d1b 0x672747c5270989) (w 0xb140de4e9182a2 0x206c374880e837b 0x1d041c18385006a 0x32a444089b3073e)))) (q (q (q (w 0x1dac3bf86d10552 0x3a562c68a629d27 0x6f61548ca90379 0x2bea654c57510cd) (w 0x3a5e12d842b1d26 0xe274cc88b1035 0x3a6e15584cd010e 0x1a0248ac9151a3d)) (q (w 0x128a74ec5750c3e 0x3a862348e9f86ba 0x2347284915922a 0x143e127850e9ca3) (w 0xc42751c2bd0e9d 0x3a4c4d44ea586da 0x170a753c9fd147e 0xdda25dc4bb097a))) (q (q (w 0x5bc5fc44bd8646 0xec61d8895897f3 0x1512754c1330b69 0x56a2a2c6390272) (w 0x9c0aacbfb02aa 0x32b4104415b8b9a 0x227c3114cad98fa 0x227e1f88bc68c47)) (q (w 0x6d2755c3031a55 0xb445f94ead8122 0x18e414886aa97e7 0x3abe0418dbc8523) (w 0x1ae25d8d8f00d5 0x204c0358a6d1c91 0x29b63bf8d8f0976 0x2d82612c0831849))))) (q (q (q (q (w 0x4e422b4eb18106 0x211462e869e88af 0x12ec64e84cd0556 0x18e43bb84569d67) (w 0x7940f38e9a88af 0x96c33e8d1f14da 0x270c0ad89f683cb 0x222c74b89a903ca)) (q (w 0x19f430c8513111e 0x3224527818f05ca 0x1f842b8877f04b6 0x56e670825b0cfe) (w 0x3a9c15484f91365 0xa442a2841b1352 0x1ebc368892f025a 0x188c2c685c303cb))) (q (q (w 0x8f40c782e50f6a 0x13e63bf867b0cfe 0x24bc536c5451351 0x8f429a85311192) (w 0x1b4433f867b09f2 0x2e8447244f9949e 0x794135827d12a2 0x1ed4177858d0b86)) (q (w 0x1dfc527818f05ca 0x220274dc92f09f2 0x26a420d85c30e82 0x8f43bc829103ca) (w 0x3a6c287867d12a2 0x1dfc4978639025a 0x33840ad87e10f5e 0x8f44648a6c9d37)))) (q (q (q (w 0x3224297852b125e 0x56c36884f91d36 0x28e227ccce10fc2 0x1ddc49781e5025a) (w 0x8f430a877f0da2 0x13e42b8867f0cf6 0x56e670815b0fc2 0x24540f2c9f71351)) (q (w 0xb94340861f1116 0x13e6527825b031e 0x79448a85751115 0x63c1728e9704b6) (w 0x3a5c3f084f9149e 0x19140c782e519c2 0x13e60ad86470c82 0x220426683850229))) (q (q (w 0x106c4d489b30df6 0x24bc09682910a8a 0x15163d7818f0f6a 0xa4420d84cb1365) (w 0x4b43bc826b1352 0x1ebc49789510c72 0x254413585448523 0x216441488a9125e)) (q (w 0x19140c782e51a72 0x1f8452786470c82 0xa440ad86d109f2 0x56c32384f90fc2) (w 0x36f45ac415b8da2 0x30942b882918a26 0x1dfc64484bb1216 0x96c33e867f0c32))))))))) (q (q (q (q (q (q (q (q (w 0x309414844f9949e 0x293c12d89fd1216 0x3a7427c86410c8a 0x56c670825b0fc2) (w 0x67c62e8c9489f3 0x1da41488083108a 0x14ac34f42918da2 0x11222a2c6810a5e)) (q (w 0x23940828a4917e6 0x33e45bb8a630dba 0x170c26b89890f3a 0x1dfc2e381511386) (w 0x3acc325858d12a2 0x24bc485863904c2 0x56c36887690f6a 0x1f843bf8a4f09f2))) (q (q (w 0x115c58446fb99c2 0x23944a88a4904da 0x153c2b985cb1502 0x242c130867f0a96) (w 0x242a22bc77f125e 0x115c37d8c8904c2 0x13e40ad86d119c2 0x98414844578fc2)) (q (w 0x1ed452789fd1216 0x191467087e102b6 0x26a2148c4570c82 0x1ddc15082a91066) (w 0x115c66b854488af 0x1254497890b04c2 0x56c27c87e10522 0x33843ce87690da2)))) (q (q (q (w 0x10bc1b184a482b7 0x56c3f08a3e8523 0x11ec75588d482b7 0x186433e445787d6) (w 0x3034524447b8c82 0xd961b284a489f3 0x29122a2c1571111 0x33922a7c6e313f2)) (q (w 0x2fb42e5c867067e 0x1afa2a7c54f13f2 0x42440946fb8eae 0x16ec35147798222) (w 0x75c35345bb8e7a 0x137458b45bb8b76 0x22262c78a989067 0x127c1068211176d))) (q (q (w 0x56c51948c9894a 0x22e4385415b8fc2 0x1f8c0ad48b9901e 0x23562cb8b2482b7) (w 0x359a4fbc17f07c5 0x151466c4a6d8856 0x11946c38857101e 0x2c5e0428bf09533)) (q (w 0x2baa592c0350a01 0xf0c3544aeb8b1e 0x8fc0ce4bf392c6 0x25dc5a5880e98bb) (w 0xe615580389697 0x398a4fbc2d513ed 0x2eb42804c9581e2 0x1ed45908e4c99b3))))) (q (q (q (q (w 0x98c67b4ce182b6 0x1a0c305863a99cb 0x3b410481ff0a76 0x13243828a108d07) (w 0x18544958a3b1666 0x33c463f8433134a 0x1b843f18a5718da 0x1fbc5274b338dce)) (q (w 0x241c0058a1099ef 0x1f8469d802f0c2a 0x275c5998a2f149e 0x28ea6b3ca211582) (w 0x39c637286e11ce2 0x310274bc7e7149d 0x16c44fa862b14fe 0x1da47384c418b66))) (q (q (w 0x39c674b8a531476 0x28ec74b86d114a5 0x2ccc0178a2e9d37 0x359c4eb8177120e) (w 0x3a6c73889a519ee 0x3a5c5298a3b0ed2 0x174251dca21137e 0x275a599c5950bba)) (q (w 0x1a9267bc9a519e2 0x1a9637286e30d96 0x1b9637286e309e5 0x36e26b3c02b05cd) (w 0x197471c4db9857e 0x14de29b809c8cbb 0x1be271cc17707c5 0x1cf42e14e978a66)))) (q (q (q (w 0xf2a74dccdf0a9a 0x4240888db9183a 0x56c4e74ea78702 0x321c2814eab939a) (w 0x51c4094eb3833a 0x1d8a75ac5130282 0x231a75bc29d053e 0x234275cc25d048e)) (q (w 0x3aee75c893d048a 0x228a75ec07107c5 0xcd41764ebf82b6 0x3b06154808f16c6) (w 0x3592761c1e701b9 0x1d7435f4d658f36 0x61e00981869d8b 0x10ee219843b18ed))) (q (q (w 0x1cb63e3872d0f91 0x13da3e3c62b11a9 0xa40cc44f78b9e 0x10c425245cf833a) (w 0x31de13088d586c6 0x3b1e6988cc110ad 0x16bc2d986070c79 0x10dc70b46078ef6)) (q (w 0x7dc207845e9c2f 0x3b2e30b85129d93 0x67402980550d4d 0x4e46964ecd90be) (w 0x20d42514d2d8ef6 0xe1c0298d00906b 0xf241e285cf033a 0x20d63c08c3d106a)))))) (q (q (q (q (q (w 0x1282767c0d91145 0x3b4e2358ed1849e 0x106c7698ecf1281 0x3b3e45f88a7117a) (w 0xeca418c16f1061 0xe5c20d8433153a 0x3b5e3fd8a149dab 0x3b66120864718c5)) (q (w 0x62276dc27d11ad 0x32fc41b4edd81f2 0x3b8612e8b829dbf 0x282a771c337106d) (w 0x1d9c5be4ee582b6 0x199c3308d7c9dcf 0x26740ad899a9dd3 0xa7c14d8bca9dd7))) (q (q (w 0x1dac42889589797 0x214618382990ece 0x3bb64c487e71319 0x3ade2ca87771d6d) (w 0x2622777c70d1311 0x3bc64be8bcf979e 0xa7c14d801d07c9 0x2a743bd83b687cb)) (q (w 0x106c216843312b2 0x5c4518299053a 0x25e2779c01d0042 0xf1c19a8837197e) (w 0x83c49b8509117e 0x118c24f84a10632 0x1e9c39b87a90fba 0x1cb470f85c90e76)))) (q (q (q (w 0x259c66089571c4a 0x26443bf87671306 0x1e4435f84d71d7e 0x25f400b801d0042) (w 0x387a107c29b053e 0x375a77ac58d0bee 0x259c74c45318a62 0x1dec51c4dd79306)) (q (w 0x19d433c8959153a 0x1fb44ba8e9304b6 0x127c25088b712f2 0x259c30a8ef31146) (w 0x25f43c886bf09ae 0x1dfc360829b053e 0x8400e8ebf1322 0x5bc34c4e93802e))) (q (q (w 0x119423388bf126e 0x7400b829d0042 0x19d43274ef78536 0x82c589813f0902) (w 0x260c4b3830d0042 0x120277cc5490a3e 0x3be44a08211041a 0x118c77b8dd7094a)) (q (w 0x83c77a85311d26 0x1afc26b85610aca 0x25f414f829b0f22 0x7475f89911de6) (w 0x152436080170042 0x5c01088a71de2 0x1e4435f420d803a 0xa6c4b8820d0e6a))))) (q (q (q (q (w 0x83600e897d053e 0xce2107c7af1d6d 0x314c45f89750cae 0x4b44b480250d7a) (w 0x149c4fa81050266 0x843a387a70f62 0x17842ca801d002e 0xce465a42118ece)) (q (w 0x84476889750cae 0x250410789911de6 0x229c186830701b2 0x7401080171146) (w 0x11ac06c89368423 0x8442318e39117e 0x229c14d829d1146 0x84600e80170042))) (q (q (w 0x842298c4330941 0x8343cb8bcb09d6 0x8364be8eef12fa 0x8462d786150e59) (w 0x1ca42b782e30a05 0xf0c5db4c5386b6 0x21cc38584751962 0x3bdc42e88531176)) (q (w 0x22dc62988c9093e 0x13744c186f10dea 0xcfc383868f1de6 0x1df436489f917da) (w 0x8400e8ebf1322 0xa9441b4475802e 0x1ce43d48e1f0aae 0x11d43e186ef0d36)))) (q (q (q (w 0x27e45f68cbf067e 0x13744c189670d1e 0x264436487671de6 0x5c010801d1d7e) (w 0x8445386db12f2 0x1a843ce801d002e 0x11d677688f1041a 0x5dc19c8d030bad)) (q (w 0x1bc62f085950f36 0x84626486970421 0x223400884e510d1 0x259c3db85f901ea) (w 0x13fa07ac68f1306 0x1ea441b8cdf09b6 0x335407a8cc10f8a 0xab40828211055e))) (q (q (w 0x3bcc65f8aed0d7a 0x1a3c2f0898312ce 0x1b0c3be876b199a 0x228c37888bf0702) (w 0x7400b86a1117a 0x27d426940f58042 0x39ac0828164855b 0x3d44c88a790eee)) (q (w 0x228c37885e10b2a 0x1a840108017117a 0x1fb445b40f5803a 0x5c07a88a6855f) (w 0x3d6106801d0042 0x25e2107c793041d 0x18c422f40f581ea 0xf9c76789750c5e))))))) (q (q (q (q (q (q (w 0x183c3bd800b076e 0x228c07a89590b7a 0xc3414c829d0602 0x7400b8021117a) (w 0x136e1c3883681eb 0x139633086670a4d 0x1e4c2b2856b0d59 0x15d441b45278472)) (q (w 0x3bb423a80f48ad7 0x1a8471640f591e2 0x3d20dec979037a 0x6f60de898d0fd6) (w 0x6f60de877112f1 0x2eea23ac55b09e9 0x6f607a88f1037a 0x25641f8860f12d9))) (q (q (w 0x23c414c829d037a 0x192433d41bd81ea 0x21a61f58ad28b7b 0x21ce4ac8bdf076d) (w 0x3402446c6171919 0xb0c21281110212 0x2d8c5768d331c2e 0xaa44c189671d82)) (q (w 0x23261c0808f0ee2 0x2ef24b3c6310b5d 0x4e422f49838cae 0xa7418083b1076a) (w 0xc064ac830d0532 0x106c216843310e5 0xc3614c801d053a 0xa6414e83f10c1d)))) (q (q (q (w 0x21ce0c186988763 0x25f2569c6311a59 0x63c1fd88330f32 0x314e0c184849777) (w 0x7fa646c5df19f5 0x18c42d64cb18152 0x2f7c2da4cb58ee6 0x340e3bd86150c42)) (q (w 0x170a696c73b1c49 0x259a6ebc58d1b76 0x1dec75449678bd2 0x67463c819e9c5b) (w 0x344e3bd8d1298f3 0x345271ccd870945 0x17a45044d158266 0x3a4e08488069cd7))) (q (q (w 0x1c61d8d4d1845 0x1bb44134ea98776 0x311c67d46ed8d1e 0x209e3ba83af13ea) (w 0x2e0a5b5cb6b1101 0x1b1c6644b8384c6 0xab46b14c478d1e 0x20da156c5eb0ee6)) (q (w 0x23c7484eb78dda 0x3bbe322888a9d9f 0x392023c04b008d 0x38a778c0c70b02) (w 0xaea2afc0ed0abe 0x1e1c73a42bb872e 0x3bce32284809ceb 0x174a646c5951919))))) (q (q (q (q (w 0x6722b3c5630ace 0x3aca77bc07b00b2 0x380c6474ef9811e 0x18dc31580189c07) (w 0x1e5c27586549df7 0xc7418c84a48cab 0x3e407e81fe8f2f 0x43c21c839e9dfb)) (q (w 0x77630581dc9dff 0x42408884251b71 0xf2c5538aed1c2e 0x3b9a780c3810ece) (w 0x23c63c4f038702 0x3c1636a884c98f3 0x20da588c6211621 0x11ec6b68cc10a9a))) (q (q (w 0x1d9c31086811d3a 0x476135811c9e0f 0x2e1e1008b870411 0x19f26fbcdf70791) (w 0x2c42784c6210486 0x2c46648825984b2 0x1292785c52b099d 0x16c2786c43304ae)) (q (w 0x4b44b34f0f8c56 0x166409385b092cf 0xc541cf4f118ef6 0x92c57a4f13862e) (w 0x145428f863c95eb 0x180c0f087c49e2b 0x223c33e858d0f52 0x264a0f0c6211a72)))) (q (q (q (w 0x106c4d188f308ae 0x53c0af89951272 0x5544ab813f10be 0x256470f84811ada) (w 0x9644668621132e 0x16e477589ad0efe 0x1fbc4ca445789be 0x27242fc4330c07)) (q (w 0x217c0f487c9063e 0x144c41f8821038e 0x115c32086470cee 0x188421382591012) (w 0x26b42b881e11352 0x265c4d285b91dd6 0x20fc0e381ea813b 0x1a7428980330062))) (q (q (w 0x180a018c4cd1a4a 0x188434081c784b6 0x265c018809c863f 0x3cc0f44031934a) (w 0x90c6ba409d83da 0x2fec6c780f703d6 0x14dc04e867704aa 0xc2001c0030012)) (q (w 0x144c41080030b42 0x26a418f857103c2 0x1cdc3d486f30dea 0x96421387c50f92) (w 0x26944cb877f180e 0xe31089a10eda 0x18543108a9d0b61 0xc636b89a88013)))))) (q (q (q (q (q (w 0x2760ba816b12d1 0xc43c5879f07ed 0x3ce2b283d08063 0x35f207bc5391af9) (w 0x2ef20f0c57d0b06 0x2ec20f4c79b0306 0x90c48b41eb85a2 0x1adc0388afe83db)) (q (w 0x3ba453a431f8d6a 0x166c6ab84f488af 0x15f603d88088a6f 0x98c4ca4583810a) (w 0x16542f085d08b37 0x20fe3cd8cfe9043 0x266c31281e11351 0x2654130868090bf))) (q (q (w 0x18ac0e3891695ff 0x1fbc2cd88cc838f 0x1a040e38d7d0b02 0x14ec30a856f1336) (w 0x71e42f899f1352 0x7fa2cdcc0114c1 0x37643ee485f895a 0x177c2ca85d0977b)) (q (w 0x2d6c4d54cff8f1a 0x35d61c384089aaf 0x39b20f6c1ed0cf9 0x9b46294dd98122) (w 0x39b639280ec98a7 0x2fda0ecc4f103b1 0x166c4ca4bf78262 0x2740d08dc49e2f)))) (q (q (q (w 0x3c5c48b41a18bc2 0x264c31889ad0fe2 0x5dc0d08939110a 0x16545f180d9013a) (w 0x93434048858bc2 0x24e430a88cd0af2 0x2740b881a10126 0x18fc31b81ec8343)) (q (w 0x18542ca8a7508ae 0x178454841ed8bc2 0x7b60d081ed0342 0x13242eb84d70a01) (w 0x7b42d885af0e8a 0x17842ca89690242 0x175a0f6cc0700ea 0x17842ca80650f26))) (q (q (w 0x175431f867e9523 0x23343a28579049a 0x2a440f6809317ee 0x267a0f6c5e10b2a) (w 0x2a4c0f68745910a 0x2f20f6c5e10b72 0x175c03289690242 0x26ac3b9878d17ee)) (q (w 0x2f62f0859503da 0x2f605e81a10e89 0x5dc4c984d71891 0x26ac4d080311346) (w 0xc477485d08063 0x26ac3b9878d13ea 0x27409885e10b2a 0x3b40e382088063))))) (q (q (q (q (w 0x30041ad80a304fa 0x93c76884a30836 0x7b62cd89168343 0x6844cf82891cdd) (w 0x11ac24a879d0262 0x18040e241a19326 0x203c05d8219042a 0x1284218885b107a)) (q (w 0x684466824b10d6 0xe1c1c481ed03be 0x26944cb846b0792 0x2ee4c98781004e) (w 0x2ec0d0cd731329 0x27401885e1017a 0x5c449c8177027e 0x27632188368063))) (q (q (w 0xc405dce4f1359 0x330455889168063 0x1f0418e8853084e 0x219c3d486170f8a) (w 0x26944cb870b1166 0x14a40db823d1992 0x3c2454e41c58efa 0x26a43f089ad038a)) (q (w 0x1a3c5408817067e 0x115c60380bd0efa 0x2f8c4cf85b91526 0x175c26b8a750c7e) (w 0x165401885e10f26 0x7b631080ba838b 0x368c48b82430cfa 0x268c2788ba1119a)))) (q (q (q (w 0x2a4c05e8959038a 0x267c3c985d70b72 0x178453a863f17c6 0x30144d080310b2a) (w 0x2f60968aca8063 0x71648b8a9d1575 0x26a401887e71355 0x85609b8e468063)) (q (w 0x350c28680f90985 0x18ac591421999fe 0x166e3158dfc88af 0x17461e28c3d1cbd) (w 0x8122ebc0c301d1 0x8161b58c1b0886 0x75e54081d7102d 0x20d21b5c01514d5))) (q (q (w 0x395c6cd8601862e 0x23cc13089a5132e 0x2de427e47458062 0x11b46d6478d84c2) (w 0x9846578d9b094a 0x15c4445881b10d7 0x265c294863f0cfe 0x3ba465789a50c2e)) (q (w 0x267c130866b1272 0x23cc6b989950cae 0x70c75b48858062 0x221644280ba9523) (w 0x177c6a0821909f9 0x9845bc42198b2a 0xc447987ed133e 0x1d12549cd73132a)))))))) (q (q (q (q (q (q (q (w 0x61449c899308d6 0x2ac62ed813f0302 0x26543c9859518ce 0x26ac01888f31ae6) (w 0x256430a88850432 0x67464385009577 0x2aec4b480ef0b06 0x134465e89a1111e)) (q (w 0x185c54987cb0992 0x26a43f6899f04c2 0x1e4c2ca89a5132e 0x14a401888f3180e) (w 0x185444282191356 0x35cc4ca80bb12b2 0xc441a6891c9527 0x81c37f87230826))) (q (q (w 0x233248ec5150a8e 0x106c48e80ab0b8a 0x1c3434884631cae 0x17542ed85a909ea) (w 0x1ed428a87930b2a 0x85454987490e8e 0x185444282190176 0x23cc3f6899f12b2)) (q (w 0x16446b989950062 0x23cc3f6899f04c2 0x16466b989950062 0x15bc2c3808b1d65) (w 0x1fb44cf82610b22 0xc447987930b2a 0x26ac6038d73132a 0x256430a88850432)))) (q (q (q (w 0xa16142868a8117 0x26a2045c08b1351 0x16a64cf85918fda 0x2ee05d89170c42) (w 0x267c1308c791575 0x22c0278b3b0bba 0x265c4d080bb03be 0x22144ca87930b2a)) (q (w 0x22e01888f31ae6 0x33246578a9110d5 0x1f1c3be868f1272 0x13b42788d7d1346) (w 0x98404589a5132e 0xc44798d73132a 0x221410c89ab180e 0x185c30e89590c2a))) (q (q (w 0x26543c985951562 0x221410c89ab1ae6 0x267a05dc9590c2a 0x13b647989950faa) (w 0x23cc6b987d31329 0x15c467547498062 0x51c404888f10d7 0x26944cb87490282)) (q (w 0x23cc6b9899504c2 0x30743a247498062 0x1f7428484631326 0x35f42a48563111e) (w 0x2c5c3a489390f8e 0x265c27685db09ae 0x22c3c98595134a 0xc44798d73132a))))) (q (q (q (q (w 0x221410c89ab180e 0x185c30e89590c2a 0x1f54479408b933e 0x13b463385da89db) (w 0x22c3a387cb0992 0x35cc4ca87930b2a 0x1854442803111e6 0x26844cf80bb042a)) (q (w 0x26a43f687e1135a 0x245c0f6899e8117 0x24e2045c5910116 0x20244c98147152a) (w 0x2ee09f8997183a 0x3a6a0f6c1111d25 0x5a445142158a96 0x11622a5c17309db))) (q (q (w 0x3c2a205c40b0646 0xc6c34b8e971996 0x1a842a74459806e 0x1d163b6888c8a9f) (w 0x173623585cd138d 0x2c023a4c15b14b9 0x19fa3eac7350ac2 0x339427d88e91722)) (q (w 0xa84021803f05d2 0x24cc0628b1a910b 0x93c12d8ce912aa 0x151a446c991047a) (w 0x2eba48ec4d1014e 0x1c0c336895502aa 0x128430a8363123a 0x23a4446867d094a)))) (q (q (q (w 0x22141db841b1706 0x338c31f8a371c3e 0x373c39287270e46 0x1c3435f87dd057a) (w 0x281452b86dd0db6 0x162c360813b004e 0x1e743bd87630b2e 0x51c6fc47238efe)) (q (w 0x6741b187638282 0x221612384a1094a 0x22360a081471011 0x51457586750339) (w 0x273421989209523 0x30604780c09527 0x132558c5851c25 0x18d43e74abb826a))) (q (q (w 0x27de3cc89f68f9f 0x2f52565c2471221 0x2cb45744b0182e6 0x4d445b4b23871a) (w 0x39c1464b918246 0x2f8e6dd883697ab 0x20da602c3671e19 0x12843e483370a5e)) (q (w 0x1f266988cc1094a 0x2d4a61ec40118dd 0x14e3c3805500a6 0x15613a83f10969) (w 0x2d4e61280791011 0x2b9a624c16d1d59 0xa9434d4c678e82 0x1bd43b4873d0d9e)))))) (q (q (q (q (q (w 0x2c5c11f85d098df 0x2324047819d0336 0x1c345e586cf09ae 0x26446bd897d12f2) (w 0x5243c08989041e 0x1afc26b8c428ba3 0x35ec4be87910e1a 0x25c44c4829f0536)) (q (w 0x18dc1b4429f8ba2 0x175401284e504fe 0x41409f841b0872 0x2a9c1e48aed1322) (w 0xaa42ca820f0bc2 0x1e441c08a73117a 0x21444be897912b2 0xa7c47d81bd0762))) (q (q (w 0x8400384631546 0x120c49b801d002e 0x11f423c895d0f02 0xc343bd8958837b) (w 0x25b214fce571b82 0x3afc186c8bd041e 0x11e600e80170042 0x25d20ebc77d03ad)) (q (w 0x26444b6829f0fda 0x262407a896108f2 0x174754447988c6 0x310c6f083c50b9e) (w 0x2b4c49c405d82a2 0x1e4c4c144e59286 0x19f4290867e8ba3 0x16e401745219912)))) (q (q (q (w 0x28471e8b1690a3 0xba44a48cb70a42 0x2ddc1ae807916b2 0x2ffc1db82a1011e) (w 0x244449d8139071a 0x1084219843100ba 0x25146cd84a10836 0x118c49f894d10a2)) (q (w 0x9844a189390ef6 0x127c18c87c280bb 0x72c11b43198862 0x8361068eec9193) (w 0x13da314c62f0c51 0x1dec55644f780de 0x7a632c81e88c5f 0x363a32cc27d165d))) (q (q (w 0x1dbc6df493f8f0e 0x1b963be86e492b3 0x2f24aec5e71969 0x165c22b40bd8bd2) (w 0x1f3e3bb87ce88af 0x31624b8c7871cfd 0x19b4293497d8f0e 0x260e3b78e168a4f)) (q (w 0x30f2419c6cd1065 0x9b42424aa38dc2 0x1ae3c3806a890b 0x852352c77d0d49) (w 0x4cc15642158f06 0x2ab626c8ef2855b 0x2c8a102c2830409 0x12ec5fd4b239b5e))))) (q (q (q (q (w 0x2f2e0848e34965f 0x2ada5fdc7851a51 0x12ec0aa4ab78ee2 0x12ee3c28bf282ab) (w 0x13ca177c52d05dd 0x1db45b544f38efa 0x2dae09c8cac8a5b 0x3d25f9cc7f1d8d)) (q (w 0x23c4424bbb9776 0x2ffe3618ecc910b 0x1f2254cc7831531 0xd2406947c998fe) (w 0x293261ec0ed01ca 0xc9c1044c438d92 0x2e1a15ac2b5170e 0x3892196c45d065a))) (q (q (w 0x1b8467b445d8932 0x20d621888348933 0x2b1a147cac7051d 0x144a23cc1bd08f2) (w 0x5446de838b147a 0x22da51ec14f028a 0xbfc1844c598032 0x13146b288be8613)) (q (w 0x17dc3e24c798986 0x32ec1734cad8f52 0x1dbc21c85d8996b 0x100c20083c88bb3) (w 0x1e4c32b8b3a8807 0xef418c8db89977 0xef61c483870e76 0x1292665c15b141d)))) (q (q (q (w 0x102c11b4ceb885a 0x2ace55981c903fe 0xd0619e83410d51 0x33de2818f0b0a01) (w 0x1c1c3538ea30a11 0x22944b1863f0e7a 0x1dfc26e848f176e 0x19941358aa499ff)) (q (w 0x190432286229a53 0x35962f48a189a87 0x29a26b5c6d31ad5 0x29a63be86cb058a) (w 0x2932397c6150e5d 0x2f3450c4d7b976e 0x54105818d1afb 0x344a6c7c3bb0026))) (q (q (w 0x161c51b87031b22 0x3b40f88d650ade 0x29744748273037e 0x2e726c8c35b06ce) (w 0x2e7c3ad875f0faa 0x106c2318d15153e 0xb142528a4d0946 0x26441398d1d1c42)) (q (w 0xacc15083bb0026 0x28646c888611486 0x5c4097804b0086 0x21860978273036a) (w 0xa844308e5111d1 0x363c0dd48619812 0x28a25cfc12f1aca 0x2e7c51b844b1afa))))))) (q (q (q (q (q (q (w 0x26b4025886112aa 0x38c1b6880090c3 0x24cc47487bf018a 0x93c12d826312aa) (w 0x8f40df8d65146e 0x2644159804310c2 0x12544d6812f0f3a 0xc8c19580e290c3)) (q (w 0x1f543488b9d045a 0x39d415e8463149a 0x1d6c1c783cb0792 0x2864307875506fe) (w 0x6d409f81711452 0x106c5c188e904e6 0x26444308bc9075e 0x125433887810f3a))) (q (q (w 0xcae09783970026 0x23a4430c41b1705 0xcae19580931782 0x72c2cf81671029) (w 0x30c18887031162 0x4ac4c880c5018e 0x2a6a2cfc0ab0152 0x2e7e06281f30922)) (q (w 0x296426b8a390bd9 0x18fc66788b11452 0x8e42b781c91d92 0x303c07283450462) (w 0x3141d68b9f01c6 0x1e744c884531636 0x6d43388781092a 0x9cc0958d77036e)))) (q (q (q (w 0xeac026412b92aa 0x14ec29c82090256 0x2002095c95504e6 0x2a6a1d6c7030b02) (w 0xeb40e681ff0816 0x26440da83f90256 0x19c41dd84950f3a 0x255413980e501c6)) (q (w 0x4ac0968a188257 0x1c0c15985108257 0x22c40e581cd0622 0x2c6c53d81ff0412) (w 0x9cc0da83f91322 0x255406180c7018a 0xeb61dd84950f3a 0x8d47308ccf1451))) (q (q (w 0x2614231846908ca 0x1dac35e8aed0066 0x7fc20d8b1b135a 0x24c45880ef0392) (w 0x264452b8781075a 0x255406180c504e6 0x14466668a98875b 0x26163d881cd1779)) (q (w 0xc4252cc1691ab5 0x18bc596840f0612 0x103e2cc8391102a 0x2e9a54cc7ef14b9) (w 0x271a5cfcbf70ec2 0x3b0c3404a5994b2 0x23a468383671706 0x103c12d88b10122))))) (q (q (q (q (w 0x1d43bd89911266 0x32dc6a1440f93be 0x341c131867f0d02 0x1b545028a5711d2) (w 0x25542e68ed0974f 0x2aac40a841b0392 0x2e9c04888b10b32 0x77c4ef80750ef6)) (q (w 0x144029440f881e 0x2bb46e48aa680a7 0x24445845cd8ed6 0x5ac4584aab8126) (w 0x1d845f54bbd82ea 0x18946a542ad855a 0x373451b4bc98b2e 0x25547698c9897d7))) (q (q (w 0x2e7c20d8a591aee 0x4cc0dc81bf178e 0x100a5e3cbeb0ef6 0x190c41b8a75027e) (w 0x19f465e85750c7e 0x165430a84c90d02 0xd8c1ae800b179a 0x3b4c22584a31452)) (q (w 0x281452b846b049e 0x63c51887811812 0x297c5f583f113be 0x10fa6a1cbc707ea) (w 0xf2423187490faa 0x1d6c3af8d1d149a 0x23a4745875506fe 0x1145e88a43076e)))) (q (q (q (w 0x1dec09984c90096 0x5b43c08c0907ce 0x5c45148d770352 0x2fac09f818f1462) (w 0x380a3aac3f514be 0x135c52684890e46 0xedc2e488a50566 0x1d643b0858b0eba)) (q (w 0x26443aa85b30ea6 0x1e041f3877b0266 0x25540b88a291aee 0x4fc0c78a311a86) (w 0x1c8e5e383f514be 0x165c0fe80a70c79 0x1d562d985af009a 0x172438184d701ad))) (q (q (w 0x1e442c5875d0b2e 0x2c6c0fb8b9481af 0x356e3bd84051896 0x1a4449984631ac1) (w 0x356c30486050c56 0x3a2c52680d71506 0x13440228a431a3a 0xeac5c188e90eaa)) (q (w 0x5c451487230836 0x4fc0b681a91aee 0x19c43bd81331322 0x63c518878107ce) (w 0x297c5f583f113be 0x350c4aa8bc707ea 0x74c0e4840481af 0x18263bd8599102a)))))) (q (q (q (w 0x154c2fb81e70c45 0x140c34080dd196e 0x98c1b38b830cfe 0x182455588e91a0e) (w 0x255406b81b700ea 0x4cc5028a571a86 0x2fac1f889df0ce2 0x2f1c1fa8a5f1812)) (q (w 0x19f431f8a7481af 0x28a400585950c2a 0x2fac1f889df0896 0x3764aa80d7047a) (w 0x23a420d862f1555 0x11ac5f585c50942 0x6ec4aa80d7047a 0x2a644ef813301ba))) (w 0x1bb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,445696197539148818959743483933),(2,17614035677211269650723988750433665028),(3,1491011),(4,4949442797771027083831316274978868),(5,990910129817165977),(6,436899747228540953),(7,9224444015624163000482),(8,1805979735667294212),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(23,99512312578073),(24,968391029953863732),(28,3726548558659912269829),(29,47830433693703),(35,990910679572848773),(41,47832446869511),(42,58337681405930114869616793),(43,563013731270139949),(46,3874331461133279643048694012690457),(52,126455515504783),(53,15089860038491833032708),(60,47830903496711),(68,35735805788177),(69,968391029953372212),(76,10201727113),(77,131954281685136),(78,17614238573113873849913672600012554271),(80,19949194611138482535448580),(93,8052572228991956614139932133441540),(94,8301994186211859808392),(96,66525151658009),(101,74357461319992923332534415),(104,113260906021007),(107,76170296588527717703688316),(108,118211795476633),(109,468427692124086289),(110,5111702074599170558600013987938359),(121,62871780468309880617443461),(122,12886237208),(123,8043721781722404519988),(125,991299),(128,9076798003793396162710),(142,8191345248066774179987),(149,1544873000517713336779409091371048863087632280382740029470),(170,14647246270964298932228),(173,139102516093015),(178,9002984002601855647876),(195,6715326495144419672197),(202,76473081297118850762317849),(203,30238717452295),(208,12080119860),(209,9187550532977523703905),(215,9187586561773535666329),(222,106115691282553),(225,563007134804353069),(226,534844504499920685724407857180),(227,121510062096436),(235,110621177075235400071102534),(236,8523368657784918950023),(238,995397782834733202),(240,8892344073304956895284),(242,1080948026832748574),(244,1013428127954034847),(245,71939609487087990285262993),(246,14499438108649850052614),(248,72845418376549429549342860),(258,544751954487240799467821211788),(262,105564056264806),(263,139102651064483),(264,534854477731978009061391564837),(266,468430991934496847),(268,9187478468785342161058),(271,67405731727066671241920652),(300,68725986533393),(320,1013398437112578076),(322,68010268698602297355378833),(327,74355837817346209910931618),(328,35737148063773),(329,9261364524271848161428),(330,544758907138607916221928480804),(331,33551602609416438540681262),(335,64381314096050316964773913),(342,9187437916595204333700),(343,123704857116804),(344,119860593524836),(346,623988277804270926111609954452),(347,12081004709),(348,11544076420),(349,11074043957),(356,468430989786751023),(357,468430991934283783),(358,262470492369517728868474404903),(363,100067236438150),(364,144295842289544234200470197633010444263441),(365,126455515504774),(366,31434469625427111461429256),(370,548888),(375,307041169708493862060008423452),(378,1139534415213011092),(382,32038858770779428822024222),(384,76171329606201894363226164),(386,1012666085185398941849200246788),(388,1135012671898640540),(389,126455045546118),(390,9334786668309637005398),(391,69521536486930945859100822),(392,102266259734690),(396,4612235521357964099629),(399,74357719601440902302056625),(405,343035201771718873675923482211532640100407),(406,5111761502976050173715964948095124),(407,9076622342514455814294),(412,999917329071923353),(416,4353900032386247680047),(417,8032106581893267862889342724923406),(424,8818399452329718177942),(427,86321931657350),(432,292764215503224849),(434,292766964148076561),(436,66498890031614532596768916),(437,544759509646406076895413239941),(442,9039877491847041835158),(445,1071984270166769830),(446,60480052568119),(453,163425616602537183589726994436),(462,65289853441461269392728214),(463,32988905898004),(467,3318039),(470,23020401604737540198315620657471747687005775388702),(471,846777897163456660),(472,959372835650035865),(476,828761848849604741),(478,2535588434584542493986801569816580),(479,7121289988698641997972),(482,34088551759894),(486,819741999438700567),(487,1135012671898681500),(488,7674552683927042113669),(491,32038969482771267695296521),(492,855785096552431766),(495,9002961468658854166676),(496,9076653869361651949718),(498,1108013067185864867),(507,9187586561773334364313),(513,531458295094239254),(514,5111771402567281864138860839272596),(515,262462330902642123870004674578),(517,105016045478050),(519,188588245636651402721291435437086659696840638567555159),(522,9076897086833086128283),(523,7969880750134456926341),(531,563013731270221853),(541,37782842856461102850752541),(542,436900846203305999),(543,9076883578784056918182),(544,869298644079460514),(545,869298643609600157),(547,53332622827552),(548,626464157218677831915835392145),(549,436896996973273119),(554,8892371093253319286929),(555,9224371956382870790301),(556,59928820097061),(557,292188910518474554870438731826),(558,37783433413497283649462305),(560,9002984003701568995476),(569,14462535618802949144606),(570,126457864577158),(571,869299742987010207),(572,105015642783865),(573,436899197472735261),(576,51682885550102),(578,549700692145365843257385468049),(580,105014904504479),(581,8523220018653901873302),(587,17614238573116594006839822205619388460),(588,864790092891242603),(589,563003284902903825),(590,68725986926624),(596,53803323994527478711566364),(597,110621177106760597462433830),(601,292766964819157017),(603,80273342496835),(604,262474118076966323544475885574),(605,33249297426088228964261943),(606,1080969476370210990),(607,1121523864859762841),(608,887298196832829572),(609,896305396087570564),(610,950348591616016516),(611,124804368744580),(615,1459221259950268420),(617,13691822212),(618,63475357754257671850197139),(621,2150158270771006118240178636439596),(625,262474421489161483201370275844),(626,8302003193961137995806),(627,9076870067983295602854),(628,57179973910553),(630,7822243730107432747140),(633,544996034964373574),(634,126457663250566),(635,126458401448087),(636,9224453022822880764006),(638,1121517267924459668),(643,1121500773102297223),(644,1126030763625996447),(645,1139534415213011140),(646,1121518367436087446),(647,436899747228819487),(648,144296839149656702550584573363150118862852),(649,15053020595190753755202),(651,923326993851793540),(652,1008928926440464542),(653,4612235521360380043309),(654,932334193106534532),(656,2535563673064706714421764238442528),(657,986377388634980484),(658,66498779238544706290983045),(659,7933032301282316247190),(662,563005484933021749),(664,562985691710226461),(667,74357424408493128934940878),(674,14647106643980540108804),(677,954863736585379972),(679,31133566502751391032377410),(680,108312969494662),(682,88859885123839427149365254),(687,7637744768020833730696),(691,1076479072627450006),(693,2150175605558518093897895155974188),(701,262472305868950137102397882384),(702,14647012045845893816324),(705,1787965337627672585),(712,15100969012),(713,57177154953221),(717,66196547657539709675143308),(718,69823657410009289765077124),(719,41874353377075499425344245589978677372),(720,436899747228540957),(724,12080382004),(727,990910679573102740),(731,9261364524272049627284),(733,60814574389015793709663100909742833734),(734,436899746759172127),(738,53330676531217),(741,33551602609416438540681255),(742,2454434025279486026121456887504902),(743,17593863946245),(744,123709488275606),(745,999917878962077846),(747,62870636594538024132509831),(748,562979093835128857),(766,1108016365452378302),(767,12953501750),(768,164714279199478351238307587385444461125654),(769,132503231266868),(771,5111721882547674288205326105936020),(775,7859141737249454194841),(777,1013430877135978650),(785,307041169708493860410606764060),(788,1139532216055480416),(805,531474789647507481),(806,122407650373614628820762655),(807,262472306053458110236139733022),(808,4464404830053617360918),(810,8523409190731657134287),(812,8117414155484079988869),(814,68010194893606652984156305),(817,604171565363310545109981020308),(820,468430992672604215),(833,343040685466027991641699281211697637982344),(840,623997346814183088106639982782),(842,16980386004),(844,824256599485046934),(850,66527634972710),(853,9335178530960543547549),(854,74357719556396108056346774),(856,64381867651527906635710611),(860,118761551470739),(862,544968543952085012),(879,74357129229057799958372487),(882,66527634972742),(884,4353900023590959742983),(885,76169005104756330701701150),(886,35667149065325183559393312),(887,563013732343971899),(888,8486470664936548933766),(892,1639370194458083372),(893,9261373541367915528358),(894,14905446628856040955953),(896,138554573168812),(897,1135026966690889852),(898,8117535783463230546077),(900,201218077802542),(901,201218077605934),(903,269902968788186869195566759980),(904,8892375605650314944687),(910,5071211539956281692137301686345878),(917,123616502437760015922167814),(918,68726725247036),(919,604179119931864728865178542116),(920,981897982155882520),(921,423386197419933718),(922,117661570228358),(930,563009333828001883),(932,1080981016879767639),(935,1130507972356915350),(945,2150098845719631791801134525636612),(946,55617229331862678143402014),(956,15089733919008555704326),(966,75263749806794122711277593),(967,9187577554574280941721),(971,59927746158624),(975,136901614051380),(977,562985690770677785),(982,14362878038),(987,309520677154868823049275588645),(989,119860996194508),(990,5111763974927156791759565879345288),(991,6678505075586893078685),(995,120410818732189),(996,20771540421461505156066319936027852832),(997,9003002018100078477460),(998,562985691509088288),(999,9335178530960543686844),(1001,53330676228118),(1002,9224480040024209342598),(1020,1139532216055480348),(1025,1751936540138848260),(1026,67102393472023290916814995),(1027,1769950938648330244),(1028,1787965337157812228),(1029,55530035380249),(1030,1751958533056086060),(1031,1823994134176776196),(1032,131951664209972),(1033,1842008532686258180),(1035,544992186539229222),(1036,9187325324955051303060),(1037,1819512527936503857),(1038,309520072507491574996653285412),(1039,3318029),(1040,9076798001594171441305),(1043,616559429417637401563657314452),(1044,3252501),(1046,3318037),(1047,544996034964398118),(1048,8523251546600475189401),(1049,56630687858713),(1050,170161290184004324303859948685046227083286),(1051,262470492037476332793191841836),(1052,3350807),(1053,132505513148480),(1054,3318043),(1055,8191327264458147291289),(1057,3350817),(1058,468429889805164549),(1059,72844459150362295791755409),(1061,3252519),(1062,57177826164761),(1064,118209647484953),(1065,1769972931565568044),(1066,131956026753228),(1067,1783483730447679532),(1068,14352044320389790793794),(1069,1819512527466643500),(1070,1842030525603495980),(1071,58337496812375392591708300),(1072,103910358917137),(1073,83571205996568),(1074,1121514519011123350),(1075,14499618272979467206722),(1076,968380035038994585),(1077,53331615809567),(1078,16980377696),(1079,9076798001594171441302),(1080,4612172464368527114300),(1081,968374537145335967),(1082,170158797841034064484128716721079984373764),(1083,8264573720276410548248),(1085,3252549),(1086,3318085),(1088,55529364168754),(1089,136355616096376),(1090,32038969482772365999022084),(1091,557121078272726585324201902213),(1092,215426654038796652532958543876),(1093,14942340130748496445506),(1094,14647012049144898576388),(1095,14610298737421724516418),(1096,8117540287063797440645),(1097,213862461325358),(1098,8301958157414907936913),(1099,959367336615452819),(1100,57179973926937),(1101,619044377362102366685046128662),(1102,80273342496875),(1103,65289853441463470026653849),(1104,80273342496868),(1105,116558031536260),(1106,56630687973398),(1107,864771401797632064),(1110,391848905400533023),(1112,1134987379439861884),(1115,131951194325124),(1116,33550569483644323670048772),(1118,963850593599782998),(1119,819735405523927094),(1120,1035908187637710950),(1124,67102393593621030745907342),(1125,657604719426961424),(1129,1085495069049110726),(1130,68723839180832),(1137,824258249155092630),(1143,9261130317297867784340),(1148,544994935452770340),(1149,684627416702812184),(1156,32947139744644019507281964),(1161,7969880755084138324101),(1162,14905446628855638130717),(1166,71334740884036637108084869),(1167,1121499673590669445),(1174,604182445769487560017512808544),(1178,64382089111547529435299997),(1183,51682885427219),(1184,711649014467035166),(1191,66497709295870380772401300),(1195,68725651431484),(1196,68726724976693),(1197,563007134804615245),(1198,9187491975735597891741),(1199,544758000333941088814342766726),(1201,4058752127208035762198),(1202,1008886589873487968),(1203,1013427027301343385),(1204,810728206269186100),(1205,14905446623357811671084),(1207,544991083940454420),(1208,463918594066391065),(1209,56631627382837),(1211,14942159953224739758086),(1213,7932964725840985636894),(1214,47832447205383),(1215,544992186539212853),(1216,56631627276341),(1217,68723033915437),(1218,4990067043238593875425662720008349),(1219,454892702778236933),(1221,531472589483352083),(1223,56630687506451),(1228,35667370430758767011749926),(1235,1139511323186667673),(1240,75566866777478066511241399),(1241,468429891147628597),(1248,824258248752439446),(1252,31435650401713008331137047),(1253,1134992872366907445),(1260,563013732344012859),(1265,19275956037725488262696618093675855876),(1267,2353021977261412141442458263388166),(1269,9002839869819446263945),(1270,711647912471830561),(1271,1117012568181407864),(1272,711652310518341665),(1273,7268841412844082880644),(1274,9002984002601856114836),(1275,8523251546600273862791),(1276,60480052568151),(1277,123710025072775),(1279,495453140528414807),(1281,1116972980930379896),(1283,8892330547111032938668),(1289,106113073643544),(1297,57177826041861),(1304,9297992278594801811480),(1308,40545916528959928835857149559910826054),(1309,7181353014),(1310,10779868141053032907237121637466386671757171023876),(1315,2109623158497056375807418296221700),(1320,35737685041172),(1322,490949537008222216),(1324,9297848146914588983350),(1328,292766964819157021),(1329,56631157776466),(1330,6383316631413488566420),(1331,972895731106570438),(1332,544992184458731542),(1333,544759509646406076895413289100),(1334,292768064196567069),(1335,292763114783580168),(1336,531458844581601302),(1337,391847256133115935),(1338,999917878962176150),(1339,9187514498681872752846),(1340,1139528917520195737),(1341,56826191963905616159858828),(1342,954847243776589854),(1343,1040450275608510671),(1344,4353927054535982620742),(1346,67103020796430335752716433),(1347,262472003637517751443241058334),(1348,7121159369465303056526),(1349,68010047062919197062496392),(1350,959366236768223379),(1351,47832447000596),(1352,35666890765864456085987336),(1353,954868684588818493),(1354,828762947891486870),(1355,828762948696793238),(1356,16913014908),(1357,57429843203460139597349006),(1358,84122639171612),(1359,1112492474403037332),(1360,55616454474037645878132872),(1361,32945590051500394952376348),(1362,67103463518288104782012566),(1363,544965795038658580),(1364,522446697188720645),(1365,9297848144166682435708),(1366,53332153065494),(1367,66499000599473590939918484),(1368,68009641311112967805321352),(1369,4503133211751977227388334988443788),(1370,855785096552530070),(1371,468429890140667909),(1372,105007722922016),(1373,59244043621148172366184581),(1374,86321931657268),(1375,17613609744135224044321812649938690054),(1376,106115154485398),(1377,105015844151461),(1378,855784546461073558),(1379,105015642783906),(1380,725163659088871452),(1381,5829873724570430832665),(1382,105015642783808),(1383,55528894283801),(1384,16711352344),(1385,1013428127954018461),(1386,2039904),(1387,65288783381671362859958405),(1388,2040020),(1389,1121527164670107874),(1390,116557896753201),(1391,4464535452035601326102),(1392,436900847075991583),(1393,9297717489193711812632),(1394,90716689006630),(1395,47834259185671),(1396,6789226075725002719382),(1397,531476438914899987),(1398,522450545815232548),(1399,4538421519069932724260),(1400,1121496924677243028),(1401,531458844581601318),(1402,35738288906257),(1403,126457663250575),(1404,468429890140897318),(1405,292763116058705949),(1406,55529901039667),(1407,58035080606268482583429145),(1408,8523224525002509590663),(1409,138000387637410),(1410,544992186539368455),(1411,83015275585544),(1412,1139537711398584407),(1413,8191196629828961018006),(1414,17593863946257),(1415,7859209291242790887558),(1416,2535563673063599873743596844056605),(1417,4503234731298638596562915014361230),(1418,47832447107091),(1419,468429891281559557),(1420,1966185),(1421,851279847053607069),(1422,7084401004151520624668),(1423,16913473660),(1424,2039932),(1425,9002839870919159234708),(1426,468412845562855429),(1427,12685090981),(1428,1035926876180766772),(1429,16644579448),(1430,9002839869819446468756),(1431,14647246270964298858500),(1432,563013729055580196),(1433,9076811516241478590662),(1434,1121500773102297238),(1435,864776896871931929),(1436,563003286043729945),(1437,9076798002144061571207),(1438,391858252256043033),(1439,262463238002862224959869075460),(1440,9224480053219691053215),(1441,1108016364915245215),(1442,9335133486707193880597),(1443,9076766473646993825942),(1444,53332152672281),(1445,122406174350330066272141318),(1446,7674732831760427630725),(1447,531454996156563478),(1448,531476439183843350),(1449,119989097627475940590428178),(1450,531472589483565078),(1451,113260906135695),(1452,2147688470),(1453,16711581748),(1454,2039872),(1455,1080985420899664029),(1456,238708374114467845),(1457,55528894283784),(1458,66498779238544706425299091),(1459,1108016365116547231),(1460,62870636653085369849487502),(1461,73752592523254898730729629),(1462,4612208486565724725268),(1463,562982942461566996),(1464,562985691106394132),(1465,72845455256526777146785932),(1466,562985691710398496),(1467,2147688468),(1468,9999482905),(1469,4353724365611360108575),(1470,4612208471721847963684),(1471,562985691106394148),(1472,65287861030954679141539975),(1473,53330676514833),(1474,53199193175658590463164552),(1475,5111711971772587458231506138464396),(1476,65288783476248604302254213),(1477,7084252354570109820981),(1478,57177826181145),(1479,16712114228),(1480,1080963426908545158),(1481,20856405592772658119983110),(1482,932341340871843994),(1483,72845455265533977341075592),(1484,963857191877664901),(1485,66497856833787026402869393),(1486,69823804902881143901438114),(1487,4949442797770067979259518156611717),(1488,53332622434321),(1489,468430992404308006),(1490,7969822193993922060423),(1491,5111523784332700093370217372286984),(1492,8818075149170712821798),(1493,609136019573626447386241278105),(1494,9076870067985174544455),(1495,14610298723676822274079),(1496,71937838568131166416920721),(1497,8523251547150365376687),(1498,619044376771883155458056511638),(1499,56631157776406),(1500,73751264213560905472090245),(1501,614092917739292799554212782148),(1502,9298127371192272715900),(1503,63778453209093),(1504,846777897163235461),(1505,138552693170293),(1506,131955757473863),(1508,1013430326977274009),(1509,522446696249237523),(1510,968391031027835033),(1511,15571148963),(1512,57181114761233),(1513,16107118697),(1514,37222603098597377750967094208105644168),(1515,4353927054535982506022),(1516,702645111263600673),(1517,9076874545743393079471),(1518,468429890946179080),(1519,959366236432547868),(1520,8523251547150365401238),(1521,170160459457170822209419565555640969838636),(1522,963870386419851397),(1523,6789226077374270161046),(1524,66497856797758229383905413),(1525,16912449632),(1526,56631627538470),(1527,100617461948569),(1528,468429891281420293),(1529,119688268350334854356123680),(1530,117659958976631),(1531,73752444949314401802985605),(1532,7121271975399778410649),(1533,4058752127205888016406),(1534,1351821),(1535,299617156619224854710991396871),(1536,810733703222796349),(1537,16912425077),(1538,68723839049745),(1539,98964167532596),(1540,138546787590249),(1541,562985691240456221),(1542,1126026915335233695),(1543,7047444454062500708488),(1544,9002857885867424759941),(1545,4280113056093489889316),(1546,66497856883338167377436820),(1547,4612172464368527310884),(1548,262474420603587145679784525828),(1549,869296994543485073),(1550,14647012062339038109700),(1551,7822234725107067043972),(1552,1126035160665809055),(1553,19949194611137382822494212),(1554,17594132406277),(1555,56631627472951),(1556,436899747496984607),(1557,959372835784401053),(1558,35667149065308140927901734),(1559,136353804632183),(1560,968373436358566035),(1561,212945636025492529259076435972),(1562,927837191354343567),(1563,981897982155816976),(1564,968380035039142047),(1565,47832917008403),(1566,515045321926098099812703469702),(1567,72845455265533977341075596),(1568,604184562607310149860105363604),(1569,1135033558257049705),(1570,67102393472023290447011975),(1571,4353895527688920752160),(1572,55616491376532992417734791),(1573,73752518749803148616515732),(1574,73752592536779443454517405),(1575,4612235521359776063533),(1576,1013429776952729733),(1577,549710363957796167558068674705),(1578,247715573772001288),(1579,522476937315917860),(1580,8855419053362740609158),(1581,552184128157874140629813043340),(1582,139627533044989960),(1583,53199119357155448965939336),(1584,468427692862652424),(1585,563003286043754525),(1586,122609976639518),(1587,47832447213575),(1588,1004420927289032734),(1589,1022438075987951764),(1590,138546250604604),(1591,563016480653467693),(1592,391848903789715464),(1593,7121289990349184696480),(1594,968375087236792479),(1595,563003284097703961),(1596,534855082711522775972787028022),(1597,1613965),(1598,66498779337639292866658461),(1599,68727262240860),(1600,9261364504478491115668),(1601,563013731270230075),(1602,1126030763626258622),(1603,9076798001593969074199),(1604,53332622811168),(1605,8191322758108935544991),(1606,1121514519011033236),(1607,74357498236005667501949062),(1608,32038895664264827462058000),(1609,144296838723706290810476723457673614475268),(1610,1033125767164584837124),(1611,138554639351872),(1612,16912449600),(1613,725166961448943632),(1614,19608263106005427629073704767505768452),(1615,83017289097254),(1616,66498484090639526938181777),(1617,727940178934492596553448996869),(1618,436884901674221599),(1619,8265145769249180598430),(1620,118780872923779590154469442),(1621,57180443672583),(1622,563013731471810620),(1623,562985691508899871),(1624,56825896815999337094086801),(1625,7895918079571503816727),(1626,35667148849124362691067940),(1627,468427692728123400),(1628,1004420926617862174),(1629,1013428677844287623),(1630,468427692862636064),(1631,563007134804754509),(1632,563013731270271035),(1633,1736897),(1634,10404369013426366930965),(1635,977398225181523992),(1636,35667149065323536439697440),(1637,1139537157682937943),(1638,463906499438460975),(1639,1135029716073283614),(1640,1639378441399312433),(1641,860252403705200678),(1642,4280131071041889673284),(1643,4280113054993441464356),(1644,609138438938087832522307698696),(1645,136905305563289),(1646,1135012121739755550),(1647,4353900032388126875727),(1648,16980287575),(1649,1015872),(1650,53332622712849),(1651,5030592243528567713122289458528404),(1652,7674638256168252850309),(1653,562985691106377760),(1654,8302034750497363517593),(1655,136905305563160),(1656,563017030878896181),(1657,131407076188294),(1658,981886983952621719),(1659,11953958589105315053572),(1660,53332622385169),(1661,9187451443338951557268),(1662,1004367593928802374),(1663,453134114714347076972068921366),(1664,262463237744553761983627837444),(1665,527425932573040667241065750621),(1666,1080995314088116368),(1667,1134986279256858705),(1668,7969822190145161560199),(1669,1008926177124515936),(1670,609138438938087858917432672390),(1671,9002839869819446263940),(1672,62870636653085369849487496),(1673,8117553797861740028052),(1674,7859159753297432559769),(1675,436896997979987999),(1676,55616491367525793297211525),(1677,52896666541324006669254792),(1679,14905446628855973863456),(1680,91816133959767),(1681,609123930094064865856539369559),(1682,468427693399597124),(1683,74357424264358697190703278),(1684,8080529675635695755414),(1685,477902286077402023408285507729),(1686,563016480049299507),(1687,563003285842878496),(1688,4612208486566060204064),(1689,55528894382100),(1690,4279937388216808874004),(1691,544969643463712790),(1692,119687567288493311217205314),(1693,138546250604636),(1694,73751743860435318383739014),(1695,9003002018649834406021),(1696,9187469459386929922181),(1698,436896996973273113),(1699,9076870067985173766183),(1700,74357461301979076927676551),(1701,8302025742199402438809),(1702,391847256133115929),(1703,9076870067985174806567),(1704,554009278781251606),(1705,74357129229057803783684231),(1706,68010268680583500598075549),(1707,12080578612),(1708,495453140528185399),(1710,62871706577752443885592712),(1711,72845344589573134576918664),(1712,436884902144081949),(1713,9187437930889862357145),(1715,468400752075808773),(1716,562985691710218269),(1717,55528894365704),(1718,563003286044024861),(1719,67405252188283597323616392),(1720,7084364911025018093592),(1721,12953485364),(1722,4501284810151336271898),(1723,9297875169613139968124),(1724,9076901588234025877654),(1725,9298194909239939096598),(1727,7010591510957521100935),(1728,468430989786742792),(1729,6678424000340991131676),(1730,563003286044237904),(1731,14905446628856175190060),(1732,1080952431925788700),(1733,35666521727382599151853590),(1734,36876591452319023966339091),(1737,15033966688),(1738,1581152),(1739,544992183452041224),(1740,436900846203306001),(1741,436884902143983641),(1742,563009333223759925),(1743,2150158270771006118245676999958572),(1744,554006529867948068),(1746,531458844850053158),(1747,14905446628856040955950),(1748,5756032705080064180249),(1749,262474420603564631530274086916),(1752,725163654659670032),(1753,562985691710447648),(1754,5608458752490387791896),(1755,15089936610131060293671),(1756,262463237744594294381683556356),(1758,15089828501747556081668),(1760,4612122903329531928601),(1761,549707644132933932576710770832),(1763,17614096554156082120668585983056642079),(1765,6678405983748827086872),(1766,16913277052),(1767,1843324),(1768,8523220020303169265814),(1769,8264965591174996852832),(1770,4503148070659668846165739286274198),(1771,37783285817035493674246214),(1772,62870046294220767264604295),(1773,56825896815999337094086789),(1774,9150301217023463555192),(1775,53332488495121),(1776,391843406298685460),(1777,1117015316825890936),(1778,5645383803774993989662),(1779,55617266207344130883035289),(1780,2150175607069896720337864199553028),(1781,1013431426018943123),(1782,59243748473242993550229637),(1783,65287897906426778783719557),(1784,72542338402953469779714071),(1785,2150158273491163044391430960373764),(1786,144297005587169337887797071298041693143044),(1787,2393586795864289474980583875788822),(1789,391848903789715476),(1791,56825601668094157741260933),(1792,6862963503626974257287),(1794,123153423343712),(1795,10939736169),(1796,8264843959344669401113),(1797,91815999348744),(1798,2150098845719558045365482201071620),(1799,53330676228116),(1800,2150158270771006118239079124811820),(1802,9224412490428382109855),(1804,1004404982089474194),(1805,57177826181127),(1806,74959046177398833338679416),(1807,544987237797478470),(1808,544991083470569508),(1809,544987237797478422),(1810,563017031751532604),(1811,67405731997284298554245260),(1812,604180027954741832650679566484),(1813,1035926878462746676),(1814,8117526774614708363417),(1815,65894058146376852752597022),(1816,8855261411980069748766),(1817,436884899660726280),(1819,40878588655868442544069124346850099359),(1820,122105418783585388640698400),(1821,1139529467276009619),(1823,1677901844),(1824,512564606734553706001419346056),(1825,14027366532),(1826,522450546083667988),(1828,423386197420032007),(1829,292763115857379348),(1830,16980574328),(1831,16980017204),(1832,57178967015441),(1833,73752592545786642441011348),(1834,887266307975118901),(1835,436884902144081945),(1836,1022438075987558469),(1837,1747451636101980164),(1838,468418896635412488),(1840,2150150837085366486082543669100548),(1841,1033125766064871882756),(1842,609136323133350497794323972231),(1843,8265100695865148883040),(1844,57177826181137),(1845,1013429227532525654),(1846,72846377607241261506461832),(1848,7181500469),(1849,55529364185141),(1851,531481384569970710),(1852,9076870067984973611171),(1853,468430992404308023),(1854,1139542661952872654),(1856,864796144030818462),(1857,436865108451442696),(1858,8781505959783715422247),(1859,32038895664264827327799312),(1860,47833118138393),(1861,56631627538487),(1862,56630687752217),(1863,65894242622850078675615876),(1864,391843406298685448),(1866,56631157809239),(1867,1639370194458026028),(1868,262470492037476332793661702193),(1870,53331481591837),(1871,35738289037344),(1872,35737819275296),(1874,8892168410377017901201),(1875,65965332877622918834555750471885332501),(1877,1139528366354800704),(1879,15089828501747556081673),(1880,29139205824517),(1881,4990022472863264538348699038982152),(1882,2150158270771006118226982751887364),(1884,711647910324084761),(1885,864777999537676313),(1886,74356280566225577106915463),(1888,468429890140889113),(1890,9076870067984168173734),(1893,1010196854899879905402200621122),(1895,47832447057945),(1896,436884902144081951),(1898,604170356437490926630367404093),(1899,16711950548),(1900,4612122915424360980509),(1901,954851642225926160),(1902,7895918115861831000198),(1903,170158797841034074156715995874217788031020),(1904,35738154639377),(1905,2150158270771006118244577152737324),(1906,1139533859148005463),(1907,4612230989719984816164),(1908,1004420928095289396),(1909,1139528365549494324),(1911,1002763471934474052089535889474),(1912,72845418304491284816035976),(1914,544986688310140998),(1915,21442624430087),(1916,609133602644441471966393925657),(1917,995412629462950021),(1918,6936696433976968110220),(1919,562979092895604761),(1920,20771641897887240607030760332249473046),(1921,4612230989720119058468),(1922,66523675000857),(1923,170161290184081083235535242104591622602781),(1924,563003286043746333),(1927,73752555643291296035217556),(1928,990910679572979859),(1929,29140346839060),(1930,1135030266232430748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271c518838d1c51 0x1dec099818f01ba 0x39c1ad84a481bb 0x181c4ef80d30a76) (w 0x3c5454c828d0612 0x106c5fe804703f2 0x5cc608860f0aa2 0x271c52c838d02d2)) (q (w 0x2fac338877b0266 0x3740d281a7047a 0x106c69e41bb81ae 0x28a42508bcd02ea) (w 0x2fac3bd81330896 0x255411e89df08d6 0x6ec06b80dd034e 0x187c77740dd9532))) (q (q (w 0x69e340867f0bee 0x15cc0ddc47b106d 0x245423481a70aee 0x1294217841f0b8a) (w 0x8f45f58a0514ae 0x277c13583671266 0x37413988e904ea 0x2fbc4e340d781ae)) (q (w 0x28a206bc0dd01ae 0x35e06e80d701b2 0x69c1ae85710375 0x245474e84a3083e) (w 0x37612d8d610522 0x4ae60483ad0255 0x2a42cf84890471 0x374499812b0146)))) (q (q (q (w 0x295c0ddc5c511d2 0x6b40998991140a 0x112c4aa81b10366 0x28a40c78a3113be) (w 0x297c5f583f10bc2 0x365a0f3c0d70bd6 0x201c429808706c6 0x2c542ab870b1166)) (q (w 0xb1416584bb1746 0x1e4452681f989ba 0x295c0f3846908ca 0x28c42f08a29140a) (w 0xfc460489df031e 0x79e06b85eb14be 0x7e6232846903f1 0x1c0c5e880c711d1))) (q (q (w 0x3882146c5290996 0x24fc40783c30556 0x16343208ae70b8e 0x13642ac43ad8efe) (w 0xeb441b86450ae2 0x28143848a43051a 0x217445d80b91812 0x297c225895514ae)) (q (w 0x361c3d8846508d2 0x29343488b030626 0x295c4c884630ce2 0xb5c68640b993be) (w 0x297406180c70e1a 0x32c05c836711d2 0x7e452686910eae 0x281452b84630472))))) (q (q (q (q (w 0x112c4aa8c090ce2 0x6ec52f8a2913be 0x26445028a5703ce 0x6cc0d683e70266) (w 0x277c22589550362 0x1784514818f1462 0x17ac52f8beb07e2 0x264424440b981ae)) (q (w 0x183433687028377 0x2a42cf81bb1536 0x24cc09580ab0146 0x295c2e280dd11d2) (w 0x6cc0d68133140a 0x28c44ef844b12aa 0xfc42f08a29031e 0x35c2f58a5f17d6))) (q (q (w 0x2ac09540dd8172 0x15c430c88368257 0x24540d382910cfa 0x2345d341bb84b6) (w 0x6ec499812b11d2 0x19b433287030a52 0x18fc06e846908ca 0x277c22589550172)) (q (w 0x28c41f881ad0366 0x4cc0c78a0514ae 0x28a42f58a5f17d6 0x6d205cc0d70bc2) (w 0xcac1358d77081e 0x28a4099844b12aa 0x2fac24a80b90bc2 0x37606b85eb14be)))) (q (q (q (w 0x6d40d382731a0d 0xcac6bb840f122a 0x24cc12d844b12aa 0x28a40998a0514ae) (w 0x2fac24a80b90bc2 0x37406b85eb14be 0x191c6bd40dd9932 0x2b1c571813f1766)) (q (w 0x63c4c8893515d2 0x17845148beb072e 0x271c1c68b2d01ae 0x1dec09980b901ba) (w 0x9c59788568257 0x296423683630c8e 0x12842528ae3027e 0x277c1ff825b15d2))) (q (q (w 0x4ac4998a9908be 0xe3468a8b2d0836 0x1dfc05c80dd138e 0x17ac2f08a5f1452) (w 0x4cc3bd8beb01ae 0xe5c0c7899114ae 0x35e1398c488173 0xf7a06ec7471901)) (q (w 0x2e450c412b8e96 0x69e2358af48173 0x6ee4bb81430331 0x79e3b486c319a9) (w 0x2e3201cc09f0071 0x2f8a04fc81b1b72 0x26b439687670842 0xd8c1ae87e108b2)))))) (q (q (q (q (q (w 0x2e3465b89a905d2 0x176c26b80c1011e 0x2bfc33e863f0a9a 0xaf44cd85950116) (w 0x301c3cd8997134a 0x7e64d58261092a 0x2ec02e8643111d 0x26940fc83d9152a)) (q (w 0x15340c783fd132e 0x23c65b849515fe 0x176c26b80c1006a 0x18fc5bb80f10b2a) (w 0x4fc0458c070cfa 0x9844d5899b0f26 0x534407809e80bb 0xd4078805d1326))) (q (q (w 0x176c26b80c116ee 0x34c4660867d0c7e 0x26944d58767180e 0x165409f8261132e) (w 0x1764cd87930116 0x177c7748b7913e9 0x165402e850d0ee6 0x17609f82611336)) (q (w 0x22e0cc8eaf033d 0x2a7204fcdb71175 0x2ee33d8a390c42 0x2ec10a8575052d) (w 0x1cf42c689ff067e 0x265c4d28a631746 0x2ee3c184dd1336 0x5363c1873d0b75)))) (q (q (q (w 0x1f044c987a70a11 0x13fc01685330a8a 0x219c30e85750a06 0x265c4d288b3116a) (w 0x24e432086450c7e 0x75c4d0402d8c8e 0x191426e8707005a 0x2682016c7671346)) (q (w 0xb44ff41f98d1e 0x7e46ab8eeb135a 0xb636686a10b72 0x15d428141f9914a) (w 0x22cc45a88670b06 0x191432081f9029a 0x13743648997134a 0x172a0a6c8f3131e))) (q (q (w 0x272435182150aea 0x12045d1873d0b1a 0x265c4d2814d14c6 0x137447986c90efa) (w 0x160c72e8502829b 0x1c2c45988b510ce 0xa363f6899e83f3 0x171a14bc4c90181)) (q (w 0x1ce43d487ab147a 0x1c344fc89a28657 0x256c28243ad8e0e 0x136463043d98996) (w 0x2d64130860287ff 0x1d143498554881f 0x3274195884f0e86 0x265c4d2880f0716))))) (q (q (q (q (w 0x1dfc0c7814d0eda 0x16444cf83ff07b2 0xba2195c6d3011e 0x2efc155868d1a9e) (w 0x16fc195438b8da6 0x103c0a281510b82 0x1db426b84df0716 0x1e444d4870d011e)) (q (w 0x267c0c7814d1346 0x15c4146432b8b22 0x26942e1858d111e 0x16a2207c77f132e) (w 0x265c4d2840f1a72 0x132c04785031352 0x15ea207c6d31016 0x954128854d0b1a))) (q (q (w 0x53c08d84810b92 0x20a4404803b00f2 0x2c5c28184cb081e 0x26943bf898b1016) (w 0x94604786d3132e 0x103e3c38b550791 0x349a20fc4d10b5d 0xdc4752442f97b6)) (q (w 0x145428f863a88bf 0x154603c88128a1b 0x4fc0a8814b0ec9 0x15ce36a88988ab3) (w 0x2dda2bbc0a916e5 0x9847838a911846 0xbdc6608591133e 0x135c19584df0716)))) (q (q (q (w 0x2694047825117ba 0x1b443b3877f132e 0x3bac4d689a90e1a 0x9464ce8b5b1356) (w 0x2fc2195c79911e6 0x33f43ee459f810e 0x20722d4c7590b16 0x55425282ab099a)) (q (w 0x15c4445888f1036 0x345c6578c890c2e 0x1dfc323824f0a1e 0xe2a2ddc6d10ece) (w 0xe2e2cf808709ae 0x1e6435f875f0d31 0x3b407b804c8b3f 0x25a404980a31c82))) (q (q (w 0x2a7444b826b0f8e 0xa07bc16f122e 0x3bac4d6899d0866 0xad2001cb5b1356) (w 0x2a7407b80ed038e 0x25a4051809304d6 0x13207bc917112e 0xdc415b8b870b4e)) (q (w 0x24c05181c501ee 0x25a41358a9d02de 0x39a207bc917112e 0xb5407b88cd06ce) (w 0x387a07bc495057a 0x18fc02784811112 0x167c3ee87d509ae 0xe2c00180f70e9e))))))) (q (q (q (q (q (q (w 0x26942dd893902de 0x26743cc83bb132e 0x63c77589ad0ece 0x26a4386832b051a) (w 0x2d6c4d586d11336 0x26c207bc9a90c06 0x26820e2c3111606 0x1745ac40f781ee)) (q (w 0x267c6b9899504c2 0x17601888f30fda 0x71e4d487e1135a 0xa362ed86b30fb9) (w 0x266a15ac7af1001 0x148207bc0f7038e 0x191c251835d195e 0x26b42c8899f049e))) (q (q (w 0x266c0e3899d1dd6 0x26ac1898997134a 0x123c4ca893916b6 0x3dc231847d08f2) (w 0x37ba07bcb5b1356 0x191c5db41298252 0x4fc0b78939056f 0xc44ce80f71346)) (q (w 0xadc4d1432b9336 0xade4cd8031133a 0x2d6c4d58e2b19fd 0xadc49c80f71346) (w 0x266c018899d01ee 0xc400142b78656 0xb433e459f9336 0x5822ddc0f71346)))) (q (q (q (w 0x298c41c80590b1e 0x15d433b85131746 0x26942dd86771d2a 0x3dc4d183bb132e) (w 0x23cc4cd8031133a 0xb433d41618ae2 0xc44ce82b71346 0xadc0b080f71336)) (q (w 0x23cc5ad89ab1c56 0x153c4d0402d81ee 0x18744ce89970ae2 0xc477589ad0c2e) (w 0x5865ad89ab1336 0x1d3434c8d211341 0x13fa15bc0f71346 0x16d405d84c90ce6))) (q (q (w 0x2ca415b802d0c2a 0x24e42cf8a9d1c56 0x26b44ce80f71346 0x26ac4cd80311dd6) (w 0xb6479832b16b6 0x267428781611a2d 0x23cc016899b0062 0x1a02016c0f71346)) (q (w 0x188421980318f92 0x266c0e3899c8177 0x267c016818f029a 0x3dc4d18b5b1356) (w 0xcec354402d8b22 0x1df41a084a3066a 0x267407b8b28829b 0x5864cd802d0b2a))))) (q (q (q (q (w 0xa240db85a50d15 0x2f448b8c05119a 0x17a42ca8eeb135a 0x15ea05ecb5b1356) (w 0x245c6008c05195a 0x153429584c912ce 0x2f403a85030a02 0x26943658a630c7e)) (q (w 0x162c07b89a3132e 0x3bac4d68767133a 0x19c45ad89ab0b2a 0xb42cb89a903c2) (w 0x229205ec1611336 0x3dc4d180bd027e 0xb42ca899d0b16 0xff42ac40bd9336))) (q (q (w 0x162c4528761092a 0x3dc4d1899d11e6 0x2f44cd802d0b2a 0xaf45d440bd96b6) (w 0x191c49c86990a12 0x229409f8a630c7e 0x268c3be86c909ba 0x162c3b0875901ee)) (q (w 0x266c0168595133a 0x2d6c4d580bd133e 0x19ec29787c0805b 0xb40d040bd8c3a) (w 0x3de234880c805b 0x2b7c7118c6f1b0d 0x68630b8cc082c3 0xffc1ec8db9111e)))) (q (q (q (w 0x4fc0da807517ba 0x24fc404880f02c2 0xf620b0c2c30ece 0x15140da8d3900ea) (w 0x163c2e441c7827e 0x1afc28d84d71b72 0x119434887570f4e 0x18fc0e383c908c6)) (q (w 0x1e0415e83bd02c2 0x1d9c3c8838b0f6a 0x1cfc28d8ede82c3 0xf2c23284690e76) (w 0x191432081c7078a 0x206a0e3c7670f02 0xf6417585130342 0x6d4407807507fe))) (q (q (w 0x1ccc09f815f00d6 0x2a740b08b15038e 0x9441c588f304d6 0xc4d189170f22) (w 0x265c4d28e8b075a 0x112c49c83f90ece 0x26544cd805d133a 0x2d6c4d5899f1ae6)) (q (w 0x26a44d0802d1326 0x26ac72789ad0daa 0x724100400396b6 0x17612d80ba805b) (w 0x20d2001c7ed0005 0x1ae2598149048e 0x26a205dc6310509 0x159457b40038006)))))) (q (q (q (q (q (w 0x68615f8cb482c3 0xa0e3c4390d79 0x113c00141e18882 0xa162f885b284a3) (w 0x25f2144c5931845 0xf9c59142b798ce 0x5b46f2432b8e96 0x103408143358416)) (q (w 0xac418888a10b2e 0x8c406380c50186 0x1044188410392f2 0x31415884570677) (w 0x2a44bc80c7045a 0x984252422d8156 0xeb633682b08717 0x103611b83bd8f8e))) (q (q (w 0x28c0fd8103045a 0x2ac0f9826d0152 0x40e05489790912 0xac206fc0df0ad9) (w 0x7ce31581f5172a 0x1c6c1ac80e10ad9 0x7c111806f00da 0x3140f98b651142)) (q (w 0x2ac051810304da 0x19406f41f5839a 0x1cc2ad80ea81bf 0xd341aa834701be) (w 0x73400f81f50472 0x7cc5b282031142 0x40c05180ab04da 0x18ac55740df818a)))) (q (q (q (w 0x2ac1de80de83e7 0x1224336823681bf 0x37c18881cb03eb 0xac406380a912f2) (w 0x2ac136810303e6 0x2ac136840c81bf 0x49445080c303de 0x25e424480a301be)) (q (w 0x283206fca0d0152 0x18dc5064103824a 0xac43e38a0c83df 0x40c10081ef03f7) (w 0x72406f826d018e 0x14ec2ae82b0845b 0x804205860501d2 0x8cc081897903fe))) (q (q (w 0x72406f826d045a 0xd1e2bf8dea845b 0x6721a6c47f0885 0x28ac1a689d304c2) (w 0x38c0748075068e 0x3bf44818ab30402 0xcd4115822f01f2 0x9b44bc822d027e)) (q (w 0xeb2115c1c901be 0x31c0fd422d8c0a 0x7bc136822d046e 0x37c13680f90402) (w 0xac20fdc22b0392 0x31c11a860503de 0x7be13681c90462 0x7ec0f781030401))))) (q (q (q (q (w 0x8ac0e480df04da 0xdbc23b88c88207 0x76445b41ef9836 0x8ae316841e83f7) (w 0xa116c17503b1 0x6945cf422f91de 0x183a0d2c77b0356 0x22da158c38d07ce)) (q (w 0x22da19acd0f023e 0x28521a3c137024a 0xaa4780434d82b6 0x1bec3ee43558f02) (w 0x1e4c3308100875b 0x10e43108d2c8203 0xd3452e43bd8bb2 0x10361c28d8c8817))) (q (q (w 0x5f60c2817d116d 0x243a0c2cc2b0005 0x188449044118172 0x110e64486228883) (w 0x286a227cccb143d 0x199455244579dca 0x11fe39d8cf088ef 0x1542259c271170d)) (q (w 0x31e22a8c1110212 0x15662ca81650242 0x156420b81311919 0x16542f5877303b2) (w 0x105e218885c83b3 0xa5223fc47f0745 0x185429642958552 0x24ba2adc2950ab3)))) (q (q (q (w 0x276c5d98b1b1ada 0x1f7c05c87eb158e 0x5bc51289510c8e 0x247c5dc8be702ee) (w 0x26244858b01066a 0xe341f487751466 0x15762468bb2866b 0x1fac51987d313b5)) (q (w 0xfa41c685659be2 0xcd619a8a33005e 0x276a2bdcce11429 0x1fa42b245918fd6) (w 0xd7429045659386 0x167e65784a506c6 0x2b646778b190ab5 0x15943f589db085a))) (q (q (w 0x1fa419a8003147e 0x15962bd8a5d1386 0x167e323824f0b3d 0x144c2a8c5510115) (w 0x19fc64486170ae2 0x2df44ed45a58cfa 0x1dc43f585bb94ba 0xdfc2bd8a3f0552)) (q (w 0x1fa419a80030aca 0x5f40fd45659386 0x7660bb81d882fb 0x297421685df0ab5) (w 0x28fc50a86d313b6 0xcd40018565144a 0x7620fdc9c30fd2 0x5f20ecc9c31312)))))))) (q (q (q (q (q (q (q (w 0x24bc31c8e3b1a82 0x764485808f14de 0x7ec50a85df0b2a 0x1fa419a800313b6) (w 0x1fac2b28a251386 0x7ee216855a83b3 0x29bc497863914ba 0x28fc6a08b19011e)) (q (w 0x15962ca85df13b6 0x23c0928a6f125d 0x16542b2817d02ca 0x4963b989db0bbe) (w 0xbf20bec6d30ab5 0x37041ae859f1662 0x29742168c77094a 0x28540928a25032a))) (q (q (w 0xfb448589db04c2 0x1dc415481d907de 0x27f452783350006 0x1fa44e18a3f1466) (w 0x6560178002824b 0x4920ecc1dd03fd 0x189c00c41258fce 0x2c6c10443358c66)) (q (w 0x159677b8a4687db 0x307a2bdcefb1a7d 0x5f22e1c921026a 0x2bf444045cb885a) (w 0x34ca2f5c42d0bb3 0x19045a845f78702 0x181648980028c07 0x2202303c38116e1)))) (q (q (q (w 0x16b2304c381085a 0x187e3b985950bbe 0x107a311c57b02c9 0x81a20fc0191df6) (w 0x18dc05982090436 0x223c37b872c840f 0x1884083819d0b06 0x86e21882f304c2)) (q (w 0x250a179c175116d 0x1f9c519462d99c2 0x116e1c0845a8c5f 0x1302179c2f30b39) (w 0x187c6a08121045a 0x6fa090c59509fa 0x114069858917aa 0x2fdc18484bd0026))) (q (q (w 0x36429e8a7f0c46 0x16540998827055a 0x3d456a86710242 0x5ac2ce41218eea) (w 0x18c76242ad85e6 0xc262cb8f0e85e7 0x1d8456d87170c45 0x9cc6ec45898ebe)) (q (w 0x18e639080ec8b3b 0xa339c7e7147d 0x1f9c51246939032 0x1bde135892e8d47) (w 0x1bdc2198b8311c9 0x2fdc50a46f784e6 0x27ac0b38761116e 0x1bdc0df81b91a12))))) (q (q (q (q (w 0xaa42dd46f78006 0x49437b85bb8702 0x1ed45ae849515aa 0x336c3398ad10eda) (w 0x16ec40846f795a2 0x2d7424a81250dee 0x19cc3b68ad10f6a 0x16ec3b98a148b77)) (q (w 0x1db45778cf08b77 0x49473986728def 0x16ec1fa8003085a 0x25422ddcad116ba) (w 0x2b542dd86738896 0x1f9c09286a316ba 0x1a8e06c8a148b77 0x16ec1fa81211799))) (q (q (w 0x28543da8b5d092a 0x179451f86090006 0x16ec5ae81251216 0x2e72090cb1f0fce) (w 0x1f7c09043f585a6 0x31424882368243 0x1efc58d8cb08b77 0x48c0e485bb0df7)) (q (w 0x73460686fa8247 0x2a43df46fb8f62 0x32ca390c5bb03fe 0x64747472382a2) (w 0x1d2e219892e8e8b 0xf923a6c9771229 0x22dc26186d710a2 0xf96090878b12ca)))) (q (q (q (w 0x68a3aacb3d1435 0x1cd42b187550f42 0x162c3ae85950256 0xf94448813b008e) (w 0x3c44090812509ae 0x4ac3d08c8e8347 0x224409d80470eba 0x68c09283bb0f16)) (q (w 0x22dc36b8c8e87cb 0x1e2c0d183e5098e 0x68e78881250776 0xfd21f2cb370331) (w 0x7458d8453088a 0x2cdc3a584a087eb 0xbc0a883e48ac7 0x158c55f892e87cb))) (q (q (w 0x86a2b1c3bb000e 0x34bc2b1892f155a 0x293c1f2815114ba 0xeec00389db005e) (w 0x3384017421b966e 0x4943f5821b8436 0x343a1f2c6d70242 0x28ca2b1c1650ec2)) (q (w 0x68c36b804f07ca 0x1e842b1813907cb 0x1b5e0d180130eea 0xfcc09287e70435) (w 0x4843c587750f4a 0x82411e8b588437 0x150435d82d31636 0x5942d7875d09a6)))))) (q (q (q (q (q (w 0xbc0a8821b0272 0x7409081250c5e 0x1e2c0d1804f0026 0xba169c7750dae) (w 0x68c2788755167a 0x4942c582d309ae 0x2a3c50d43f38242 0x162c1f2821a8b17)) (q (w 0x13c40278121024a 0x4e408281a305a6 0x1fa43ba83f30b62 0x11c1ef41a38006) (w 0x209a10dc8910276 0x2da169c5a30b56 0x2de07580e5064a 0x286a192c01f18b1))) (q (q (w 0x2cdc74843df805e 0x494519808f005e 0x1f9c3f587e90242 0x19cc4ed402f8006) (w 0x2c6c1f2cc211466 0x29fc02583df076e 0x1d5c3ae816519f6 0x1e2c2c4871715b6)) (q (w 0x4e43ba8121024a 0xf941ef43f39312 0xb4c53f80dd1636 0x4943c585a30096) (w 0x1e842b189890242 0x1dd435c832507e6 0x18ac31b87e70fd6 0x2542169c7e90272)))) (q (q (q (w 0x24d46108a33001a 0x16cc1ef87590ec2 0x1e2c3d082d308c2 0xc941f989890242) (w 0x18dc3f387750d72 0x1fa43f581390c56 0xc0d1802f0c2a 0x189c192400d942a)) (q (w 0x32017c6331bd6 0x3b5c505400d8fce 0x68c2f3862e8347 0x15e4472400d801a) (w 0x48476781248347 0xb4c13089da85a7 0x1f9c00681210fd6 0xb4c0ca800c85a7))) (q (q (w 0x7c3a2400d8242 0xb4e2358b748243 0x2a3a192c5830339 0xeec00388571d4e) (w 0x5443c383cb057e 0x216472d43df8702 0xe044c183de87cb 0x2dbc753885687bf)) (q (w 0xe041dd80071306 0x34304859087e7 0x1f9c51f8b21024a 0x4961298da8801b) (w 0x82207bc46501ed 0x31406384bd005e 0x1240208b4d01da 0x33a2017c0a304da))))) (q (q (q (q (w 0x1134001404988be 0x12f631085a0889b 0x158e14183731ab9 0x120c335817b1009) (w 0x340c001417b84de 0x162e3368bb48b13 0x16ca2d0c66d1509 0x66a2d1c7470eb2)) (q (w 0xa4a2d5c0850222 0x33a404b42938e8e 0x166c72945e781d6 0x3bec05187cb09a2) (w 0x2b4c001462784da 0x1ae235806a8c67 0x2db2339c1390005 0x191422346bb8ede))) (q (q (w 0x1b5e59a8002888f 0x14da3a2c2731bdd 0xa28fc51f0cc2 0x38441d143918722) (w 0x128425283371c96 0x1d2e30b867c8a6f 0xfb23aac9d9106d 0x4c411541398272)) (q (w 0x56c508422b8bd2 0x1f8450a43ed94ae 0xfc61f880028ecb 0x1dd6129810f1c95) (w 0x129467883151b41 0x10a6214876b0f2e 0x1e0e21c889f0005 0xa229c4530005)))) (q (q (q (w 0xed400142b38566 0xee61dc8002876b 0xa1f0c3e10005 0xfa400143b38766) (w 0x4ce099800287d3 0xa1dbc3b70005 0x29ec00143af875e 0x4f61cb813c8f17)) (q (w 0xa09ac1350005 0x49c001411f823e 0x4be0978002824f 0xa09dc13b0005) (w 0xf9c001477b8ef6 0xe361c6800287cf 0xa1d4c3a90005 0x1114001438f871e))) (q (q (w 0xff61cb83fc888b 0xf3a1fcc39707f1 0xeac00143cf872e 0x1e5e58e80028757) (w 0xa3cdcb1b0005 0x6bc00147a195e2 0x1e965608002835f 0xa3e4cbc10005)) (q (w 0x2f3400147d597de 0x201659680028fbf 0xa405cbe70005 0x27ac001480d9862) (w 0x1c1638280029023 0xa40acc7d0005 0x30e400146b98d72 0x207649a80029033))))))) (q (q (q (q (q (q (w 0xa413cbdf0005 0x305400145078a0e 0x198e3318002906b 0xa41cc95f0005) (w 0x183c001484f9a96 0x214654680028c1f 0xa005c00b0005 0x2e240014847908e)) (q (w 0x224658780029113 0xa197c32f0005 0x24b4001489f934e 0x23264718002916b) (w 0xa375c6eb0005 0x35c400148cd9382 0x23be5f0800291c7 0xa479ca070005))) (q (q (w 0x374400149139b96 0x1efe3df8002922f 0xa48fc94f0005 0x2a7c001492d9b06) (w 0x24e66f38002926b 0xa4a7cb6b0005 0x20c4001495b9daa 0xec61d880029063)) (q (w 0xa4afc3971611 0x345400143bf877e 0x25de1cb8b8692d3 0xa4bcce2d0005) (w 0x344c001498b9ac6 0x15602a80029327 0xa24cc3970931 0x2aec00149959646)))) (q (q (q (w 0x266e5c88002932f 0xa196c3970659 0x2e4001499d9792 0x37606e80028173) (w 0xa095c12b0005 0x104400142b18562 0xcae19580028823 0xa0d2c1a50005)) (q (w 0xe5c25945c38b86 0x48e0918002872f 0xa259c6fb0005 0xfd400146fb8e42) (w 0x86e10d800287eb 0xa390cc4d0005 0x3450740038272 0x351c2814139942e))) (q (q (w 0xa8c1cf499f85d6 0x268e0888aa89343 0xad63c882b50fb9 0x269600f80191c5d) (w 0x1efa4d3c15b1285 0xeda4d4c79b1736 0x21ba222c38f088a 0x108420b486f8f26)) (q (w 0x1bec2dd879a882f 0x36e470d880e8b77 0x26ae1f383e08df7 0x30b223fc76f08fd) (w 0xb14365877f09ba 0x28a40f489c6935b 0x26c650c8a3712aa 0x270616287851859))))) (q (q (q (q (w 0x11440ecc1d90411 0x5641e544518606 0xa8c52a41598586 0x176c0b88cf49393) (w 0x10c05a4415882a 0x27ae21584a0816b 0x222a4fcc5350df1 0x1a0433e85750c86)) (q (w 0x27fe3f48a268c87 0x289a503c59902c9 0x1ac250fca250fce 0xaa44fc46b18722) (w 0x27e61788b3112b2 0x1f0a41dc83b1449 0x1c8c4db4a318e76 0x165c0904723879a))) (q (q (w 0x1bc75e41218b32 0x17f63a885fc8b2f 0x1e0a3a8c7670f81 0xacc1db47838836) (w 0x7c251ec4531473 0x328252ac8470146 0x1dac69a4a598c6e 0x29ee27d814c94df)) (q (w 0x29c22f1c5e3107d 0x61a41fcaf300b2 0x2edc5134187802a 0x1c37d885a94e3) (w 0x338434a46fb8776 0x119437d49ff93fe 0x1fd45124a8388d2 0x1a564ff869502b6)))) (q (q (q (w 0x11c2d789f30655 0x11e1588133109e 0x189a195c46f14e5 0x56c47e4627826e) (w 0x213e3f689008feb 0x2a3625089ff93e2 0x272321c86b0c85 0x187404ec52110d6)) (q (w 0x190e40d835d0c86 0x27fc3f684a31202 0x241c1728a8d0842 0x23b423e88f708c6) (w 0x23c45638313091e 0x43c53749ff9216 0x16c6194a8d8702 0x2a161398a849523))) (q (q (w 0x59254cca551001 0x1784099877b0c0a 0x24ba302c7df0b2a 0x109c5884a9b8fde) (w 0x1ed469d84951536 0x330a02bc76700ae 0x181466144278266 0x5dc19746058f5a)) (q (w 0x2a7e67987dc8f5b 0x1efa552c7eb1655 0x2aa65cb88471a22 0x2abe3a3875b0765) (w 0x2ace1f889691985 0x28cc49784bd12a1 0x1fbc3f886051577 0x299460d80b4957f)))))) (q (q (q (q (q (w 0x146470c84b503fe 0x114205ac2990fb6 0x2d43ee81bd0652 0x24d430285b904fe) (w 0xefc3f883f1155e 0x2a945598391071e 0x18142418abb016b 0x1fbc3f280b90fe2)) (q (w 0x2e405a8abe837b 0x100c37d40b58fca 0x1d4463f831d1386 0x1ce42c786150f8a) (w 0x2f4c50a889b1072 0x4fc0b688b7004e 0x18143bf81db1512 0x1d9c1c8838d0ec2))) (q (q (w 0x24d45a087e50172 0xd24199835b155e 0x34ac3f7832106f2 0xe3c1f883bf0532) (w 0x2d402a8aa51566 0x8940da4349837a 0xae45fe87c903fe 0x9d402a83210692)) (q (w 0x24d40de87dd016a 0x2d61df83f1155e 0x15469583211a09 0xefc14c83f10906) (w 0x2d43f78ab3071e 0x282c323894280ab 0x2e413f8aba837b 0xd2c112c7e5096a)))) (q (q (q (w 0xa643f883f10622 0x2acc1c78605077e 0x9d602a80b50fde 0x181413a83210449) (w 0x1fbc1df87f107e2 0x15605a87d900aa 0x34240df803f116d 0x8961628bfa816b)) (q (w 0x94405c844d1575 0x1543f786050fe2 0x1f5c74282ea84eb 0xa660da823900ea) (w 0x388c452863f09f1 0x31402b8299027e 0x96471288e50f4e 0xfc43f786d512ae))) (q (q (w 0x12c425384af089a 0x784199862104ea 0x94405c8cc30762 0x2a6c30280550836) (w 0x1fac5958055089a 0x2b6450b40559b2a 0x156213805480af 0x1cb205cc38d1601)) (q (w 0x31e20f0c4390c42 0x1cca128c8bf10d2 0xaf46c5427582ba 0x54435a86b709ae) (w 0xc8615486f68533 0xd260bb83e71015 0x12843ba833713c5 0x67c0cc84a500a2))))) (q (q (q (q (w 0x146087842b0ed6 0x20fc1bcc0331929 0x252a1c7c7811a6e 0x38a1dfc9050faa) (w 0xd3c4a080a30126 0x2eac1ed817302d2 0x1e6c23c880b07e3 0x1f543ca838d08a6)) (q (w 0x25a44a1440387ce 0x231c1f3838d0806 0x2b1c1f844038faa 0x1a4c40289950f36) (w 0x2af42018953171e 0x1f541f3892d118e 0x3d43ca838d0776 0x28c01f8d1a87e3))) (q (q (w 0x1e8440288fb0f7e 0x1b5c1ed891302f2 0xe345c783e90a0e 0xb6a201c48f0f2a) (w 0x314c11c82ff0186 0x2002213c48f0cd6 0x3141a280e90b0e 0x56c1a2c6370006)) (q (w 0x2ac21388ff11fa 0xf8c23b85a10e62 0x123c07a8795071a 0x17c420f4451921a) (w 0x1f1c5d8871b094f 0x19b477d821e895f 0x1f1c54c84a6843f 0x244c47d88fd02b6)))) (q (q (q (w 0x60c0bf817911fe 0x2f64201890d08a2 0x98c1f889f11186 0x8f4338825b049e) (w 0x242a1f8c49501ea 0xfc448084038fda 0x7c344830888a3 0x12c655880eb0afe)) (q (w 0xbfc1a58611001d 0xc1008a6b13f6 0x18c400d80e10b0a 0x1ec400f401b8ce6) (w 0xddc1a5856d001e 0x2a405589fb0fda 0x19cc258801b01ca 0x3bf40ec401b8ef6))) (q (q (w 0x38618184530152 0x2e940ecc5e91285 0x1e5419788cd05b6 0x22221a5c3e70faa) (w 0x5a44a0837783b2 0x251c463834b02e6 0xfc411e82570482 0x12c622883e70faa)) (q (w 0xbaa0ecc1d9128d 0x6fc463807506ce 0xf6c15e81d91112 0xee44a48ac70d8e) (w 0x2af40b981691282 0x251c1df89110696 0x125407a8795071a 0x152a0ecc3e70faa))))))))) (q (q (q (q (q (q (q (q (w 0x5cc01289f312ce 0x69446b434b82d2 0x2a740df834b1112 0x92c73583bf87ce) (w 0x125407a83f103b2 0x11440bb84b1047a 0x28345638d22896b 0xe34507834b0772)) (q (w 0x17a449083e70f2a 0x125407a83bf096a 0xfc425881d90496 0x349a25ac451047a) (w 0x2b1c5d583db170a 0x2af405180e10126 0x12d449288db12ca 0x1e541c6817302d2))) (q (q (w 0xf9c3ea849501ea 0x114425881d90496 0x6d20b9c23d07e2 0x233416d8063153a) (w 0xf9c2588173065e 0x18e3ca823d08a2 0x8e40b9c0c500d1 0x2444254865f091e)) (q (w 0x8f41c683bb024a 0x4960318253048e 0xe3418787ed12a1 0xc3e318894283b3) (w 0x18c12381d90249 0x6e00d8942824b 0x115c05583451415 0x16842138a351a16)))) (q (q (q (w 0x123c34c84770dae 0x24944ba88db128e 0x8f424a838d024a 0x94c123826104ba) (w 0x348c515412580c6 0x28b43ca838d07aa 0x7660c18a1b091e 0x4d425788471001)) (q (w 0x1e541c683db07d2 0x1e6c51c432f891e 0x282c3bd832f0f7e 0xf6c1f48a3508ae) (w 0x25d43ca838d03b2 0x60c6e98135091e 0x76649288db128e 0x33c1ac88870135))) (q (q (w 0xacc01f87bf0cc6 0xcbe09a8017076e 0x19741a2c4f70ad9 0x2e5404d81f718a2) (w 0xcbc3cd80cf06b2 0x5c32f87470fa2 0x1a3c26e84f28137 0x282450b8a0f141a)) (q (w 0x1c1c05782090c62 0x30843ee87bf0f36 0x125409a80170136 0x8f432f87ed130a) (w 0x134438085468137 0xcbe0588d550bde 0x161429c80990099 0xeac0588135065e))))) (q (q (q (q (w 0xcd4058820908a6 0xfa41ea809b0032 0x261409a87e3071a 0x5fc0bc82af0fda) (w 0x76432f87950306 0x9841238253024a 0x8f4031818f04ba 0x239204cc48f092a)) (q (w 0x1d1c11b8811110e 0x10bc6938509069e 0x4d43f6809907b6 0x123c0bf8179055e) (w 0x7643ca838d0cbe 0x9841238253024a 0x8f4031818f04ba 0xd143454099892a))) (q (q (w 0x196c2bf80c90e36 0x80c30989a50f36 0x3b7407e80ff112a 0x26e5cc89371282) (w 0x19c03780610035 0x125418789370136 0x76404c8eb909ca 0x9841238253024a)) (q (w 0x8f4031818f04ba 0x209c2e1401b892a 0x19e3f6892e80c3 0x94c09281d90036) (w 0x63c12e8261048e 0x24ba00dc49500c6 0x1fb448587ed04a6 0xc1498c0c80c7)))) (q (q (q (w 0x31440178a150c62 0x197c47284b30146 0xe344fb899b1312 0x97424a87ed091e) (w 0x1fb445b80631216 0x5bc24789f702f2 0xbe00d823d071a 0x242c017824712a1)) (q (w 0x2d434288348133 0x2af42ae89390f36 0xe344c4809907ce 0x2663f6801b047a) (w 0x2b1c3cd8a65075d 0xeba04dc3d3091a 0x15743cd8efd17fa 0x3fe01080f9071a))) (q (q (w 0x37ac38b865b0fb9 0x49633182030e8e 0x17f435b87ed0db9 0x36d447641d9801a) (w 0x196c01188951d76 0x1e6c38c81d90ca6 0x26c07f83d5024a 0x8407c816901fa)) (q (w 0x8f424a838d0132 0x266017801b0f2a 0x26e129824111d9 0x26e04d8acb11d5) (w 0x92c49085e9077d 0x26404d823d0482 0xddc46340f9805e 0x8f4496894104ae)))))) (q (q (q (q (q (w 0x83407c40fd8136 0xf9c580816901fa 0xe341dd80990136 0xbc00d86a1092a) (w 0x251c1238900805f 0x5dc0c1809993e2 0x1242c38d0a81f3 0x28cc3d9822114aa)) (q (w 0x1f1c10f86910b76 0x28c22b81351416 0x236c4ba8a351ba6 0x8f424a825d04c2) (w 0x26424780f9001a 0x129a07ec01b005e 0x23f43e3890b14aa 0x244c43b82631186))) (q (q (w 0x5e407e80f511f6 0x264105848f13ee 0x8f424a838d0776 0xbc07c801b001a) (w 0x121c0ee40fd83be 0x2ff465381ff0d22 0x24e455788350a1a 0x2af42ae879b103a)) (q (w 0xf9c1068169113e 0x12541c680fd0faa 0x6c350800d047a 0x244207cc02f01f2) (w 0x249207ec25b049e 0x3fe07e88770482 0xbc1dd818f0faa 0x3824480412581f2)))) (q (q (q (w 0x3e409281d997b2 0x18c0ec402f805e 0xcd43a3858a80c7 0x2bc1598209076e) (w 0x1e6c4cd81c9116e 0xa6c3f682351baa 0x27dc24586990cbe 0x25443ca838d091e)) (q (w 0x6c123823d005e 0x1dec4a740f98fda 0xb443cd88fd0c62 0x3d443189ff07c6) (w 0x12541c6867101f2 0x6c0178795047a 0x18dc47e40f980c6 0x230c2d089a90e62))) (q (q (w 0x77c480891304c6 0x49604c823d08ee 0x259409a8a591415 0x16840548d0b0f16) (w 0x49412e826111b6 0x11dc14d87bf0f36 0x123c4fb848b0d32 0xe3403180f90132)) (q (w 0x18e00d802f047a 0x27b446d824b10ed 0x2d5c31d853b16d2 0x2b0c532850d0c16) (w 0x2af440e8939123e 0xe341dd80ff113e 0x245c3ea818f047a 0x23bc4668495041a))))) (q (q (q (q (w 0x18c464830307ce 0x3e600d86a1005e 0x2af448f86850371 0x250207fc8c907ce) (w 0x4bc08f80250482 0x1fb412081e4824b 0x4944ca877b1242 0xf9c58080f901fe)) (q (w 0x6c01780630faa 0xbe11e838d0776 0x18e461826111b5 0x3e612e82631201) (w 0x18b40ca87f3128d 0x4963f1895481ff 0x269c0928195128d 0x3fe4aa80ff12a6))) (q (q (w 0x4365bb810d1109 0x4964db815b1369 0x4be330866710a9 0x6e6260830d1321) (w 0x3b042f5831d1921 0x26cc782869f1662 0x22740ca80db0552 0x6e445087690992)) (q (w 0x130470382af12ca 0x836656874a8373 0x259426489730329 0x3446088a1055e) (w 0x6e626081b9131a 0x22c410487830049 0x41446587f7050e 0x22046998bd10836)))) (q (q (q (w 0x134c703853d0a82 0x9443f583811406 0x23c407a83b10bc2 0x132445b88bd0372) (w 0x228415789650982 0x296446541b99146 0xd5c20d84d317a2 0x26cc21c802504fe)) (q (w 0x228436882af12ca 0x56c45883b10992 0x228c0dc87eb1406 0x88626080f511e2) (w 0x132400688331181 0xfea11bc2210372 0x118c09f8bbb07c6 0xa7c5ac877b0602))) (q (q (w 0xa744b082610bd6 0x34a120c18f0536 0xdcc07680e704f2 0x8dc06d88cb0482) (w 0x25c28a85411162 0x22dc2698e4319c2 0x259426083070992 0x6e445188a1055e)) (q (w 0x3272069c221031e 0x52c323864b0b9e 0x1b1446040db8492 0x34c36088a1179e) (w 0x338445e40d38982 0x22c4451820f01cf 0x22c43fb88b68373 0x22843b883a2841f))))))) (q (q (q (q (q (q (w 0x941c081050856 0x178453c8c7908c2 0x22c43bb81b901a6 0x22c4073820f114e) (w 0x22f40ad8a02804b 0x34c01287df1316 0x960dc84c51162 0x23ea073cce11161)) (q (w 0x25940128221832a 0x22f445880d30a16 0x1fe42da423781ce 0x9063bb8105021e) (w 0x22f42858e0f12c9 0x90410788a701ce 0x147401288fb046e 0x34c45881b9098a))) (q (q (w 0x1e4c0b88b46804b 0x148c01287ba81cf 0x960dc851d0a2e 0x4e20dcc0551425) (w 0xf9c05c4139889e 0x18e07c80628173 0xc0207cc00d14ed 0x1b9c24c420f8ef6)) (q (w 0x4a613e8128846f 0x1352125c27d1a31 0x4dc20f417982f2 0x6960d481a484a3) (w 0x40a0d4c76f1661 0x1dec3904103802a 0x9e63c9851e84af 0x158a10dc77b0435)))) (q (q (q (w 0x1e045a742878b0e 0xa763698ec08537 0xab214fc76d0a35 0x5c02442ad9312) (w 0xc063c0883e8093 0x1a42183c6e11211 0x10b44ad430d801a 0x263bd8008861f)) (q (w 0x1c3a197c6cd1cf5 0x1e0457943358dc2 0x7be13781ee868b 0xad2091c0210245) (w 0x10b423f426f801a 0x87e09b821e856b 0xa320ebc6c303ad 0x1d4c2d4428d8f22))) (q (q (w 0xeae13685ba86ef 0x26a21d8c01714a9 0xa9c73043bf84da 0xf5636783d887a7) (w 0x2aba1ecc68f17fd 0x1d6c3a388050676 0x7e637181f88677 0xf8e25186010941)) (q (w 0xa121f8c6171851 0x1914320805d00c2 0x12dc0c782610cfa 0x13142c4877b0ece) (w 0x25942dc80d3004a 0x21c288405d9406 0x1cdc0ab82e9189e 0x270453482c50e7e))))) (q (q (q (q (w 0x25043ea88bf0cd2 0x12dc36484dd0a1e 0x943b382a1113a 0x1ee4206428591f6) (w 0x2fb46d58c190742 0x22fc37a86f1117a 0x2efc4c088f90352 0x1d9c44e84b70552)) (q (w 0x1a3c3be86a1004a 0x107e3108e62881b 0xa141588e8b117d 0x1543ef88a7117a) (w 0x63c069840d0b12 0xa164b28025098a 0x2302206c5790a05 0x131c45b828511a6))) (q (q (w 0x1fbc45b42858986 0x10b42ad88a0884f 0x22f42f08427114e 0x2592217c6d5004a) (w 0x17a401a86e9083e 0x14b41cf8741070a 0xaa4440855b1366 0x10b4450818f004a)) (q (w 0x1dfc36a8025114e 0x2cfa20fc427085e 0xf5c173442f80fa 0x1afc15e8b1505d2) (w 0x3a2c46087910e1a 0x131c45b889d096e 0xe341f3896887af 0x6cc3928aa888a3)))) (q (q (q (w 0xf5c1508285075e 0x330436a84c3116e 0x143c6d88941186e 0x18f40ef86151bbe) (w 0x145c22888bf12f2 0x22f43da85230a3a 0x943b388a70fbe 0x13142d985e912ca)) (q (w 0x1dec0c7805501ea 0x2284069841f0266 0x12440d58230850b 0x7dc1b680c501c6) (w 0x36c4142879b03fa 0x377c2878c371282 0x1f7c45e88a7116e 0x77c4b286150a3a))) (q (q (w 0x148c28b89790c7a 0x16cc2f480250f6a 0x63c02a80f5098a 0x34c20f81330ef6) (w 0x1f9c45b40f59146 0x3d607a81ab9406 0x1c345e784c30d69 0x229a0fec4c7116e)) (q (w 0x25940478e330ffa 0x3234082813d12ba 0x3d447d80d3116e 0x21d209ec8a30b2a) (w 0xa746b581a900b2 0x8c604782a9159e 0x2ddc5ac81091142 0x1b54758889d096e)))))) (q (q (q (q (q (w 0x23ec09e8a03004a 0x6441aa428581ea 0x70c743419192de 0x23c14ec2ed05d2) (w 0x227436a82a90352 0x97c09e8a03004a 0x228407a88fb050a 0x4f41308284827b)) (q (w 0x228209ec0f511f6 0x1774012842d02fa 0xa16451813d12ca 0x259414287ff114d) (w 0x1aea09ec8b7027a 0x109c4534285885a 0x36c124886a85db 0x36ac5bf40db8efe))) (q (q (w 0xaa47588c7717da 0x3446088a104c2 0x4f445e889d096e 0x259417680f511f6) (w 0x2fca1b6c025055e 0x203c404881b13f2 0x3ac445789e70212 0x10b43b7855100f2)) (q (w 0x37042148337075f 0x9841b68a0319d6 0x9444e84b705da 0x3d447d82af12ca) (w 0x88209ec13d117a 0xabc4b285b901ea 0x32b40184221827a 0x652018c6810a9a)))) (q (q (q (w 0x1b540d542af8b72 0x163418288ba85db 0x263c26e854f03ae 0x2efc44c8cdf060b) (w 0x230434784dd197e 0x23ec17684b703fa 0x1dfc012876701ea 0x22840d58221117a)) (q (w 0x229a0fec8bf0f2a 0x6244a087a518e2 0x23ec11088bd027a 0x9545bb418981ea) (w 0xdb6082882705db 0x168c2628e790a11 0x25942f8836d0b66 0x23c38681890fda))) (q (q (w 0x1e7406988b70db6 0x23ec09e88a30ef6 0x1e540d5822101ea 0x172069c8bf03fa) (w 0x1fbc45383fb041e 0x943da88b70fda 0x1e7409e80f511f6 0x228c11088bd0356)) (q (w 0x2372012c0d30776 0x17649389490206 0x1a6424785271b85 0x1dec1db40d38306) (w 0x67c015839e8207 0x94c087842b00a2 0x1465028a570057 0x1d8418685e307f9))))) (q (q (q (q (w 0x2a5456286eb0e9e 0x123c105800d0776 0xff40ca89b08313 0xeec146875b07ba) (w 0x16e4105800d0f32 0x7f64878189091e 0x7f43ac8dcf0619 0x1acc67641fd891e)) (q (w 0x83e3cc830d0fba 0xdc437f85870e51 0x6c4137870301a6 0xf7435986af09d6) (w 0x2c0c2f185d51916 0x83c3ac875b0f62 0x123c0c482d103fa 0x28f2069c7991322))) (q (q (w 0x6263ad8747026a 0x6c6248871904dd 0x122411184531bb5 0x1efa0fec135043a) (w 0x4d41dc80dd1842 0x2d8c2178af8841f 0x8142eb421d8da6 0xbf4326885a840b)) (q (w 0x3b402f80e88443 0x225c102802480bf 0xf601e8096840b 0xd2a111c0551215) (w 0x4b41ce81bf0082 0x17a41f5828b12ce 0xc440e7802484df 0x243a0e7c2d105aa)))) (q (q (q (w 0x56c09c428b8fea 0x291a09cc5b912be 0x66c1c28dab00b2 0x23c1548d33156e) (w 0x1fbc4e8434b959e 0x921ceca3306db 0x7ea0b3c16d02ce 0x18bc51a416d8da2)) (q (w 0xf5e3f386d883f7 0x8b43148e670b61 0x8b63bb859514fe 0xf762ca82790809) (w 0x10cc0bb8a611371 0x8b46858a370202 0x3644a3859514fe 0x40443683dc8203))) (q (q (w 0x4cc492859513ea 0x40602a89d10ef6 0x3212116c4630619 0x19a4383873f19a6) (w 0xf7616287851ab2 0x383220fc1610471 0x38040d5415382a6 0x8d411c81c90396)) (q (w 0x341eb84be8357 0x28b474589b91416 0x282a0e5ca2b001a 0xafc1e3837f0206) (w 0xf5e0e58a350efe 0xd7415f8e211455 0x28d423483d70542 0x114450543d78396)))))))) (q (q (q (q (q (q (w 0x10be1ae849e884f 0xf5e21383d71371 0x3a7a213c1331415 0xeec017887708da) (w 0x11a42174453831e 0xf5c20d84531372 0x11a422d43d7884e 0x1b4457c442f8efe)) (q (w 0xd7424f833d1456 0x28dc4e883d7085a 0x72c51a85b908ae 0xd455343d79b2a) (w 0x214c2394453806e 0x2dbc21283d288ff 0x10947224487954e 0x126643d84ce8917))) (q (q (w 0x3402147c795051d 0x6a41c284cd0dea 0x22044d983210dd2 0x28bc4f486d10552) (w 0x2744216877f07ae 0x28d422b8a371b2a 0xc8651585b90396 0xc843a088811455)) (q (w 0x28dc6ca89d1085a 0x16e40e58a3508ae 0x72c36a8a348643 0x464008882a894f) (w 0x1bcc1108bb68023 0x12942508c5706c6 0x32bc18782a1027e 0xf9c1c682b1132a)))) (q (q (q (w 0x27a44dc8877005e 0x27441eb818f145e 0x115c51b87671b2a 0x28d4505877b0b72) (w 0x22e2254ca2b0396 0xdf46138b150b26 0x27a458284a9058a 0x4140e58a3507ae)) (q (w 0xdf65158321094e 0x14c1e28bdd1b0d 0x2094416880302be 0x2eb2029cb150232) (w 0x18fc2e484630bfa 0x24fc2c781571876 0x14c15e82c30022 0x1a3466c40118f22))) (q (q (w 0xa415e869d00a7 0xb0e1558593006a 0x226c416858f0231 0x1294563833b1036) (w 0xc3c402855d027e 0xf9c1c688b5195e 0x444dc8877005e 0x28b43c8870d0586)) (q (w 0x282c3bd8a2b06fa 0x27a40828321094e 0x1dfc0c78a2f12ea 0x28dc3b38d9513a2) (w 0x72c51a85b908ae 0x226c39789568023 0x28b4386855d0676 0x4fc5638a2b0952))))) (q (q (q (q (w 0x265418788050542 0x1e541f3838d0562 0x115c51b89751372 0x36544e884270b72) (w 0x28d42538a0b0ef6 0x2efc6dc41198396 0xf2414f84650587 0x1ce439e858f0796)) (q (w 0x1dfc51789e90e82 0x28dc3b38d9513a2 0x72c51a85b908ae 0x361c5df880e8643) (w 0x2c541e583c50e7e 0x1afc14f82bd056e 0x28bc4f487570f4e 0x1d9c6ca89d10efe))) (q (q (w 0x28d42dc8457146e 0xdf638687910396 0x1cfc1c3829f0585 0x30ec1e483c51aa2) (w 0x18fc1be830d08c6 0xc842e485c709ae 0x27443bf8a2f13d2 0x115c51b87671b2a)) (q (w 0x4640e58a350b72 0x13340438052853f 0x1c343c88767177e 0xaf404382e880a7) (w 0xf1a029c2ab00a6 0xb9c1528a830686 0x206c6c38da48557 0x23405f42c386c6)))) (q (q (q (w 0x28bc16182eb0556 0x201c4118809101e 0x10c46dc40bf93d2 0x78c20442ab8842) (w 0x206c13387ab1982 0xaac250849f06ce 0x1c2405f83c30782 0x200c40788bb1082)) (q (w 0x57c0ae80531026 0x27a4516829f02ae 0x1dfc1eb818f145e 0x16e422b8a370ece) (w 0x28d42538d9513a2 0x46474581190396 0x14d418340539456 0xad435d848b0552))) (q (q (w 0x14c216839f14a2 0x27441eb87670022 0x28d422b8a371b2a 0x1f0a008c5b90396) (w 0x4451940538e6e 0xba403b8c908023 0x17340858db915f2 0x34cc0d084350846)) (q (w 0xe044c38e730552 0x21bc2f985d280ef 0x191c13a40bf89ea 0x72e20d8e728233) (w 0x29d20f1c63f065d 0x1da133c5e1177a 0xb144cc40778da2 0x2341b38d9684eb)))))) (q (q (q (q (q (w 0x140c10a8304853f 0x13740478cbf162e 0x75a155c68f0d92 0x27e40b8a81013e) (w 0x75e5268e8d138d 0x64011801f0279 0x7c00c80248643 0x268c64e40198046)) (q (w 0x7e53187410b1a 0x8e0b4811f1329 0x1e54335848f0e39 0x5a60088a1a823f) (w 0x1c235814907c5 0x357c00c43438776 0x149c23b801886fb 0xf2e11b8a568783))) (q (q (w 0xf5e130802f11e9 0x110454980310cf9 0xcd43aa43e393c2 0x111c0a68d2f0a9e) (w 0x1b2426e8429093a 0x10262b885bc829b 0x24ca211c7e1146d 0xd0a028c90f00a2)) (q (w 0x31c00c4343848e 0x10c63838c84884f 0x6221ac27f15ad 0x11061398d290b42) (w 0x2734490825b07c5 0x128410a8ee287c7 0x10a4675874b195e 0x6f41278d171912)))) (q (q (q (w 0x282c4f08a111286 0x302c4a44457885a 0x96c23d4477924e 0x2f0c1f18a1888f7) (w 0x1df43c089bc894f 0xe3c07b88248953 0x3a07bc033022a 0x45617f848d06a2)) (q (w 0xd4625186fd0941 0x8e43a7817301a1 0x3460c1811f0a4e 0x174c3ac84d707b9) (w 0x2fa08fc7930baa 0x1d842cb87dd0ace 0x1e4c53a85d30eb2 0x34624780d0817f))) (q (q (w 0x277c487834312a9 0xe3e09f811e82e7 0x9f465044af9cee 0x2a543b0828c8963) (w 0x34dc0a9845a851b 0x5645bd846b057e 0xa320a9c7810702 0x56663a81830eb6)) (q (w 0xbc0bb8ab91569 0x10c2146c38d07ce 0xb141e2822508c6 0x31a412488f6844b) (w 0xbc1278cb88863 0x4d45f483b68967 0x12d66bc83b6826b 0x47a25bc0971879))))) (q (q (w 0x35a449482c5193e 0xe3c112411f88d6 0x127404e42258d96 0x163c05e84e2871f) (w 0x171c24080270e72 0x284409f854b0c06 0x25f47318486897f 0x7341d544c18702)) (w 0x4c38cca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,544757999005658408721193205812),(2,17614035677211269650723988750433665028),(3,1491011),(4,534854480019500388186961190964),(5,990910129816936500),(6,2040039),(7,9224444015624163000482),(8,123155570753623),(12,14631420108),(13,1035928523971657761),(15,160632553142812298083006618920374390661145),(17,9002839870917280161844),(18,9798992004),(21,36573917050359472051167257),(22,66496823753066854013362316),(23,100609676443681),(24,2535588431865529432613399273373728),(28,44531186570352089894741195944605319173),(29,47830433693703),(30,83572884054150),(35,557139516568452735488557785140),(36,72845455315073572302602373),(40,76168082704487956588535861),(41,563013732344291388),(42,12953264180),(43,1736824),(46,662084122818347024),(47,7674638256168252833927),(48,81922609283100),(49,1008889889078911009),(51,15100772380),(52,126455515504783),(53,309521583738395428196966457369),(59,2454463747931384230405819528028189),(60,47830903496711),(68,35735805788177),(69,15089828501748025860116),(76,1008893188150665249),(77,711654513232584737),(78,20771337609740637238354826810035011615),(79,20106967023054807675074891831732289580),(80,19949194611138482535448580),(90,594276507640386722961843978386),(91,515044717463179285298995593348),(92,1040432129505288244),(93,68010268680586249578455185),(94,4612235521360111845453),(95,41210733378205472897016320038788071574),(96,66525151658009),(101,74357461319992923332534415),(104,72544035679068983934582943),(105,5111739215521686745877069463470204),(107,6789117975588439728263),(108,118211795476633),(109,299613529620342019451823317017),(110,1130504672546816052),(111,716158662146629732),(112,428375616455404435738861903924),(115,968389381894430873),(121,62871780468309880617443461),(122,84122438516868),(123,164714279179171180113159844848238757847058),(124,1121518367436087502),(125,991299),(126,711654509541597217),(127,711636914335367193),(128,554662427527168857318154305588),(129,7859159749997756579892),(134,262463238002871222814147584025),(138,75566054909045998955544726),(140,436896996302045215),(142,8191345248066774179987),(143,38219808108603424506854292477176111135),(144,117112150016204),(145,67101286662874168533590068),(146,1139528365683712054),(147,117107988783156),(148,7969700589106730508421),(149,950360687451996212),(151,131956362371276),(153,117108257234996),(154,604181237028121879175312220212),(156,9334737114967692730421),(157,117107988668468),(158,80273342496821),(166,170161290386927467029606158870287338610720),(169,2454458796169935812291012698824708),(170,14647246270964298932228),(172,69823657405491947719024799),(173,139102516093015),(176,15436669071),(178,9002984002601855647876),(179,87421443301508),(180,123159664861280),(182,65289853135181856356442165),(185,623979814069028903362965094455),(188,7748456757111532191891),(189,968380033428332691),(190,7969952775289411436597),(194,959372835784204340),(195,819742003801809029),(196,1130498624762978356),(200,2535600813986226624378309991211033),(202,53332085735449),(203,30238717452295),(208,4353900005996626305060),(209,131951059804241),(210,7859002109165579575348),(211,35737819144209),(212,68723436593188),(213,36889930966756450204000665196936855672),(215,9187586561773535436852),(216,72544072581568179503227039),(220,106111194005528),(221,1002751381126467643290396286982),(222,1008922875367514199),(225,563007134804353069),(226,604184562976222496841069330594),(227,4612230984222426505236),(229,103910627270709),(231,571983612852525207852974039172),(235,9298194941127789568025),(236,1008892088639037473),(238,995397782834733202),(240,563009333559205917),(241,122602459422775),(242,1080948026832748574),(243,544994935452770372),(244,1013428127954034847),(245,71939609487087990285262993),(246,14499438108649850052614),(247,549703714644382320567417708686),(248,72845418376549429549342860),(249,66196547783641049131622548),(250,62568257574689527112614030),(252,2251604984737215724848239918391314),(253,15033368672),(254,57732185347837087536160820),(258,2453371926978828033736139050865492362819371140),(259,527424421231330254857652379796),(262,4612208489316584226848),(263,4989985325291214035724512168812596),(264,534854477731978009061391564837),(266,468430991934496847),(268,9187478468785342161058),(269,8117540287062052216884),(270,2150185501824687073362819879682052),(271,67405473472649639308132485),(272,17614197988487021086148540720000385068),(273,131954347769880),(274,75566055053178775593082935),(277,1013427027905290373),(278,76171551048213166906933311),(279,9261130317296189997108),(280,20771337627079353574700212546546319364),(283,105561505751093),(288,626462042926857258339456458773),(293,6789108968389319204997),(296,8043753310768690602117),(299,8117540287063797243956),(300,68725986533393),(307,623988883115879604343081566332),(311,557137400099583062962833924124),(314,4353927054535982301239),(316,126458535805143),(320,1013398437112578076),(322,563000535318700052),(323,8892253987565024190600),(324,257511477366015274406606159878),(325,684615321202122776),(326,7932924194543918022704),(327,6899911046515666501794),(328,35737148063773),(329,1130524467044843668),(330,66498890031568349148184629),(331,108310016081945),(332,4990062092083231716590814555987993),(333,544965795038674966),(334,2535563675180585144157197301841928),(335,544992184123187217),(341,37783396438949292216434713),(342,72544072572557683256926340),(343,118204009971737),(344,959367336950964276),(345,95118829854772),(346,563009331411722260),(347,5838921735),(348,11544076420),(349,11074043957),(353,122105861690096240420069414),(356,468430989786751023),(357,468430991934283783),(358,262470492369517728868474404903),(361,4611978782643293782047),(363,100067236438150),(364,144295842289544234200470197633010444263441),(365,126455515504774),(366,31434469625427111461429256),(370,548888),(374,53328260309012),(375,307041169708493862060008423452),(377,74357719596926305678991495),(378,1139534415213011092),(382,32038858770779428822024222),(384,544969643463712775),(386,2454426608218531939695015554654212),(387,4021840609816753848364),(388,9002997515050206601364),(389,126455045546118),(390,76171551048213166906933438),(391,73751264200036359472685117),(392,102266259734690),(396,4612235521357964099629),(399,74357719601440902302056625),(400,119860593524789),(402,14647012049694654382098),(405,391845606865674271),(406,5111761502976050173704969630416949),(407,56631157776439),(410,32946918338680239438708780),(412,999917329071923353),(413,9261094283002015547444),(416,4353900032386247680047),(417,4464589483136031907865),(418,544969643463712806),(419,1080981019094589574),(420,7932924204995788873780),(421,2150192940043060582746223865438228),(422,139104328032343),(424,14905446628856108064800),(426,2535600813986226624378309991145494),(427,86321931657350),(432,292764215503224849),(434,292766964148076561),(436,66498890031614532596768916),(437,544759509646406076895413239941),(438,132506184319040),(442,9039877491847041835158),(443,8781600543068645941318),(444,1365185175439756402694),(445,1071984270166769830),(446,596752992993573569665619337352),(453,436884902009765913),(454,12282388532),(455,2535563673063673660718242280505375),(456,12013690932),(459,41875245954137323693620253704804466741),(462,15033172032),(463,32988905898004),(467,3318039),(468,101716839407668),(469,549694344805174999790249975860),(470,74357719596932352993378470),(471,170158797496146445116884420550341129666585),(472,596749666750392611810372001844),(473,9002857885867223187508),(474,9002839868169239298100),(475,9002857882567748780084),(476,828757449729155124),(478,4612231007312170688537),(479,544746211536181795868957089844),(480,64987289931640292439728278),(482,34088551759894),(485,138551350878261),(486,819741999438700567),(487,1135012671898484789),(488,7674552683927042113669),(489,262469584605147276133123006482),(490,563016480653418504),(491,5608247083309310836769),(492,36574359938870217093095431),(494,75566055048614151862140983),(495,37782842964545845244370969),(496,9076653869361651695668),(497,7822284264151601545313),(498,262473514794756239832709087236),(499,101717107744820),(500,136901614297140),(502,68177841971287),(504,563003285842427935),(505,2535593386344478243053819394375705),(506,69823804902882792161992756),(507,9187586561773334364313),(508,1116998273120780341),(510,1116998273120534581),(511,468427693399597064),(513,15100739608),(514,5111771402567281864138860839272596),(515,262462330902642123870004674578),(516,53332488609823),(517,131949717823575),(518,468427692258238472),(519,391851654649405462),(520,138546787024920),(522,40878710337945455283104811925793628313),(523,15089999660526313381934),(527,69521425878530694776610966),(529,132506184548448),(531,981896879624298639),(532,4612230989719984775200),(535,299616551565857086561935859759),(536,67405547408241969445994529),(538,65289115531151080688779397),(541,37782842856461102850752541),(542,436900846203305999),(543,9076883578784056918182),(544,61662227279252760223203473),(545,20605184110272963916698429520840228892),(546,9002853371271070253108),(547,53332153065504),(548,626464157218677831915835392145),(549,436896996973273119),(550,106115556941876),(551,1139537163924217958),(552,959370087005102132),(553,544973491754409989),(554,8892371093253319286929),(555,37222684144040454406060095364600963125),(556,59928820097061),(557,35667591616024725936332853),(558,37783433413497283649462305),(559,1085469776657268881),(560,9002984003701568995476),(569,14462535618802949144606),(570,126457864577158),(571,5829873757560276262967),(572,105015642783865),(573,436899197473005597),(575,32038895686787773401235486),(576,51682885550102),(578,549700692145365843257385468049),(579,2535600813985710066003550241194002),(580,105014904504479),(581,563013729055580180),(587,17614238573116594006839822205619388460),(588,1787984032748314628),(589,563003284902903825),(590,68725986926624),(595,9298113881834202800225),(596,126456051998839),(597,110621177106760597462433830),(599,549710667369599465663299510325),(600,66498484090637877402304657),(601,67405546980352173204209697),(602,40878264097692239420188128362661838900),(603,4219251277218595665193613262897284),(604,262474118076966323544475885574),(605,33249297426088228964261943),(606,563003285573984285),(607,288589856342941962001389918428337636360279),(608,170161290184056314762863276657853927145476),(609,66194666085139491557875764),(615,1459221259950268420),(617,13691822212),(621,2150158270771006118240178636439596),(627,9076870067983295602854),(628,57179973910553),(630,7822243730107432747140),(634,126457663250566),(638,1121517267924459668),(644,1126030763625996447),(647,436899747228819487),(649,15053020595190753755202),(656,2535563673064706714421764238442528),(658,66498779238544706290983045),(662,563005484933021749),(664,562985691710226461),(667,157908632347869603129126486432674708979732),(674,14647106643980540108804),(679,31133566502751391032377410),(680,15089828501749435203609),(682,88859885123839427149365254),(684,995364243904102453),(685,65289853135172510507565109),(686,1040432681274720431),(687,7637744768020833730696),(690,141574413634829401631751480226716560982020),(693,2150175605558518093897895155974188),(697,66525822763033),(699,72845455256526777952116878),(701,73752444949314405359919237),(702,14647012045845893816324),(705,1787965337627672585),(712,16712073280),(713,57177154953221),(717,66196547657539709675143308),(718,7674561691126296838279),(719,309517049934625056153391300639),(720,7637807818416556523665),(721,1130522268021588116),(722,2535563673064706809001754929397785),(725,29138736037893),(727,990910679573102740),(731,9261364524272049627284),(738,53330676531217),(741,7969952775289411477557),(743,17593863946245),(744,123709488275606),(748,55529901097013),(755,62870636594534175841828998),(763,55529028624404),(766,130857119236286),(767,12953501750),(769,531478088451285014),(771,562985691240636436),(772,563005483121041461),(775,7859141735599247138868),(783,1121517267924459716),(785,73752444949314405359919252),(787,604179726793310664814132076677),(793,1013428127953821748),(796,72846599112285334096937096),(801,20771337609737614886912303738946584607),(807,262472306053458110236139733022),(808,4464404830053617360918),(810,8523409190731657134287),(812,8117414155484079988869),(820,468430992672604215),(825,117108525670452),(833,343040685466027991641699281211697637982344),(842,16980386006),(844,824256599485046934),(849,131955825041561),(850,66527634972710),(853,9335178530960543547549),(854,74357719556396108056346774),(856,64381166666242057993084980),(860,118761551192116),(862,544968543952085012),(879,74357129229057799958372487),(882,66527634972742),(884,4353900023590959742983),(886,35667149065325183559393312),(887,563013732343971899),(892,1639370194458083372),(898,8117535783463230349364),(901,201218077605934),(904,8892375605650314944687),(913,963870386418819095),(917,123616502437760015922167814),(918,68726725247036),(922,117661570228358),(930,65287861012938631364616325),(932,1080981016879767639),(933,563003286044237856),(934,2150098845719336589851660132720646),(936,563017031751663708),(945,2150098845719631791801134525636612),(946,2072788),(956,15089733919008555704326),(957,16443416628),(966,75263749806794122711277593),(967,9187577554574280941721),(971,7084401000295847854108),(973,851275997957562420),(975,136901614051380),(977,562985690770677785),(978,106115154231348),(982,9076766458802043297844),(987,309520677154868823049275588645),(990,5111763974927156791759565879345288),(991,6420241645857945133108),(995,120410818732189),(997,9003002018100078477460),(998,562985691509088288),(999,9335178530960543686844),(1001,53330676228118),(1002,100615985504308),(1007,968391031027605556),(1025,1751936540138848260),(1026,9002839868169843277876),(1028,1787965337157812228),(1030,968361341596360756),(1031,1823994134176776196),(1033,1842008532686258180),(1034,66498779337639291457347636),(1036,968380035038961716),(1037,1819512527936503857),(1038,64382089098034530724585524),(1039,3318029),(1040,9076798001594171441305),(1044,3252501),(1046,3318037),(1047,544996034964398118),(1048,8523251546598998745140),(1049,56630687858713),(1051,262470492037476332793191841836),(1053,14362001472),(1054,3318043),(1057,3350817),(1058,468429889805164549),(1059,72844311508854062303027252),(1061,3252519),(1062,57177826164761),(1063,132501352480792),(1064,959351393092788276),(1067,1783483730447679532),(1068,14352044320389790793794),(1069,1819512527466643500),(1070,1842030525603495980),(1071,58337496812375392591708300),(1072,103910358917137),(1074,1121514519011123350),(1075,14499618272979467206722),(1077,53331615809567),(1078,16980377696),(1079,999917329072046230),(1080,4612172464368527114300),(1081,968374537145335967),(1085,3252549),(1086,3318085),(1088,55529364168754),(1089,136355616096376),(1090,32038969482772365999022084),(1093,14942340130748496445506),(1094,14647012049144898576388),(1095,14610298737421724516418),(1096,7859209280796557885492),(1097,213862461325358),(1099,959367336615452819),(1100,57179973926937),(1106,56630687973398),(1110,391848905400533023),(1115,131951194325124),(1130,68723839180832),(1137,7083837984370923388952),(1145,8892330547110898663476),(1162,14905446628855638130717),(1166,71334740884036637108084869),(1180,55617007907890002828402740),(1183,51682885427219),(1195,68725651431484),(1196,68726724976693),(1201,4058752127208035762198),(1203,1013427027301343385),(1205,14905446623357811671084),(1208,463918594066391065),(1209,56631627382837),(1211,5111711971772292256281481385705525),(1212,8117526774614708133940),(1213,7932964725840985636894),(1214,47832447205383),(1215,544992186539212853),(1216,56631627276341),(1217,68723033915437),(1223,56630687506451),(1225,8117553797861739757620),(1226,9002839870917078843444),(1227,59243416400315122732539956),(1230,1013430326977044532),(1231,609138438938087798435836461064),(1232,32988905971732),(1233,522446697188761605),(1237,9076653868809882615860),(1238,544992185599639607),(1241,468429891147628597),(1248,468430990793490487),(1252,490949537545166856),(1253,1134992872366907445),(1260,563013732344012859),(1265,19275956037725488262696618093675855876),(1269,292768064196575261),(1270,711647912471830561),(1271,1117012568181407864),(1274,9002984002601856114836),(1275,8523251546600273862791),(1276,13429792699391890907189),(1279,860288144343277592),(1281,1116972980930379896),(1283,9002984002597694890116),(1295,14362280022),(1297,57177826041861),(1304,563013732343971891),(1309,7181353014),(1315,2109623158497056375807418296221700),(1320,35737685041172),(1324,64382863906313925882445969),(1329,56631157776466),(1331,972895731106570438),(1332,544992184458731542),(1333,544759509646406076895413289100),(1334,292768064196567069),(1335,4464404828953904390164),(1336,9150548896857805537302),(1337,391847256133115935),(1340,1139528917520195737),(1341,299612925378766113375397347337),(1342,954847243776589854),(1343,1040450275608510671),(1346,67103020796429785594249361),(1347,262472003637517751443241058334),(1349,68010047062919197062496392),(1350,4464404830053617344537),(1351,47832447000596),(1352,212947147625596995554257289220),(1354,828762947891486870),(1355,828762948696793238),(1357,12953288732),(1359,75566940559948561960648838),(1360,55616454474037645878132872),(1361,32945590051500394952376348),(1364,4888575746503794659020376374313012),(1365,9297848144166682435708),(1366,53332153065494),(1367,1130506872912248884),(1374,86321931657268),(1378,855784546461073558),(1379,105015642783906),(1380,725163659088871452),(1382,105015642783808),(1383,55528894283801),(1388,2040020),(1390,116557896753201),(1391,4464535452035601326102),(1392,436900847075991583),(1394,90716689006630),(1397,531476438914899987),(1398,522450545815232548),(1401,531458844581601318),(1405,292763116058705949),(1409,138000387637410),(1411,83015275585544),(1413,8191196629828961018006),(1414,17593863946257),(1417,4503234731298638596562915014361230),(1418,47832447107091),(1419,468429891281559557),(1420,1966185),(1424,2039932),(1426,468412845562855429),(1427,12685090981),(1429,16644579448),(1433,9076811516241478590662),(1436,563003286043729945),(1437,9076798002144061571207),(1441,1108016364915245215),(1442,9335133486707193880597),(1444,53332152672281),(1445,122406174350330066272141318),(1449,119989097627475940590428178),(1452,2147688470),(1455,1080985420899664029),(1456,238708374114467845),(1457,55528894283784),(1459,1108016365116547231),(1460,62870636653085369849487502),(1467,2147688468),(1469,4353724365611360108575),(1472,65287861030954679141539975),(1473,53330676514833),(1477,7084252354570109820981),(1478,57177826181145),(1481,20856405592772658119983110),(1482,932341340871843994),(1483,72845455265533977341075592),(1485,66497856833787026402869393),(1486,69823804902881143901438114),(1488,53332622434321),(1495,14610298723676822274079),(1499,56631157776406),(1503,63778453209093),(1505,138552693170293),(1506,131955757473863),(1509,522446696249237523),(1512,57181114761233),(1515,4353927054535982506022),(1518,468429890946179080),(1522,963870386419851397),(1525,16912449632),(1526,56631627538470),(1529,119688268350334854356123680),(1530,117659958976631),(1531,73752444949314401802985605),(1532,7121271975399778410649),(1537,16912425077),(1538,68723839049745),(1541,562985691240456221),(1542,1126026915335233695),(1543,7047444454062500708488),(1545,4280113056093489889316),(1547,4612172464368527310884),(1548,262474420603587145679784525828),(1549,869296994543485073),(1550,14647012062339038109700),(1552,1126035160665809055),(1553,19949194611137382822494212),(1554,17594132406277),(1559,136353804632183),(1561,212945636025492529259076435972),(1562,927837191354343567),(1566,515045321926098099812703469702),(1567,72845455265533977341075596),(1568,604184562607310149860105363604),(1569,1135033558257049705),(1570,67102393472023290447011975),(1571,4353895527688920752160),(1573,73752518749803148616515732),(1578,247715573772001288),(1581,552184128157874140629813043340),(1582,139627533044989960),(1583,53199119357155448965939336),(1585,563003286043754525),(1586,122609976639518),(1588,1004420927289032734),(1589,1022438075987951764),(1590,138546250604604),(1592,391848903789715464),(1593,7121289990349184696480),(1594,968375087236792479),(1597,1613965),(1599,68727262240860),(1601,563013731270230075),(1603,9076798001593969074199),(1604,53332622811168),(1605,8191322758108935544991),(1608,32038895664264827462058000),(1609,144296838723706290810476723457673614475268),(1611,138554639351872),(1613,725166961448943632),(1614,19608263106005427629073704767505768452),(1617,727940178934492596553448996869),(1618,436884901674221599),(1620,118780872923779590154469442),(1621,57180443672583),(1623,562985691508899871),(1627,468427692728123400),(1629,1013428677844287623),(1630,468427692862636064),(1631,563007134804754509),(1632,563013731270271035),(1633,1736897),(1634,10404369013426366930965),(1635,977398225181523992),(1636,35667149065323536439697440),(1638,463906499438460975),(1639,1135029716073283614),(1640,1639378441399312433),(1643,4280113054993441464356),(1646,1135012121739755550),(1649,1015872),(1650,53332622712849),(1651,5030592243528567713122289458528404),(1653,562985691106377760),(1655,136905305563160),(1658,981886983952621719),(1659,11953958589105315053572),(1660,53332622385169),(1667,1134986279256858705),(1668,7969822190145161560199),(1679,14905446628855973863456),(1681,609123930094064865856539369559),(1682,468427693399597124),(1687,563003285842878496),(1691,544969643463712790),(1692,119687567288493311217205314),(1693,138546250604636),(1695,9003002018649834406021),(1698,436896996973273113),(1699,9076870067985173766183),(1700,74357461301979076927676551),(1702,391847256133115929),(1705,74357129229057803783684231),(1711,72845344589573134576918664),(1712,436884902144081949),(1715,468400752075808773),(1717,55528894365704),(1718,563003286044024861),(1719,67405252188283597323616392),(1722,4501284810151336271898),(1727,7010591510957521100935),(1728,468430989786742792),(1730,563003286044237904),(1731,14905446628856175190060),(1732,1080952431925788700),(1737,15033966688),(1738,1581152),(1739,544992183452041224),(1740,436900846203306001),(1741,436884902143983641),(1742,563009333223759925),(1743,2150158270771006118245676999958572),(1747,14905446628856040955950),(1752,725163654659670032),(1753,562985691710447648),(1756,262463237744594294381683556356),(1758,15089828501747556081668),(1760,4612122903329531928601),(1763,17614096554156082120668585983056642079),(1766,16913277052),(1767,1843324),(1771,37783285817035493674246214),(1774,9150301217023463555192),(1775,53332488495121),(1776,391843406298685460),(1777,1117015316825890936),(1780,2150175607069896720337864199553028),(1782,59243748473242993550229637),(1785,2150158273491163044391430960373764),(1786,144297005587169337887797071298041693143044),(1787,2393586795864289474980583875788822),(1789,391848903789715476),(1791,56825601668094157741260933),(1794,123153423343712),(1797,91815999348744),(1799,53330676228116),(1802,9224412490428382109855),(1806,74959046177398833338679416),(1809,544987237797478422),(1810,563017031751532604),(1811,67405731997284298554245260),(1816,8855261411980069748766),(1817,436884899660726280),(1819,40878588655868442544069124346850099359),(1820,122105418783585388640698400),(1823,1677901844),(1825,14027366532),(1828,423386197420032007),(1829,292763115857379348),(1830,16980574328),(1832,57178967015441),(1834,887266307975118901),(1835,436884902144081945),(1836,1022438075987558469),(1841,1033125766064871882756),(1842,609136323133350497794323972231),(1846,72846377607241261506461832),(1848,7181500469),(1849,55529364185141),(1851,531481384569970710),(1854,1139542661952872654),(1856,864796144030818462),(1857,436865108451442696),(1860,47833118138393),(1861,56631627538487),(1862,56630687752217),(1867,1639370194458026028),(1868,262470492037476332793661702193),(1870,53331481591837),(1872,35737819275296),(1877,1139528366354800704),(1880,29139205824517),(1881,4990022472863264538348699038982152),(1882,2150158270771006118226982751887364),(1893,1010196854899879905402200621122),(1895,47832447057945),(1896,436884902144081951),(1900,4612122915424360980509),(1901,954851642225926160),(1904,35738154639377),(1907,4612230989719984816164),(1912,72845418304491284816035976),(1914,544986688310140998),(1916,609133602644441471966393925657),(1917,995412629462950021),(1919,562979092895604761),(1921,4612230989720119058468),(1924,563003286043746333),(1929,29140346839060),(1930,1135030266232430748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c2a28d6705d5 0x29f462280f48787 0x41c5a944c59286 0x108c12784a4820f) (w 0x21cc38a8068898f 0x1e4c3ac87610fba 0x1a40b080e680d3 0x108c12d84a480d3)) (q (w 0x19ac03440e78856 0x13563f789d480d3 0x138e4d7805511e9 0x357a272c1771355) (w 0x4fc35644f38126 0x27041e2870709ae 0x9d63c982c504ea 0x11e623c84891275))) (q (q (w 0x15da27bccdd138d 0xefc31d82270a76 0x2af426183ab05fe 0x12cc46784791276) (w 0x26e42e2824f07ae 0x10b4219802f1232 0x25b4251849f047a 0x12d223cc7b5142a)) (q (w 0x135c09f837f0542 0x27041e283c705ce 0xe044c1449f858a 0x389418e87c08967) (w 0x12d602a8902863b 0x5dc13e80690471 0x10f410b40698cd6 0x109464142178c92)))) (q (q (q (w 0x12d625a89d2887b 0x2af413e879b1735 0xe3a27cc7ad0692 0x119c2528429066e) (w 0x250c283c24f1da2 0x10b45c188d700d2 0x27845088a1509ca 0x12542538a190f26)) (q (w 0x142e657838e80d3 0xc4c4a1835d049e 0x118c563848f08f2 0x28444b68a1900d2) (w 0x1f844da8a0b13c2 0x37040ca4069942a 0x4fc05f846308f3 0x16e43ce8b590be6))) (q (q (w 0x98450a87e11432 0x67205fca0b11fa 0x14363b18baf0afa 0x67c0cc80830ec5) (w 0xc1c0298cc88a23 0x20c4464053906e 0x2fa041c19f0332 0x2862034c9b500d2)) (q (w 0x14a05fca150fc2 0x139441b842d188e 0x93c1f8846308da 0x235c21684f880a7) (w 0x25b402985c50942 0xf8c3c989e11422 0x93c46a8caf092a 0x1432029c77d0ece))))) (q (q (q (q (w 0xabc2888eb10212 0x20a272c24f11aa 0x215c41e8217198a 0x128c1ae881b106e) (w 0x235402988fd09ca 0x2fc6b683f1195e 0x93c33e8c890c2a 0x2844034863f18ca)) (q (w 0x26d45078a0b13c2 0x117c27984c480a7 0xf040e4829f11ae 0x9ac0b88b0b046a) (w 0x25b4231846b1286 0x93c3214069942a 0xb0c24f4083994a 0x58c24883a70f36))) (q (q (w 0xe2418c80831286 0x2af402d873b070e 0x2bcc4e083c5078e 0x25b40c7806904ea) (w 0x1e4c2dc89e11422 0x129c50c8bc3058a 0x125450a877d0fc2 0x119421683f280b7)) (q (w 0x28440ca806988d2 0x16c47e84790efa 0x16e450a87e11432 0x1f8404e8a1880b7) (w 0xd8c1e38c89070e 0x3294235824f06ba 0x285402d863f18ca 0xb143be89e11422)))) (q (q (q (w 0x14e5078a0b00a6 0x72407680930279 0x2cc2c3845f0186 0x2c2c11c8485046a) (w 0x16e136816f0882 0xe2c46a835d075d 0x235c02d88fd04c2 0x25b421684571706)) (q (w 0x283c4f08a11142a 0x1d942538a191412 0x20e24a80531416 0x1f541f081bd097d) (w 0x2ce3ca8a0b07ce 0x20cc4c78b9316ed 0x85e47e816380f2 0x118c041801b0166))) (q (q (w 0x2824507877d13c2 0x129c0ef8a191786 0x14c50589b50eca 0x123c0414275892a) (w 0x14c5048a0f08ae 0x339a041c7651432 0x2af413e81bd097e 0x282c3ce83e70faa)) (q (w 0x85c14fca090efa 0x171446b80830036 0x286425381df04ea 0x12544f087651786) (w 0x14c5048a0f1416 0x5bc2204083936a 0x5363b3814c842f 0xe4c09e845f09e5)))))) (q (q (q (q (q (w 0x167416d8699072a 0x53413088fd097e 0x9b42c380ab187e 0x199433688d70032) (w 0x25b421684571706 0x1df44f08a11142a 0x1d9c1f1863f141e 0x28244da8083017e)) (q (w 0x53602984951416 0xa7c23185c511ad 0x6c0b188fd0166 0x1d9c1f18d6d029a) (w 0x26d4041863f017e 0x1df4505849513c2 0x6e0298a09141e 0x3c0c25980f70c0d))) (q (q (w 0x1fc6cb408392e2 0x72426288d706ce 0x23f41358a7d046a 0xb1401385931bc2) (w 0xb0c71c407f9286 0x1fc23189ac8167 0x284446a80b3101e 0xb1458a877d13c2)) (q (w 0xdf203fc44b0596 0x317a059c3b10126 0x3d424482270122 0xeac26180b3098a) (w 0x23f44238123157a 0x8f4131826111ae 0x129c0ef808300fe 0x28544b687651432)))) (q (q (q (w 0xb1458a84951422 0x6c2258943141e 0x78c0298a091416 0x283c0298a090036) (w 0x14e233809c8037 0x250c0ac805b07f9 0x1e9c3e2861d00a6 0x1294231835d061a)) (q (w 0x25b43ce84290942 0x129c5e189e11422 0x10b45c188d7092a 0x285400d87e11432) (w 0x123c02d407f9416 0x93c130894311fa 0x2e0c46b807f0107 0x129c50c896d085a))) (q (q (w 0x12545058a150fc2 0x250c1ae850a80ff 0xd243ea828d0626 0x1fc0ca802f11fa) (w 0x2784508896d1412 0x285450587e11432 0x16c2cf894280ff 0xd741d7846311fa)) (q (w 0x25b42148ceb0942 0x125425389e11422 0x10b45c188d700fe 0x282c50a87e11432) (w 0x10b45c188d70106 0x1f842538a1912da 0x20e24a8a0b142a 0xca42e28edb0411))))) (q (q (q (q (w 0xcec186800f08c6 0x2af42ae89390f36 0x185406d88fd07ce 0x250c0de850f1912) (w 0x12544f08a1112da 0x285450587e10e1a 0x38da007c02f071a 0x71438882d10e4e)) (q (w 0x1840bc80250312 0x27dc2fe87470eb2 0xe34007848f0a12 0x25b403f85b90106) (w 0x129c0ef870d0f22 0x282c50a801b0fc2 0x141c632400f892a 0x282c21689e11422))) (q (q (w 0x20e216859e80ff 0x2ac0828c5b0401 0x250c17e82170916 0xebc47e827d0106) (w 0x15bc231835b06ba 0x19fc25084a50c2a 0x278450884290cfa 0x2e0c46b863f136a)) (q (w 0x1d46b540bf885a 0x3de2f681b7141a 0x4f4100855900b9 0x357c07480930452) (w 0x16741ab80f706b6 0x5bc10b85870156 0x9844a188fd091e 0x282405f823d049e)))) (q (q (q (w 0x10b45c188d700fe 0x77c50c8bc30f3a 0x282c50a87e1094e 0x1764da800f092a) (w 0x23f414684f915b9 0x1e444b68a09032a 0x19642768ce680ff 0x1e6c16c88d704fa)) (q (w 0xf9c05c8abd0aba 0x1e7465780db11fa 0xe344f08a1112da 0x282c03f85b9005e) (w 0x2244228c228173 0x211c0f5408986ce 0x2bac04488d7077e 0x27dc47e806100f2))) (q (q (w 0x2e44a1848f1062 0x185c03f877f11aa 0x19f433f8c890c2a 0x1741c6802f141a) (w 0x129c0ef800f0c7e 0x27844b687e11432 0x6c3868a0b092a 0x2832007c9b5142a)) (q (w 0x1f8450c8f030552 0x190a02ec00f142a 0x93c6528caf11aa 0x226046840c80ff) (w 0x62458180c511ae 0x105426b84f1004a 0x2c4c11a87470eb2 0x282c2fe8b43061a))))))) (q (q (q (q (q (q (w 0x5c4406896d0fc2 0x1c343c88b6704d6 0x211c07440b9942a 0x2a400c82270a76) (w 0x130c22a83ab077e 0x124424485c511ae 0x250c13580b908c6 0x28644f08a1100fe)) (q (w 0x3c0ca88fd157a 0x285450487e1094e 0x282c4b6805d0036 0x106c258401b892a) (w 0x6430a84a111ae 0x2b84235824f034e 0x18fc63286670cc2 0x65447e8abd0036))) (q (q (w 0x125450487e1094e 0x1740078a151416 0x222c3228d988037 0x361c42b83c30c06) (w 0x171424d842108d2 0x1e0446a83671706 0x1e6c05486828173 0x12442448b810122)) (q (w 0x48c05984c501ea 0x2af44b684c3108e 0x2e205fc94304d6 0x351447e40b984c6) (w 0x2fe22587e1017e 0x1e6c030822903fd 0x2ac61f805f01d2 0x199433680190b0e)))) (q (q (q (w 0x235c1368847017e 0x286425381df0172 0x6c22589430fc2 0x284450a896d00ba) (w 0x3c505849513c2 0x6e216845a801f 0x1b5450a87ed001d 0x21ac24e8eb4801f)) (q (w 0x17612483f116b2 0x18604783ff003d 0x9240478b6100b9 0x3c66189cc817f) (w 0x208459d8a9e801f 0x36e2f085950f26 0x14fc35e841b0f9d 0x18d44fa85ad020a))) (q (q (w 0x118c69b40e98eee 0x4bc2ea80db027e 0x17842ca879301d2 0x354a074c7af001e) (w 0x2c1c43740f78302 0x2542097c4d709f6 0x278a09ec90b0686 0x504042880f1b4e)) (q (w 0x392c0cc819f028e 0x2160cf8a7b0ed6 0x5064e3865112a9 0x14c41b84651275) (w 0x12841068337093a 0x1dac0038ceb0852 0xf444f6414d885a 0x15240a0814d01fa))))) (q (q (q (q (w 0x4fc0b584f5004a 0x175459d816108ea 0x1e4c06c85e11042 0xc20a6c00f0b2a) (w 0xc62198d6d0c42 0x2c920b1c3151b0d 0x67c75980a1025e 0x3c2ca8793033a)) (q (w 0x5c00e80248143 0xc6c04f40178042 0x763b381e71826 0x34fa010c7e5138d) (w 0x17841568a7f1cfa 0xc204fc7770b2a 0xaf41d6403184b6 0x4fc69b829b08c6))) (q (q (w 0x1e4c38b84eb0bb6 0x251a0b8c00f0b2a 0x5e651789b90686 0xc20a0c14113bd) (w 0x10b428341998ed6 0x1c51d89af1276 0x6ee0dd8b4a837b 0x716178833512b1)) (q (w 0x3640a080e91385 0x16542f085d5027e 0x2932074c793001e 0x3a43f280211cee) (w 0x178425485d5027e 0x8600785950f26 0x1ed4074c79d1001 0x217a0f3c02103c7)))) (q (q (q (w 0x33d4022843504fe 0x1ecc2d18bf7080a 0x4c406c80db0e8e 0x9e42ea816b01ea) (w 0x1e4c2ca85e11676 0x118c69b89c281b7 0x175409f81e701b6 0x1e4c00785950bc2)) (q (w 0xf72010c0210f6a 0x29243c98e77190e 0x3c2ca87af1386 0x36e52e84a90daa) (w 0x324c45589f90879 0xbac0a18c1d0592 0x29241628e77011e 0xe04259890b1346))) (q (q (w 0x1b540038a4f1386 0x8406d84a90ed6 0x8f45af83688043 0x1dc1c7841b125e) (w 0x254451f846f1ce6 0xa6c2598a4f057e 0x12544e187811a6e 0x3640038a5d01d2)) (q (w 0x175409f8a7f013e 0xab409887930b2a 0x28cc00780210bc2 0x41422481a280ef) (w 0x2ddc77c892f0362 0x276c1308a8d027a 0x297448587e51cfa 0x1e4c52789c302e2)))))) (q (q (q (q (q (w 0x3c01086d50b2a 0x36e519801700ee 0x822034c0690035 0x4dc0588a3f0396) (w 0x276c6c4817b116e 0x1f1c6a4801900d2 0x174497895116be 0x5c448583bd1346)) (q (w 0x293c4e187810702 0x1c3b585950f26 0x36c03b800f0042 0xa5c3e540219466) (w 0x3be40828b45025e 0x1ddc4ed826116ee 0x1e4c52e890b0fca 0x1b5400783390b2a))) (q (q (w 0xb745bb40778042 0x1dc51940db811e 0xd1c2568a5880ef 0x22646a481590346) (w 0x36241e084d701a2 0x2fc4a881831916 0x24bc0f1849508fa 0x1b5407d890b077a)) (q (w 0x3c19c85950f26 0x16e401083bb1476 0x338a010ca3300ee 0x99c4aa802702a6) (w 0x295c3b5859501b2 0x1de00780210fc2 0x50c4078d8706a1 0x36c5ac819706c6)))) (q (q (q (w 0xe044d186d504c2 0x243c64b80d18ed6 0x1f844e38a5700ee 0x275203bc0070042) (w 0x1ec462540e9829a 0x3a40b8830d0e8e 0x1e042578d3708c6 0x1f842dc81bd046e)) (q (w 0x36436a80770042 0x5ac07a8131027e 0x16543c98b3b0baa 0x843f7800f0bc2) (w 0x10b4739890281d3 0x4c63f788f681eb 0x8407488f501ea 0x8c424c40e980ee))) (q (q (w 0x4242b880c1111e 0x3be4097849d041a 0x9845ac8b771d62 0x3c2ca8793085a) (w 0x8c207ac6d50ed6 0x274c15483551796 0x3d44d783811346 0x1c3b586d5046e)) (q (w 0x8403b80e90fde 0x223420e885680ef 0x13c18540e9910a 0x2a54136823901a6) (w 0x3a44aa84f71866 0x424683835d06c6 0x3ac477c80db027e 0x1441308b5916ee))))) (q (q (q (q (w 0x1e4c3ce89df07fa 0x16e41dd8a3b0b2a 0xce436a890f01f6 0x843f087ef001e) (w 0x127474c404f80ee 0x21ac1f88caf094a 0x14621688ed0132 0x60c645826d083d)) (q (w 0x2e0c47588c300a2 0x27fc47b842d0332 0x3ec2dc83bb1476 0x1c408a82da81a7) (w 0x322c63a8a950eb6 0x3d405f893d12f6 0xeec51d859501a6 0xff402780fb0b72))) (q (q (w 0x3c03b83390f3a 0x56402840d3802e 0xeec51d89ff11ee 0xff402780fb0b72) (w 0x3c03b83390f3a 0x123c0ac405181a6 0x14407a80bf127a 0x16e41dd8a3b01a6)) (q (w 0xce41fe804f01f6 0x1fbc3ce800f00ee 0x3644a3404f8042 0x1a400d890108d6) (w 0x28bc3b5800f0f02 0x264758888480a3 0x24044f48a2f128e 0x4540ac82da80ef)))) (q (q (q (w 0x31d454a875b00e2 0x1c624781831916 0x26e419c83fd00ee 0x1fbc4e8842d00a2) (w 0x13c51b85950f3a 0x5c00780210fc2 0x270c1128a488043 0x1ebc485800f0bc2)) (q (w 0x8415780210822 0x104404f890a809f 0x282028c00f0042 0x9845bb81970e9a) (w 0x276c03bc08f0daa 0x293c02780511386 0x271a027c0070042 0x104452b89df00ee))) (q (q (w 0x1c010804f0fc2 0x1460ca890a809f 0x1de00783390b72 0x1dc3f081950821) (w 0x13e010804f0b72 0x16e402781950371 0x1fc4a8404f8042 0x3c06c89db1386)) (q (w 0x13c527890b000e 0x841118021055e 0x1de01085b9032a 0x233c2bd856f01e5) (w 0x24640b5802509fe 0x2cec26b84c91bbe 0x1f7c00480310baa 0x23d427185e11042)))))))) (q (q (q (q (q (q (q (w 0x27e003877b0b2a 0x641e487b10459 0x275440984eb0712 0x1ed41f8807f0a26) (w 0x4cc3bd89f50f02 0x4fc534800918fe 0x94013804f0ece 0x17842ea816b1676)) (q (w 0x13fc2ba85710b2a 0x1f7c264850100fa 0x3c41084d70042 0x244203ec6d50f26) (w 0x252c01884eb1df6 0x13ac61e40d3927a 0x1f44ea88d1047a 0x1142b780d300fe))) (q (q (w 0x13fc5348bd1034a 0x31fc09f816b004a 0x175459d84d70992 0x20843ef800b0012) (w 0x16543c980d90bc2 0x13c3b38021001e 0x132465e40098daa 0x185430b8705150e)) (q (w 0x3c2dc86810cfe 0xec4313407d893a 0x1b7a069c26d0ef6 0x2aa406980250302) (w 0x15bc2bc88c304da 0x5c40685950f26 0x640328d5e81b7 0x940c080f70bb6)))) (q (q (q (w 0x8f4031884701a6 0x1f1c06d807d01a7 0x1fc47588ed101a 0x2447b89070062) (w 0x3c2ca8793013e 0x1c02787670042 0x1fbc00b86d500ee 0x842dc819500ee)) (q (w 0x128c23684168013 0x144c445881b094a 0x12741f88caf10d6 0x23b406d807c80ef) (w 0xc4475890b00ee 0x28ec3b388f7005e 0xb9436a85b90776 0x3c01080090672))) (q (q (w 0x1fbc485404f809e 0x2419c804f00fb 0x842dc8195001e 0x6453f8a2c8013) (w 0x135c315813f14d2 0x4cc2ea89f50202 0x1e4c2f088210016 0x3c010877b0b2a)) (q (w 0x28ca005c0091372 0x65c050404f8012 0x23c36a89b913d2 0x24010800b1202) (w 0x77c40687c701a6 0x3c01085950f26 0x2744005890102f2 0x13e00b804f0012))))) (q (q (q (q (w 0x76448a81970375 0x28bc4e8804f124a 0x2c48089b913d2 0x2e0048d930012) (w 0x20b440d845913b1 0x46c0608b8d05d2 0x3c4097800100b2 0x2ddc77c819d0142)) (q (w 0x24940c289d1005e 0x27a451785950f26 0x28dc3b3808f1c0a 0x3c19c890110da) (w 0x600480210016 0x164377845905d1 0x4bc61982fd0182 0x3094086835d01e2))) (q (q (w 0xa445bb8ef9033a 0xbc21985310f46 0x27a451785950f26 0x1d9c0478e050776) (w 0xce4480886d146e 0x16e4010800b001e 0x3172027c0010012 0x20643d28947027e)) (q (w 0x23c000804f13a2 0x2c00783391202 0x502000c0090042 0x1f8c48780d90fe2) (w 0x3c00085d1027e 0x2e3f689c28013 0x11ac4a440218002 0x3643f689db02da)))) (q (q (q (w 0x13e00780010bba 0x23dc02cc16d1205 0x3c00085dd009e 0x240108d370fe2) (w 0x3c00085d1027e 0x16bc31880668013 0x13240cd8105021e 0x177400480c1011e)) (q (w 0x2ccc26b85d1027e 0x2600787930002 0x330423b801d1295 0x3643f689db023e) (w 0x1184264863309ae 0x27d400c86550a92 0x18543b38c7f0c4a 0x32ec448877b0b62))) (q (q (w 0x42ee87931666 0x7600b800f0b2a 0xfec482822f07b9 0x2c319879d003a) (w 0xbd420886550952 0x135c23084c90182 0x16c431289f50032 0x2ccc65d88910ef6)) (q (w 0x242ca85dd0f26 0x5c00780010daa 0x100a004c0010fe2 0x3c00480010672) (w 0x26c087891a8017 0x16cc3f886310ef6 0x8f4082856f0d16 0x13240ce819b0ae6)))))) (q (q (q (q (q (w 0x165400580c1011e 0x135c2e8813f0bba 0x7a419c87931666 0x6000800f0012) (w 0x1a6a004c12d0961 0xe6c45584c719a2 0xf643a188090732 0x17ec2fc8a430d1e)) (q (w 0x21417781110212 0x1df433f886b0cfa 0x28143b58c43149a 0x18fc667824f14ba) (w 0x2e0008657146e 0x27200ec27d1abd 0x3b4423684670852 0x318c48d4021885a))) (q (q (w 0x4cc4fa40218042 0x13e3bd85950bc2 0x41421586190a6d 0x1ddc53c85b1125e) (w 0x29744ed85710c2a 0x18fc2ca867f0cfa 0x199c33080190a52 0x293c07d876b0002)) (q (w 0x246a033c00f0bc2 0x93c12189df14f2 0x333c53c80fc810b 0x3c033808518d2) (w 0x276a033c0010cd6 0x293c07d895100ee 0x254412789da810b 0x43358067010a)))) (q (q (q (w 0x106c29f86aa80cf 0x221449787af0482 0x43c52e895113b6 0x3ec0078b771d62) (w 0x984218409b949e 0x274042809a813b 0x3c2ca80671216 0x199c33080190cd6)) (q (w 0x13c02840678002 0x6400785b900ce 0x14600086670cc2 0x144033c7e514b9) (w 0x106c72a8a42810b 0x26e09680090b5e 0x16bc20d8e55147d 0x24bc2f0812d0012))) (q (q (w 0x318c48581a30c2a 0x18fc007867f0cfa 0x433386610032 0x28fa042c0850daa) (w 0x4b41b4841b052a 0x1b54000866716be 0x3c2f08085047a 0x2861218950813f)) (q (w 0x214050809f125d 0x21648580010cd6 0x21403380bf12a1 0x433580fb149e) (w 0x113452c405180a2 0x230c47580678ce6 0x144027890a810b 0x433386610032))))) (q (q (q (q (w 0x16e40288195001e 0x178404d801880a3 0xa441ae8dc68137 0x24cc30c80e714da) (w 0x19f443586150136 0x2e844748ce3049e 0x18fc4878ccf14ae 0x1443f085290cae)) (q (w 0x433386610032 0x26e36a82e5001e 0x2420d855b13a5 0x14a403b802111a2) (w 0x19f430a867f0af2 0x1f8436a83cb0c7e 0x199c330801900a2 0x2600785e10002))) (q (q (w 0x86216881b0949 0x8449e800911ed 0x216444588a913f2 0x1f84294866b0796) (w 0x199c330801900a2 0x19fc2b8876b05ca 0x431f867d0c2e 0x2602887ef0136)) (q (w 0x29ac17f8c350aed 0x2ac31b812d12ee 0x93c468891b0b0e 0x8f400c8ba10486) (w 0x10b42ad89488043 0x18fc2f0802118d2 0x8404c88f68043 0x195c04d80090fde)))) (q (q (q (w 0x1443f086d50cd6 0x3c00086670cc2 0xb9403b88f68013 0xa0c40a4021920e) (w 0x23ac2268ba11186 0x8433e86150c42 0x13c476863f0b2a 0x1f8400484110cd6)) (q (w 0x199c330801900a2 0x23da010c00f0002 0x2641268243010a 0x13c4768021047a) (w 0x19ac32b800f0012 0x433386610032 0xaa43508a468013 0x5cc521800b028e))) (q (q (w 0x63c3358ccf19c6 0x3ac45ac80fb011e 0xf2c5bb8109021e 0x1443f086d50012) (w 0x8c44a4400b8002 0xf2c005805d0043 0x3ec02887e10cd6 0x2ddc0848eb116b2)) (q (w 0x2e00086d50012 0x17605f81491475 0x338c02e894d0041 0x3ac4084800b092a) (w 0x19ac2dc8b7716b2 0x1b5400480fb0002 0x12dc01e836a8017 0xa1c055863700be))))))) (q (q (q (q (q (q (w 0x231c488858706e6 0x8f412a8249013a 0x652010c18f0032 0x2467c80210016) (w 0x18fc00785b900a2 0x433586610cce 0x28dc53c89248013 0x28aa005c42d0856)) (q (w 0x2c51984230ab6 0x6402785e113a2 0x1b5400786670cc2 0x2e00086570012) (w 0x432b80091b25 0x195c00489010016 0x1324120400b8002 0x8c42aa8a3712fe))) (q (q (w 0x7b44248a2b0552 0x3ac40848149028e 0x3c2ca8b77033a 0x251c4f48a2f0cce) (w 0x1b54005808f0cd6 0x8600086570012 0x251c01082470739 0x195c004800b0cd6)) (q (w 0x304c25c40218002 0xcc515835d0386 0x308c2648a230b26 0x640ef86370e0a) (w 0x43201ec9e9145e 0x32bc01e89250866 0x274451984230ece 0x5240a389b90f4a)))) (q (q (q (w 0x2ddc0ce813f01e2 0x28bc3308667001e 0x23c335894713d2 0x195c00486d50016) (w 0x236a01ec0210002 0x9144e8892500ce 0xf411e8247047e 0x244a3800b0042)) (q (w 0x643358657001e 0x600086670cc2 0x24f2004c42d1715 0x2e07e891b0486) (w 0x9b46af842701d5 0xf62c080188043 0x7340e48aab0041 0x2a424481aa8043))) (q (q (w 0x14a027c0170146 0x1466e0846d04c2 0x10b402883630715 0x1c2028ca0114a6) (w 0x290202ec0170cd6 0x17602e89c50c12 0xff42ca805112a6 0x2902028c495031e)) (q (w 0x4b42d784c90bb2 0x16e4028890d198e 0x14650b8931085a 0x14430a878d15b1) (w 0x19e30a86210c3a 0x1c6494812d1209 0x25cc481812d124d 0x187c27e84c900e2))))) (q (q (q (q (w 0x1440338057001a 0x14630a86210c3a 0x14402bce4d14bd 0x28aa028c0511642) (w 0x1fec51640678cae 0x187c264806712e6 0x19e00b800d0432 0x19e03387ed1415)) (q (w 0x132451689731455 0x187c10c800d0cae 0x18540338a15002e 0x161400c406780a2) (w 0x1fb452d40718afe 0x1440338a35010b 0x58423a80e480a3 0x26e21b89a080cf))) (q (q (w 0x187c264897313a5 0x3430a89d5139a 0x133a04ec0510fd6 0x15a46b74037806e) (w 0xdc08883a4813f 0x2cac4ee4037899e 0x146028809d0143 0x27631b862b0031)) (q (w 0x34e212843710ad 0xc9206dc1f113dd 0xfc46e0888f0426 0x98433e849d0812) (w 0x243470780a081cb 0x1fbc4ee40e7946a 0x1f8402e8a5e81d3 0x39452f405d8b2a)))) (q (q (q (w 0x14402e89530fc2 0x12541fe8a0114a6 0x2434073810901d2 0x17650b8a5b146a) (w 0x2c0a072c0170621 0x5c3cd40e7802e 0x3d600b8ac681e7 0x207207bc0171835)) (q (w 0x5c42340fd802e 0x43600b8b9c8203 0x24e208ac0170f7d 0x5c244411b802e) (w 0x4be00b8218823f 0x7ba09bc01708bd 0x5c0fa413d802e 0xe00b80028283))) (q (q (w 0x2aa20a1c017077d 0x5c0234147802e 0x52600b8348808f 0x73a0a6c01704dd) (w 0x5c1024153802e 0x58600b820e82b3 0xa3a0b5c01703f9 0x5c02d4171802e)) (q (w 0x16e042805c802f 0x10ac028852d1481 0x2847268a5f1262 0x35c1258a0280a3) (w 0x1e141628b7a80bb 0x297c2e58a4082e7 0x14402d8a790bc2 0x1412028ca170142)))))) (q (q (q (q (q (w 0x177c50a405b8992 0x9842c8417980a2 0x21920c0cb7702f7 0x6040828c4b160e) (w 0x16543b9827902f6 0x242c50a808f001a 0x1fa4519817900a2 0x1a8c4a8417980a2)) (q (w 0x1e3a0b9ca4902e6 0x5dc1f786d906ea 0x5ca0bbc5e5001a 0x270c3f589db001a) (w 0x5ce028817902ee 0x594625818710c9 0x177c13c87730b2a 0x1f9c0b94177801a))) (q (q (w 0x43c71f405180a2 0x566055815882e7 0x3bfc0b982a71b79 0x16da0b9c55104d2) (w 0x1de471941798e8e 0x191469c85130b06 0x2da20bdc2611a5e 0x5f452041818646)) (q (w 0x15c2f8842d142e 0x15e04280a100a2 0x3872042c0c7016d 0x1ef404e40b78126) (w 0xdc46af80da82fb 0x15c096859b12ee 0x28424a867102fa 0x5f605680ec81b7)))) (q (q (q (w 0x27bc06281d501c9 0x9cc5428239046a 0x1a044c1856a8307 0x28044f587cd08d2) (w 0x2841c0825b14a6 0x296c3f08a5f0c42 0x289c4e286410c8a 0x35b452f418780a2)) (q (w 0x61c0d1ca5b0fc2 0x18e428441878142 0x60c07380a70b0e 0x5bc1398239018a) (w 0x2d0a0c1c093091e 0x2940ed80ed0e3e 0x24c0c1830306e2 0x9cc11a8795002a))) (q (q (w 0xcc20c1c48f02de 0x27bc05686ff0576 0x7440e980e5026e 0x3140618183004a) (w 0x9cc2d08239046a 0x1f841e78b8311ce 0x123c0ef849514b6 0x15c215818702de)) (q (w 0x18fc0d140ad8142 0x220a056c0a1015a 0x2b44a98a5b1db2 0x2b60288a270142) (w 0x222a0c1c42d1a3d 0x19043228187893a 0x1f8452f81831402 0x289c05089c514b6))))) (q (q (q (q (w 0x1720d1ca5300a2 0x27409f80ab005a 0x9ac2a48aad13de 0x1d2c4738187025a) (w 0x1f1c0c181a319ca 0x254c02b8a531402 0x1f8452f83f905a6 0x289c056893114b6)) (q (w 0x28424a89c500a2 0x7c404e402d942e 0x174585811d026e 0x36a027c12d009e) (w 0x8f402b80930146 0x254c3f0826311ce 0x24c452d80a1049e 0x18dc100405d815a))) (q (q (w 0x13c0e48de30156 0x35c02e8ddd1406 0x2b44988057025a 0x98c473823d14b6) (w 0xfe4016824f12a6 0xb650b80a1092a 0x85c05b80ab01b5 0x123c44b8b8311ce)) (q (w 0x297c216805704d6 0x24c452d802d0fc2 0x254a016c0a1015a 0x1f8452f802d0106) (w 0x289c0508a531402 0xb650b8a5b00a2 0x296c01687ed1469 0x13e3668d80805b)))) (q (q (q (w 0x19f202bc2290aed 0x1b643c7405d8886 0x2c840164083801a 0x53c24e817a8143) (w 0x276c13087d3028a 0x2ae52789fd0fd6 0x111c0ce861d1be5 0x9843a58eb10cfa)) (q (w 0x23c05587eb13b6 0xb452789fd0142 0x2865198051144a 0x270a055ce8b147d) (w 0x3452480ab0106 0x1dcc4858051143e 0x1fa4050802d19de 0x1463f38a15005a))) (q (q (w 0x20e6de887f19ed 0xb2050c33f0d4d 0x180c6cf402d80a2 0x281c01240518792) (w 0x138403d85028157 0x2b608782ec80f7 0x248a05bc44f1499 0x37a206bc93302b6)) (q (w 0x127403c85a50212 0xb407d8eb116ee 0x10f429a81c481b7 0x5441ef860312b2) (w 0x1dfc07d876b0322 0x23c01686d507fe 0xa9c395410f81b6 0x140c64e851309be))))))))) (q (q (q (q (q (q (q (q (w 0x19d433c861d0c2e 0x1b541ff877f01f6 0x47606d808f005a 0x16bc2d18e1516bd) (w 0x13242e0819b020a 0x18fc33b84e90a06 0x4f42f3414f811e 0x19b42d080c702fe)) (q (w 0x56400c413d8906 0x15bc09e809d04a2 0x270c08e814f0cf6 0x97c4ed88e5021e) (w 0x1f1c06d823d04c2 0x4e452e80bf12a2 0x293c5248a25125e 0x285436a80fb015a))) (q (q (w 0xb43ce80010be2 0x2fe0008a24815b 0xb450a8749005a 0x15d433b8060821f) (w 0x289426e80db0ae6 0x1df452780fb021e 0x43b580ad0d92 0x16341f24061805a)) (q (w 0x28ca056c5ab114a 0x1aa2030c90b00c2 0x2022087c4e1058e 0x20a09ec84b1946) (w 0xac01640838326 0x53e000802c8057 0x1de421e88af13f1 0x1dac54782b707be)))) (q (q (q (w 0xd2c51f4159805a 0x51409e88aa82f7 0x66c1a585350df2 0xec1428a51056a) (w 0x564047802d0daa 0x4f616a8d7e8077 0x641cb80c70301 0x9448e85250146)) (q (w 0x1f1c2478071027a 0x239401d8105065a 0x3b8413888970c62 0xac2168951125e) (w 0x1fc44ed83fd1d12 0x297450a81591386 0x29240a78a25069a 0x27f401680610f3a))) (q (q (w 0xd3405f402b949e 0x25c40bd403b805a 0x27f404d814f144a 0x297401686c9149e) (w 0x14ac04180ac80c3 0x20cc2b982ab042a 0x4440a78a25178a 0x1b2452789fd00c2)) (q (w 0xac01d8a5d005a 0x1a54514402b9216 0x26da01dc02d0002 0x2a4428040618002) (w 0x4514409b833a 0x1b547588564815b 0x2f2c567808f01f6 0x4f6016876b0552))))) (q (q (q (q (w 0xaa068c0d119c5 0x2b601680ad0fc2 0xfb407d80d1138d 0x4f452140d1805a) (w 0x3441dd8ce304c2 0x2fac01680ad0272 0x2b601680ad0272 0x34601680011075)) (q (w 0x1a209cc0011435 0x1a6016876b0f02 0x1fb42f8855b1439 0x1e7436a814f001e) (w 0x2b4068802b085a 0xaa414e413d805a 0xbec17c847282f7 0x5645478d4d03da))) (q (q (w 0x56601680fb056e 0x5ec01587ef13a5 0x36c08e825f087a 0xdb404786d50ed6) (w 0x2b409e8159005a 0xb436a8e710056 0xdb208ec02b0fda 0xac08e8b490fda)) (q (w 0x98406d411d827a 0x28aa06dc495046e 0x1e742f88a0b02da 0x47406d87ed005a) (w 0xac056813d0b72 0x203c2708cf6815b 0x451040db90fa 0x4f63f68a1a823b)))) (q (q (q (w 0x395a0acc00113c9 0x369c576838b02c6 0x108c1308197101e 0x1dac1c0803b199a) (w 0xee0168159023a 0x277a092c125138d 0x2840fc41599d56 0x258c39e858d0aae)) (q (w 0x1df43648bb7114a 0x286016898f09ba 0x58e1518f131099 0x98409ec0010279) (w 0xb40158b7701a2 0x216c56780da82f7 0xb407d86c91832 0x36e0848111011e))) (q (q (w 0xb408e80690075 0x30641ae82ea8077 0xb407d86c901b6 0x1a60848111011e) (w 0x43c43c85711125 0x26c619803700f6 0x1dac1308b59196e 0xb407d877d0d92)) (q (w 0x2204442813d011e 0x1a417b841d0706 0x44407d80d10076 0xde016811d0212) (w 0xc5c6718a310741 0xa8c4e4884d06c6 0xac3b5817b006e 0x23c01680ad0d92)))))) (q (q (q (q (q (w 0x210c1af8172806f 0x22bc426848b060e 0x338c6eb8e9708b2 0x14ac01680fb0ed6) (w 0x373c211403b82c6 0x193c77a803b050a 0x2ddc0b186770696 0x20cc295801f1d1a)) (q (w 0x1df43648573042a 0x52c3b584dd0dca 0x7e01680fb0142 0x7c08883050105) (w 0x15cc10a852b0142 0x3ec01b84dd1066 0xac01680ad0d92 0x13fc299872c803f))) (q (q (w 0x23fa01bc5750c3a 0xb400f803b8002 0x23dc3f7802a80d3 0x17c402c407b803e) (w 0x23f42dc879d0ce2 0x1a4016828b00f6 0x7c015884f003e 0xae1f68a20803f)) (q (w 0x3b2a02cc0c30049 0x19046c240698c3a 0x4b44e586bc80f7 0x20e00f802d020a) (w 0xe8a04dcc7b0411 0xb43b583a106f2 0x57c050c01f031e 0x24fc73140ad8702)))) (q (q (q (w 0xcc00f818f1c92 0x1dac1c083a30742 0x2042824033805a 0x260452140818af2) (w 0x56c4aa40db949a 0x4260a7802d128a 0x43e0a781590059 0x53c088c7e11449)) (q (w 0xe040a788ad1452 0x4dc0108140823b 0x16040638b670aee 0x23a452c83210cda) (w 0xaa47398e510836 0x7c13587c71486 0x36c38687910106 0x494087811d0212))) (q (q (w 0x12010c02d029e 0x10bc232810b0226 0x96c6b08a6f0522 0x297401080d71396) (w 0x7c0c782e51452 0x49408783810056 0x16016876b029e 0x140ad87e1017d)) (q (w 0x1a546e64005805a 0x7c0028169029e 0x12546714005829e 0x39cc50e4005800a) (w 0x860a789cf085a 0x367429785330a09 0xa6c034805105c2 0xcc1bc885d0c8a))))) (q (q (q (q (w 0x3b9c0cc846908ca 0xb9400d842d0c0e 0x25f4259801f031e 0xae016876b0702) (w 0x1cf44e984530d39 0x24fc71184c107a6 0xcac32384bd08e2 0x7c0c78a7302ba)) (q (w 0x1dac11b80210056 0xb43ce8c2f000a 0x20414e40db829e 0x37dc2a284530052) (w 0x17dc0d081a901a6 0xe044e982a91ce6 0x63c17280db0966 0x8dc010802b003e))) (q (q (w 0xb43ce8c2f000a 0x1ba47314021829e 0xe7c3a08385099a 0x63c15488811366) (w 0x6644dd8029803e 0x844db89af085a 0x30bc00f818f05ca 0xb4002814f0f3a)) (q (w 0xae0b68a1c8043 0x17a4016814f139e 0x259c49340db803e 0x34240df80250082) (w 0xf4c077810b1592 0x5b4234846515da 0x22b421686070106 0x1ed4016876b0036)))) (q (q (q (w 0x7c0a781690bd2 0x1fb44ed401b8702 0x8dc1fc80db0036 0xb4002879d185e) (w 0x7c0a7802102d2 0x26bc0b689ba8037 0x840b485e90036 0x14016814f003e)) (q (w 0x34dc18080a08037 0x342010c381005a 0x9346cc4083892a 0x288c05e8c91106e) (w 0x24fc6dc8739090e 0x11c414d86030b8e 0x29cc0ae832b0c8e 0x12cc00f818f05ca))) (q (q (w 0x3242050c02d0ed6 0x121c2298a230102 0x34c6fb81570a8a 0x7c0c782e5084a) (w 0x20601684b30702 0x191421e861d0389 0x84019860308fe 0x63c1728081015a)) (q (w 0xb43b584b3003e 0x34bc28940218142 0x234132849d088e 0x200c19b884105d6) (w 0x2c541a282a71026 0xb9401082bf0342 0xe044be801f031e 0x202010c0a1005a))))))) (q (q (q (q (q (q (w 0xe041548e730342 0xdc2e0867a8067 0x22bc14d86f90a5e 0x44c21e88131b72) (w 0x188421c81e10216 0xb940198021038e 0x25f4259801f031e 0x284016876b0702)) (q (w 0x8673884950106 0x7c01087f102d1 0x1e7461780050036 0x6a002c14f005a) (w 0xb400780050bfe 0x53c0888a28800b 0x63c17280768037 0x93c0a78a21003e))) (q (q (w 0x87415e86988043 0x6a4266837f070a 0x287415489b31102 0xb94010894502de) (w 0x2884002801f031e 0x8600d842d029e 0x17a400d802b0059 0x7c0a7802102d2)) (q (w 0x6e0a78a0901a2 0x860f98a590031 0x1afa015c2a91ca1 0x31ac38980b702a6) (w 0x2a41908a6309ae 0x17d42c68ef509a6 0x17429282090406 0x191c127886b0c2a)))) (q (q (q (w 0x29640c782e50a1e 0x106c3ca827d025a 0x290c01588e90052 0x53c06b801f02d2) (w 0x56c3bf84950796 0xce002802d0036 0xcc08484f7042d 0x9f4014841b14b2)) (q (w 0xeec521802b11d2 0x6c0ad877f000a 0xb40a780d7025a 0x56c52e8dcf003e) (w 0x2372015c02d0036 0xac2168b830052 0x1dfc00f814f02d2 0x92019c02d0036))) (q (q (w 0x15c100405d8122 0x5c31b858712ee 0x252424780df042e 0x9f4014859f147e) (w 0x10b40c782e5025a 0x7c0a781690056 0x56c24a83cb000a 0xcc016801b0efe)) (q (w 0x6c3bf8028802f 0x249a019c42d005a 0x5e0158033002e 0x17a40b687ed147d) (w 0x5c015802d003e 0x23943f788d0802f 0xae00d86471742 0x2d8c206835f0599))))) (q (q (q (q (w 0x234265807b1ad6 0x23444e98bd10af2 0x6c73880050776 0x2347058bf88067) (w 0x1fbc51f88e512a2 0x338c015803307d6 0xae00b8005003e 0x272019c2c117d9)) (q (w 0x2a41b882090abe 0x1c9c0a9837a80af 0x15a42b0809f07a2 0xc34306866f0b02) (w 0x39407383930832 0xccc01984d50e1a 0x82c323815501a6 0x2b34014841b04fa))) (q (q (w 0x5a44ef801b0efe 0x53c0168005003e 0xcc10b893c8067 0x1d40438057159a) (w 0x6a420d829d14b2 0x276c4e982a90052 0x4b40ad800513be 0xb400d877f1ce2)) (q (w 0x5a4015827d01aa 0xce00b801f029e 0xdbc17382bd02e1 0x106c639835b01ee) (w 0x1fbc51f82a90052 0xac13e803307d6 0x7c0a78169000a 0xae016801b0efe)))) (q (q (q (w 0x5c0158a9b1235 0xa420d809a8057 0x6c016877f13a6 0x4b44b38631029a) (w 0x7c0158281000a 0x1ffc4974005802e 0x1400b802b1236 0x22042678caa800b)) (q (w 0x44c08583831026 0x223c29b883710f6 0xa44223835d0a26 0x96c1e58afb1d3a) (w 0xb9424a847b0856 0x140ad876b031e 0x6c00f814f02d2 0x14b44e94017805a))) (q (q (w 0x7c0a781690c42 0x277c00281df0012 0x5c016801b02b6 0x5e00b8ce28013) (w 0x14b451f87ef0011 0x53c0b486210872 0x260028017003e 0x56c52e80178fda)) (q (w 0x28fa00dc01b005a 0x242f4855b002e 0x1400d8439003e 0xb436a802d001e) (w 0x82004c6b1000b 0xf200bc005089a 0x940488147003a 0x40405981670012)))))) (q (q (q (q (q (w 0x143e3826b0266 0x219c20b80368037 0x11a438588b31176 0x2f5c32286411382) (w 0xb1419784dd0d4a 0x1b543c083bb000e 0x2e400d88de803b 0x1c522894b1252)) (q (w 0x10ec551401f8776 0x219c30e80370ea2 0xd0439b870b1166 0x190432389c10cd2) (w 0xcbc26e8bd70c8a 0x1e041dd8007058a 0x2ea014c0050daa 0x2394497863f00e2))) (q (q (w 0x302c23581a715be 0x351c1e2402b82ba 0x112c0b4402d881e 0xd9c02740338b72) (w 0x32a43404037811a 0x1c25d870b1166 0x137469786cd0776 0x35b43228d6108d2)) (q (w 0x24c4219825b0c42 0x294c01b88e70036 0xde002805513ba 0xfd2014c01d0051) (w 0x8e4557818b00de 0x50c24880c5181a 0x197c33986310246 0x25aa027c00504f6)))) (q (q (q (w 0x15e1e283c9057e 0x141c881270769 0x20e00282888103 0x22202bc31300ad) (w 0x93c03b40898daa 0x26e0838b7680ef 0xe34167817f1589 0x27f4018409f800a)) (q (w 0x34e2050c767125e 0x95404d8e9d1a76 0x1d9c3da86211672 0x2d244a8409b81f6) (w 0x141368146815b 0x2de00282b28167 0xee205dc0050769 0x141d940bd800a))) (q (q (w 0x34600283b6818b 0x49a069c0050ce5 0x1409d40d5800a 0x36e002839081af) (w 0x1dea06fc005022d 0x141c640ef800a 0x41e00283a881ef 0x3ca084c0050f2d)) (q (w 0x140d740f3800a 0x43e00287a48217 0x1f7a088c0050fa9 0x144024113800a) (w 0x4760028814822f 0x101a091c0050d71 0x146114125800a 0x4b60028194824f))))) (q (q (q (q (w 0x183a07ec00501f9 0x14428413b800a 0x4060028100827b 0x238a0a0c00503c9) (w 0x144794147800a 0x4560028114829b 0x25e208dc0050235 0x144c9414f800a)) (q (w 0x556002899482a7 0x3720acc005132d 0x1409540dd800a 0x57e00282b08257) (w 0x6920b1c0050821 0x140c24169800a 0x5be002825682db 0xa0b8c0051339))) (q (q (w 0x141fa4003800a 0x5ee00283e682e7 0x1e7a0c0c00507d1 0x1455e4183800a) (w 0x4ce0028132830b 0xec20c3c0050435 0x140a14191800a 0x64e00284448287)) (q (w 0x3fa02ac00500a9 0x1407040ff800a 0x6560028aae81c3 0x11a017c005005d) (w 0x140a44047800a 0x65e00284508293 0x40a011c0050045 0x140b04103800a)))) (q (q (q (w 0x5ae002816a82c3 0xf5a0c4c0050311 0x1425a4199800a 0x68600284e28337) (w 0x172002c0050269 0x4a60c281b70252 0x63c4a3809918a9 0x36e06d8024826b)) (q (w 0x28d2007c00f142d 0x4648080110272 0x68e4e6805511f9 0x35606a80d70049) (w 0x134c721854100bd 0x3c5407c405f8026 0x56c4ef40d7825e 0x133401c40f993ba))) (q (q (w 0x151440f80df010e 0xb9442b885b1052 0x45c15c403982ae 0x4be2058a5a81bf) (w 0xae20abc76102c9 0x335c18e41a59bfe 0x1db442b888f054a 0x15449e41a98da2)) (q (w 0x15448d41ab91da 0x4cc54541af91d6 0x1544eb41b18bd2 0xca415c41b9920e) (w 0x3bc10480050206 0x21c2a2400581a6 0x4743b08004810f 0x6960d280d08207)))))))) (q (q (q (q (q (w 0x243205dc0df0175 0x34206fc9dd00aa 0x5b447b41bb807e 0x68e0d181af032e) (w 0x5620dec4ab105d 0x105c1b240b18162 0x1a630b8069106e 0x153a0acc6451ad9)) (q (w 0x35b40ac8641197e 0x29c20acc6c50d1e 0x6fe2dc815d0c8e 0x5bc0bc87530fb9) (w 0xd84034416f81a6 0x126c22380698f9a 0x241c46180631bbe 0x61455040638ce2))) (q (q (w 0x16bc610809c830b 0x17c01241c38b46 0x17e09181870b5e 0x47a03ec05500f9) (w 0x2b9202bc46300ae 0x106c17e80d1067a 0xd9c2e28b830802 0x71e12e8b0c838b)) (q (w 0x37ec2e78aeb024d 0x98403c814b0c8e 0x67c01a8c128297 0x36cc17182df1832) (w 0xaf456284631b36 0x4fc13088d501ee 0xd6368812d028a 0x20c0de808b1175)))) (q (q (q (w 0x98403c86ed006a 0x2524368894d028a 0xd6096877f0296 0x9440a1809f0155) (w 0x3bc184848f013a 0x357c01e408b81a6 0x1f1c13681010166 0x3a8424b8520807b)) (q (w 0x111c3e688d5093a 0x860798020813f 0x58a059cd450259 0xb944a2807f0fc2) (w 0x1fe0008a2100c2 0x98c24d855300d1 0x23640448ddf19ca 0x58c01889230036))) (q (q (w 0x28843b4807f0fc2 0xb9403088ff143a 0x1d7408640618002 0x594036806f0326) (w 0x2f940c680e10572 0x4cc07781230252 0x114713830c80d3 0x4840a787b109a6)) (q (w 0x1b6099809d0032 0x3ac05480c901c9 0x357c03685810abe 0x204012406f826e) (w 0x3bc0d980930122 0x274090814e80ff 0x28c07584d30b02 0x1bc2498c0f06a6))))) (q (q (w 0x64c09b807f1abe 0xf42040c13301de 0xc3403685690b02 0xc0c3d98a590572) (w 0x4cc0da806f164e 0x24406d80ba80df 0x772048c1b30126 0x1415c8413002a)) (w 0x41c5938e81034a 0x4cc07781b500de 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761401),(1,8117526754821082947724),(2,1544935863905777366377724884149467249645635544913710030984),(3,1491011),(4,7859029134062751219859),(5,864778000343506977),(6,2040039),(7,2031828),(8,136354475016216),(11,527424723536446026323502203025),(12,14631420108),(13,8892289997670345547921),(14,37783396438947093193170999),(15,180358621494809041836147098984903197289343487217745948),(16,527424722835469751522539241617),(17,1098979476430332051),(18,9798992004),(20,37783396452461191281434679),(21,326708461203582523756712604888144040878111),(22,609138438938087789088779722774),(23,12281454625),(24,4612208489314906546205),(25,8264830443597985144863),(26,2040733264893087943494001973971428978504966167),(27,337600155299490933102662215754767420547127),(28,1182076984055255146549138900995328964928135184),(29,83571004588056),(30,8892289997670345482376),(35,8302025743848871223449),(36,72845455315073572302602373),(39,314458462289900127654096774002877672915089),(40,1315888262555535454928356657560331199283822614),(41,170158797698995300256861072207132731113503),(42,1581209),(43,122108555153450922745978902),(44,716152614832693380),(45,108308875313160),(46,689131017068421252),(47,544758907138968245430515826833),(48,596751480950607603222205440024),(49,3083282824268879017116070333308952),(51,69520577152638178315796614),(52,38385839908666553420281743774863007889),(53,309521583738395428196966457369),(54,343043011858471436558828295212448059990169),(56,123709689569425),(59,4612163453318632841247),(60,47830903496711),(61,563003285842878544),(62,1581080),(63,8006846284880797638793),(64,188590803699435714334195822905225253427492678576316561),(65,31434506451350268615475206),(66,4219253766396932070222623862227076),(67,14647106643980540108809),(68,66526963613713),(69,65289853500007514926981265),(72,9002988473211973410953),(76,1008893188150665249),(77,4612231007314452389913),(78,121510330744989),(79,309517049934625056153391259680),(80,8855139785650052276289),(85,9002984002597694783620),(86,1080950778497785881),(88,7564047865918371463301),(89,53330676473881),(90,594276507640386722961843978386),(91,11611185285),(92,20771641868176076345114081326923178001),(93,1098979476094746756),(94,101166680875141),(95,16107118678),(96,66525151658009),(98,1098981675520901268),(101,74357461319992923332534415),(104,1098981675118133396),(105,14295474325),(106,14295408774),(107,76171514123198722115018908),(108,118211795476633),(110,138001058660500),(111,136347495432216),(112,52291945368091361784529041),(115,16845750444),(116,136355616063552),(119,2007253),(121,12685000861),(122,12819292332),(123,1499315),(124,9150544432842005995584),(125,991299),(126,959367887646474397),(127,86869740339225),(128,1085464827646943377),(129,990909028627644573),(132,864795043981426716),(133,1121531562716496025),(135,12953510038),(136,12282224793),(137,118211795779737),(138,95669055643805),(139,1098979476094951572),(140,436896996302045215),(141,828757999954927769),(142,8117526774614171320477),(143,12819202207),(145,14497259667),(146,32038858752763381045100562),(147,2435096330065307287556),(148,65287897924442826694869137),(149,116010826104980),(150,6510264345),(151,136355548987479),(152,132501352218648),(153,14295441557),(154,67705675501927828048519176),(155,132503634845841),(156,123153423269974),(157,959367887646392473),(158,117108324352147),(160,131951663431710),(161,8117351106189076889745),(163,864726316451348504),(164,118209782317209),(166,1085489568739123372),(169,990912328840544404),(170,1098979476430307476),(171,9002984002599775273092),(172,309516143387879345312399630365),(173,139102516093015),(175,117110270623897),(176,74356575687098712060043397),(177,16912449560),(178,9002984002601855647876),(179,87421443301508),(180,959350843404001413),(181,860274950539501701),(182,117110941868189),(183,71939277612349842508988573),(184,123709756711065),(185,8523413684433934590087),(187,75263565330329148025143444),(188,1130524467246309524),(189,12416639129),(190,62871706577759590912499848),(192,16711622839),(193,16711622809),(194,6789117977787798569096),(195,990910679573004421),(196,138000320405637),(200,72845418304491285621383301),(201,1098981124422738068),(202,138001327259796),(203,117110606323865),(204,684600474036781089),(205,6711410712),(208,100059853537304),(209,846777339554791448),(211,35737819144209),(212,539028040864954250611771221362742277914670),(213,86865713807384),(215,85766202163224),(216,8301994187311371436168),(220,7181172760),(221,9002857882566674948229),(223,74957828498608792896200735),(225,609131789181862062370975883412),(226,332145168439801250782851721017292558155793),(227,35735805804561),(235,9298194941127789568025),(236,1008892088639037473),(253,15033368672),(259,527424421231330254857652379796),(264,534854477731978009061391564837),(271,67405473472649639308132485),(272,17614197988487021086148540720000385068),(277,1013427027905290373),(296,8043753310768690602117),(300,68725986533393),(325,684615321202122776),(329,1130524467044843668),(332,4990062092083231716590814555987993),(341,37783396438949292216434713),(347,5838921735),(348,11544076420),(363,100067236438150),(370,548888),(377,74357719596926305678991495),(382,32038858770779428822024222),(388,9002997515050206601364),(390,76171551048213166906933438),(391,73751264200036359472685117),(399,74357719601440902302056625),(438,132506184319040),(443,8781600543068645941318),(445,1071984270166769830),(470,74357719596932352993378470),(482,34088551759894),(486,819741999438700567),(490,563016480653418504),(507,9187586561773334364313),(511,468427693399597064),(514,5111771402567281864138860839272596),(543,9076883578784056918182),(547,53332153065504),(549,436896996973273119),(558,37783433413497283649462305),(573,436899197473005597),(576,51682885550102),(589,563003284902903825),(590,68725986926624),(617,13691822212),(618,132506587021376),(621,2150158270771006118240178636439596),(627,9076870067983295602854),(644,1126030763625996447),(649,15053020595190753755202),(664,562985691710226461),(674,14647106643980540108804),(679,31133566502751391032377410),(686,1040432681274720431),(713,57177154953221),(718,7674561691126296838279),(720,7637807818416556523665),(738,53330676531217),(766,130857119236286),(769,531478088451285014),(785,73752444949314405359919252),(807,262472306053458110236139733022),(844,824256599485046934),(904,8892375605650314944687),(913,963870386418819095),(918,68726725247036),(922,117661570228358),(930,65287861012938631364616325),(987,309520677154868823049275588645),(995,120410818732189),(1028,1787965337157812228),(1053,14362001472),(1067,1783483730447679532),(1072,103910358917137),(1080,4612172464368527114300),(1093,14942340130748496445506),(1095,14610298737421724516418),(1130,68723839180832),(1183,51682885427219),(1195,68725651431484),(1231,609138438938087798435836461064),(1260,563013732344012859),(1275,8523251546600273862791),(1279,860288144343277592),(1295,14362280022),(1331,972895731106570438),(1343,1040450275608510671),(1351,47832447000596),(1355,828762948696793238),(1388,2040020),(1391,4464535452035601326102),(1411,83015275585544),(1417,4503234731298638596562915014361230),(1418,47832447107091),(1419,468429891281559557),(1420,1966185),(1427,12685090981),(1441,1108016364915245215),(1444,53332152672281),(1449,119989097627475940590428178),(1452,2147688470),(1459,1108016365116547231),(1467,2147688468),(1472,65287861030954679141539975),(1473,53330676514833),(1478,57177826181145),(1482,932341340871843994),(1483,72845455265533977341075592),(1503,63778453209093),(1512,57181114761233),(1518,468429890946179080),(1522,963870386419851397),(1529,119688268350334854356123680),(1530,117659958976631),(1531,73752444949314401802985605),(1537,16912425077),(1538,68723839049745),(1542,1126026915335233695),(1547,4612172464368527310884),(1552,1126035160665809055),(1568,604184562607310149860105363604),(1589,1022438075987951764),(1590,138546250604604),(1592,391848903789715464),(1613,725166961448943632),(1627,468427692728123400),(1631,563007134804754509),(1632,563013731270271035),(1635,977398225181523992),(1650,53332622712849),(1681,609123930094064865856539369559),(1682,468427693399597124),(1687,563003285842878496),(1693,138546250604636),(1718,563003286044024861),(1722,4501284810151336271898),(1738,1581152),(1752,725163654659670032),(1758,15089828501747556081668),(1775,53332488495121),(1780,2150175607069896720337864199553028),(1782,59243748473242993550229637),(1786,144297005587169337887797071298041693143044),(1809,544987237797478422),(1810,563017031751532604),(1816,8855261411980069748766),(1830,16980574328),(1832,57178967015441),(1836,1022438075987558469),(1842,609136323133350497794323972231),(1846,72846377607241261506461832),(1857,436865108451442696),(1860,47833118138393),(1861,56631627538487),(1862,56630687752217),(1895,47832447057945),(1912,72845418304491284816035976),(1924,563003286043746333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x145f280e10571 0x231c03480810122 0x7c09980b91b62 0x744768911129a) (w 0x424a80ef0896 0x300c0b180310daa 0x1e74008806102b6 0x1dc49d400585ca)) (q (w 0x58c1728005137e 0x1e74008806102b6 0x185472c899e800b 0x377c2bc836717a2) (w 0x185422e4069811a 0x17f40b787a7005a 0x5ac128866d061a 0x56c24a813f02ce))) (q (q (w 0xbca016c7910f8e 0x3bc055816500ca 0x70c07981ba80df 0x1bc5fb80410ec2) (w 0x34c077802d036e 0x35d2016c79104d6 0x70401c87ab08ca 0x21c410083330dea)) (q (w 0x13242a0841b01e6 0x1b5407785b5023a 0x14a4069815b02c6 0x34426b81728073) (w 0x1063b0875d06ee 0xe604e80390031 0x20633680cd1625 0xccc37a84db00a1)))) (q (q (q (w 0x106c07988711a4a 0x47429486030992 0x27400c80390b6a 0x58c01880410102) (w 0x1f1c172815b1806 0x1b543c8806904d6 0x2401280ef0326 0x3992020c0d302ce)) (q (w 0x1d7c00c83c7057a 0x3cc068820706fe 0x1042318491023e 0x3bc0b38009004a) (w 0x1063c887c701a6 0x452051c4d10161 0x6b40c48b130196 0x19b40b0830d0bfa))) (q (q (w 0x1e4413587c700da 0x5407780d30326 0x37b42d38002802b 0x54248811f015e) (w 0x424a80410146 0x27c016826b01a6 0x58c172879d0022 0x21c447401582b6)) (q (w 0xaf403d82e9078a 0x15b403984630ade 0x13bc06680810de6 0x27460b85490cda) (w 0xca401280030c2a 0xae400482ff0606 0x9ac3e380d302ce 0x87c0c240038542))))) (q (q (q (q (w 0xa4c10487dd164e 0x10c025826b01a6 0x652004c0b7023e 0x2e5411c81f7035a) (w 0x27433680cf1842 0x2dc08a811f0012 0x9ac06980150006 0x1b5404f802d0f22)) (q (w 0x58c172879d0022 0xe4028400382b6 0x4ac08d837f1842 0x58c018813b01ba) (w 0x34c172815b1806 0x139a004c26b0f8e 0x25405d82bd00ca 0x24150803f05d2))) (q (q (w 0x6cc1ff83d517ba 0x27c016800300ea 0x1c3403488dd11c2 0x3bc031801f0f22) (w 0x440b180310daa 0xb940ad8c030f3a 0x1ba004c0d30416 0x1e44386809d0322)) (q (w 0xfec2f8890500be 0x6c1368101007a 0x1e7424a80d30012 0xc7a004c00117ea) (w 0x15040758c6b0e4e 0x1e44099859d0186 0x3b200ac5870e1a 0x7442da81370a82)))) (q (q (q (w 0x540128599027a 0x161c099816701de 0x4dc0e8813c802b 0x150c2ce80ed004a) (w 0x2d0c00c8587002a 0x560b3870d0f22 0x7e1b8858702f9 0x182c09e80590465)) (q (w 0x134c00c866502a6 0x4cc00a811f003e 0x1604042401582ce 0x1ba00ac0150a2a) (w 0x1e44099801500fe 0x29c026401f8e1a 0x39b41bd402589a2 0x47c09b82d7014a))) (q (q (w 0x1ec45a18b67181a 0x1e4439a80190cca 0x12201cc0130e1a 0x160433680c716ce) (w 0x7c04980250072 0x7e38687910266 0x3bc00a809100dd 0x5638687910266)) (q (w 0x3b416b872706f5 0x1cd401c8587172e 0x10c77880130e1a 0x5600f8015007e) (w 0x24a405c88c51936 0x7400488eb1256 0x58c01886d50002 0x44030815b1806)))))) (q (q (q (q (q (w 0x2600282e50f3a 0xbac210833d0441 0x2e0c24d85c517ba 0x234672836704c6) (w 0x23d448c801b119e 0x1400489bf1376 0x56c0b18c030062 0x1e7436a801100c2)) (q (w 0x16c089400585ca 0x6fc2bc808d143e 0x239c4a989c51496 0x1f9c52086d30022) (w 0x331c2ca8c408013 0x254c0048033143e 0x34c07787e7138a 0x23b40d388c28013))) (q (q (w 0x19a004c00911ea 0x1140ba8a6714fe 0x4a40b2862317ee 0x331c2ca81130246) (w 0x27144a98033143e 0x34c07787e704fa 0x112c50f40098012 0x23d4476890d02ee)) (q (w 0x2606980091202 0x11ac726853102c5 0x27144a989310016 0x2424a87e70022) (w 0x185443081028013 0x1f9c47380111bbe 0x2432005c01b04d6 0x2e005801d8fce)))) (q (q (q (w 0x239c00ac2730029 0x10cc01b8b831496 0x444e28931143e 0x1f840b187e701b2) (w 0x9633580d6803f 0x24140128159143d 0x2404475890d001a 0x58c005801f1206)) (q (w 0xb9400280090fc2 0x231c6d880e2800b 0xf6c03b835b069e 0x5a40218c6d094a) (w 0x3f41878e5101ea 0xa8419381550176 0x57c0bd8111032e 0xbc3ca80f701de))) (q (q (w 0x300c06981df0daa 0x16840bf80968013 0x9b401e808b0322 0x23b446a81c51186) (w 0x241c2f889ff00ee 0x1f8406981630012 0x3dc1dd82e501de 0x4436a8001005e)) (q (w 0x14c48840098f3a 0x300c6368031093a 0xd8c1ae87e102c6 0x65c20d84a50942) (w 0x2e01782e50222 0xa2c47587690061 0x2400589030076 0x26172879d0022))))) (q (q (q (q (w 0x18842ae80f31261 0x191c691867d1496 0x3d40a48163143e 0x254c3f080111482) (w 0x4440cb87e7064e 0x1e5407b815f02f6 0x14004801d005e 0x1c8c04c8b58800b)) (q (w 0x55c05d4009831e 0x7dc11d400b81de 0x53408a80c5019e 0x2f40c5866d023e) (w 0x2c009818704a2 0x48c07780d30612 0x19f403c8de88027 0x300c0968cb71a76))) (q (q (w 0x67436a819f01e2 0x54409c401d811e 0x61c30a801d1372 0x674082800b004e) (w 0x4c3f081d9033e 0x42f883fb0012 0x23c0c784950f3a 0xf340ce4009800e)) (q (w 0x26e2005c08f025a 0x63c04c800b026a 0xfec009400b811e 0x34bc2a740138be2) (w 0x1a3c223801d997e 0x2cc4dd89bd0da6 0x16e4009800d03ae 0x63c24a812d04c2)))) (q (q (q (w 0x2c0fd87e1000e 0x1200fc0050012 0x3b3c4e2400b8016 0x5644de4027825a) (w 0x75c05989bb1232 0x1c0968027001a 0x28b47468a1a804f 0x26e451a800d004a)) (q (w 0x76400587e1004e 0x140c78009003e 0x1a3426b843e8013 0x2efc58b82bd1296) (w 0x25240938083006a 0x4b45a4807901fe 0x3c436a80fb0f2a 0xbc5bb808f033a))) (q (q (w 0x4e474489468017 0x300c018800a803f 0x4b45a4815b01fe 0x1407d8009003e) (w 0x20c23d85128017 0x111c65b80791b7a 0x67407880fb025a 0x1b545bb8593011e)) (q (w 0x3042df87b6803f 0x8443bf89d91982 0x7c5158139146e 0x128463682fd024a) (w 0xd7415080d10836 0xaf45c682e906c6 0x82c3f086991806 0x67409f80f10016))))))) (q (q (q (q (q (q (w 0x1b542f88b77020a 0x63c077879d0002 0x3dc1dd8005011e 0x254a005c009005e) (w 0x1f9c096808f18e2 0x9e3f38a34804b 0x1a3c00e4025804a 0x1b4c2238a011496)) (q (w 0x1c9c1ac401d9482 0x39c38880cf05a2 0x19b428485fd0312 0x34c3e380ab04a2) (w 0x3dc4fb870d01de 0x18fc6b64033891e 0x24c42028759061a 0x27dc0198b4301aa))) (q (q (w 0x17c452f801d0e1a 0x3dc0c7849501de 0x123c3f0802f0f2a 0x1f9c09685b9004a) (w 0x14004800b004e 0x6a45df8808800b 0x11bc26c87390e7a 0x2b7c2408e23127e)) (q (w 0x57432382bf0c06 0x2615b87690232 0x24fc15e863f0759 0x37d42a28057162a) (w 0x133426b888f1116 0x2241ea83ff00f6 0x2344046857917a2 0x275400d87910e1a)))) (q (q (q (w 0x3a2c36987ef11ee 0x56c0b180090356 0x2342005c19b0372 0x4c402a89d5002a) (w 0x6ac00581af04b2 0x56c0b18e8b0012 0x45fa80111076 0x6e40d080070f3a)) (q (w 0x1f9c06f40078336 0x1e00280070017 0x4a00ac7ef1279 0x4e000879d0fde) (w 0x271c49982551d9d 0x26c3f7891a8037 0x2d2400a80130036 0x20ec1b6815b031e))) (q (q (w 0x1f9c07440138002 0x140038013002b 0x157469184d4800f 0x23dc084817b091a) (w 0x3dc0ef816d0346 0x6ba009c19b0f2a 0x4e32380131e12 0x58c009807d028d)) (q (w 0x4008883b02b6 0x1400383bb0f3a 0x2442005c0050016 0x24f44aa816d0136) (w 0xcc48d401182b6 0x3e4155809b13aa 0x2d2400887ef13a6 0x441d80fb0f3a))))) (q (q (q (q (w 0x1e7400085f106da 0x1c0058015031e 0x3a340964005800a 0x1456c800e800f) (w 0x42c00686d8800b 0x2fc663879314b6 0x942005c90b144a 0x2e0401680ab0e2e)) (q (w 0x3e3e3813301de 0x4638b87190041 0x3c00880910005 0x36c452488e5013e) (w 0x254405080290172 0x1da4225812f0062 0x28fc52789fd0f3a 0x242c09980ef1632))) (q (q (w 0x28cc50a800b0f0e 0x1b641fb4003800a 0x296c00687890306 0x1450a890b0006) (w 0xe0028a330166 0x4433685fd0531 0x24bc4728105002e 0x95412f8483151e)) (q (w 0x240ce8951047a 0x1e4436e8a5b025e 0x5443c38a49001a 0x242c047812d000e) (w 0x28cc00189db00aa 0x28fc52789fd142a 0x1dc0974003800a 0x3d46918a49001a)))) (q (q (q (w 0x5ec0a089db022e 0x242c00580550266 0x3bc51f8a4f13fa 0x1e4e1879501ee) (w 0xaf403b813f1c61 0x1e7400f812f033a 0x270c07b8a4f13fa 0x4b40c78199011e)) (q (w 0x28cc50a8003000e 0x2c1c54b4009800a 0x2452d8181015a 0x270c07b8199025a) (w 0xc003808f031e 0x260028a33142a 0x43c497813f1d05 0x23c00489db02da))) (q (q (w 0x285400189c3000e 0x172001c0051466 0x162f481b10e8a 0x3ca003c7ed0005) (w 0x18c40818179181a 0x1bcc32740098cbe 0x38942a485c70f52 0x185400c872d12ae)) (q (w 0x4fc0b3868b0456 0x3014472800500e2 0x2924004892f0866 0x254413b865f1d16) (w 0x48c52d812f0056 0x5c42f487e90f0e 0x19c4485800b0266 0x1651f8a4f13fa)))))) (q (q (q (w 0x50c00884910bf9 0x24bc0828631009e 0x94c4728a8f0cbe 0x6740e38951047a) (w 0x3a340a8806b1492 0x405f812f07f6 0x125452789fd0f3a 0x270c002808f031e)) (q (w 0x11c34380b48003 0x17a40af817b0046 0x302002c0ef0266 0x2764289869709b2) (w 0x36f45f988570c36 0x20c2c9835d16a6 0x1a6415e82eb05d2 0xf54078813f12a2))) (q (q (w 0x67c0ce80791d12 0x2354002890b011e 0x27f400080f7005e 0x300c58c8a3f149e) (w 0x296c05f812f02b6 0xc0038a150fd2 0x46ca89da8003 0x18671000e)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h63 h114 h127 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3316 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z719,Z4097,Z719,Z719⟩,(R u21 Z1449 21),(R u37 Z2291 37)⟩,⟨⟨(R u36 Z154 36),Z3642,(R u36 Z154 36),(R u36 Z154 36)⟩,Z816,(R u127 Z1588 127),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z449 65),Z3931,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1061 85),(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2801 u114 114)⟩,⟨⟨Z556,Z4006,Z556,Z556⟩,(R u57 Z1239 57),Z2047,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z761,Z4127,Z761,Z761⟩,Z1504,Z2345⟩,⟨⟨(R Z272 u5 5),Z3747,(R Z272 u5 5),(R Z272 u5 5)⟩,Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594⟩,⟨⟨Z489,(R Z3950 u42 42),Z489,Z489⟩,(R u85 Z1103 85),(R u101 Z1896 101),(R u128 Z2894 128)⟩,⟨⟨Z593,(R Z4042 u114 114),Z593,Z593⟩,(R (R Z1310 u28 28) u154 154),Z2144,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3469,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z780,(R Z4145 u114 114),Z780,Z780⟩,Z1527,Z2383⟩,⟨⟨(R Z323 u5 5),Z3868,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u20 Z943 20),(R u101 (R u65 Z1692 65) 101),Z2647⟩,⟨⟨Z513,Z3968,Z513,Z513⟩,(R u21 Z1144 21),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1355,Z2188,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,Z796,Z1552,(R u127 Z2420 127)⟩,⟨⟨Z395,Z3912,Z395,Z395⟩,(R u20 Z992 20),(R u36 Z1775 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z533,Z3988,Z533,Z533⟩,Z1190,(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z674,(R Z4081 u42 42),Z674,Z674⟩,Z1392,Z2253,(R u128 (R u127 Z3292 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z723,(R Z4114 u42 42),Z723,Z723⟩,(R Z1470 u157 157),(R u101 Z2310 101)⟩,⟨⟨(R u20 Z158 20),Z3651,(R u20 Z158 20),(R u20 Z158 20)⟩,Z821,(R u127 Z1595 127),(R u128 Z2478 128)⟩,⟨⟨Z462,Z3935,Z462,Z462⟩,(R u85 Z1066 85),(R u37 Z1874 37),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨Z560,(R Z4010 u56 56),Z560,Z560⟩,(R u57 Z1251 57),(R Z2058 u100 100),(R u127 (R u121 Z3026 121) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z765,Z4131,Z765,Z765⟩,Z1511,Z2361⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,(R u20 Z898 20),(R u128 Z1639 128),(R Z2619 u179 179)⟩,⟨⟨Z496,Z3954,Z496,Z496⟩,(R u85 Z1108 85),Z1905,Z2908⟩,⟨⟨Z599,(R Z4046 u56 56),Z599,Z599⟩,Z1316,Z2157,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z784,(R Z4150 u56 56),Z784,Z784⟩,Z1536,Z2391⟩,⟨⟨Z336,Z3898,Z336,Z336⟩,Z954,Z1712,(R u36 Z2655 36)⟩,⟨⟨Z518,(R Z3973 u114 114),Z518,Z518⟩,(R u85 Z1158 85),Z1958,(R u121 Z2932 121)⟩,⟨⟨Z645,Z4065,Z645,Z645⟩,(R (R Z1364 u28 28) u155 155),(R (R Z2194 u44 44) u171 171),(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,(R u65 Z126 65),(R u65 Z126 65)⟩,Z801,Z1558,Z2426⟩,⟨⟨Z403,Z3916,Z403,Z403⟩,(R (R (R u20 Z1013 20) u28 28) u148 148),Z1791,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z541,Z3992,Z541,Z541⟩,(R Z1206 u56 56),(R u101 Z1999 101),(R u57 Z2948 57)⟩,⟨⟨(R Z695 u142 142),Z4085,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1424,Z2262,(R u128 (R u127 Z3296 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3326,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z734,(R Z4118 u42 42),Z734,Z734⟩,(R u85 Z1482 85),(R u101 Z2322 101)⟩,⟨⟨Z172,Z3666,Z172,Z172⟩,(R u21 (R u1 Z836 1) 21),(R u127 Z1599 127),Z2547⟩,⟨⟨Z473,Z3940,Z473,Z473⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1885 37),Z2839⟩,⟨⟨Z566,Z4014,Z566,Z566⟩,(R u121 Z1271 121),(R u57 Z2083 57),(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3424,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z4136,Z771,Z771⟩,Z1515,Z2368⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,Z908,(R u128 Z1648 128),Z2636⟩,⟨⟨Z500,Z3958,Z500,Z500⟩,Z1128,(R u37 Z1910 37),(R u57 Z2918 57)⟩,⟨⟨Z610,Z4051,Z610,Z610⟩,Z1336,Z2166,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3506,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z788,(R Z4155 u56 56),Z788,Z788⟩,Z1540,(R Z2408 u63 63)⟩,⟨⟨(R Z349 u69 69),Z3903,(R Z349 u69 69),(R Z349 u69 69)⟩,Z980,Z1756,(R u20 Z2662 20)⟩,⟨⟨Z522,(R Z3977 u56 56),Z522,Z522⟩,(R u85 Z1168 85),(R u37 Z1962 37),(R u121 Z2936 121)⟩,⟨⟨Z656,Z4070,Z656,Z656⟩,Z1372,Z2217,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,Z807,Z1570,Z2435⟩,⟨⟨(R u1 Z408 1),Z3921,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1046 21),Z1811,Z2753⟩,⟨⟨Z545,Z3998,Z545,Z545⟩,Z1224,(R u36 Z2016 36),(R u57 Z2955 57)⟩,⟨⟨Z704,Z4089,Z704,Z704⟩,Z1432,(R Z2274 u100 100),(R u128 (R u127 Z3300 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z749 u143 143),(R Z4122 u42 42),(R Z749 u143 143),(R Z749 u143 143)⟩,Z1496,Z2333⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3697,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u85 (R u65 Z862 65) 85),Z1609,(R Z2562 u178 178)⟩,⟨⟨(R Z483 u42 42),Z3945,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u127 Z2850 127)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4037,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1294,(R u121 Z2100 121),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3430,(R Z61 u130 130),(R Z61 u130 130)⟩,⟨Z775,(R Z4141 u114 114),Z775,Z775⟩,Z1519,Z2374⟩,⟨⟨Z300,Z3824,Z300,Z300⟩,(R (R Z932 u84 84) u114 114),(R u37 (R u1 Z1666 1) 37),Z2643⟩,⟨⟨Z504,Z3964,Z504,Z504⟩,(R u21 Z1132 21),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z614,Z4056,Z614,Z614⟩,Z1340,Z2170,Z3167⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3522,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z792,Z4159,Z792,Z792⟩,Z1546,Z2415⟩,⟨⟨Z369,Z3908,Z369,Z369⟩,(R Z984 u84 84),(R u36 Z1770 36),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨⟨Z529,Z3984,Z529,Z529⟩,Z1180,(R Z1983 u167 167),(R u121 Z2940 121)⟩,⟨⟨(R Z668 u69 69),Z4074,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1388,Z2221,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3632,(R u20 Z149 20),(R u20 Z149 20)⟩,Z811,(R u127 Z1583 127),Z2450⟩,⟨⟨(R u65 Z434 65),Z3926,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1052 21),(R u36 Z1822 36),(R Z2776 u56 56)⟩,⟨⟨Z550,(R Z4002 u114 114),Z550,Z550⟩,(R Z1231 u84 84),(R u36 Z2029 36),(R u121 Z2979 121)⟩,⟨⟨Z713,Z4093,Z713,Z713⟩,(R Z1442 u84 84),(R u37 Z2281 37),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z720,Z4098,Z720,Z720⟩,(R u21 Z1452 21),(R Z2299 u173 173)⟩,⟨⟨(R u20 Z155 20),Z3644,(R u20 Z155 20),(R u20 Z155 20)⟩,Z817,(R u127 Z1589 127),Z2472⟩,⟨⟨Z455,(R Z3932 u114 114),Z455,Z455⟩,(R u85 Z1062 85),(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2802 u114 114)⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,(R u57 Z1242 57),Z2051,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z762,Z4128,Z762,Z762⟩,Z1506,(R Z2354 u42 42)⟩,⟨⟨Z284,Z3750,Z284,Z284⟩,(R u20 Z894 20),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2615 u179 179)⟩,⟨⟨Z491,Z3951,Z491,Z491⟩,(R u85 Z1104 85),(R u101 Z1898 101),(R u128 Z2896 128)⟩,⟨⟨Z594,Z4043,Z594,Z594⟩,(R (R Z1311 u28 28) u154 154),Z2148,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,(R Z4146 u114 114),Z781,Z781⟩,Z1529,Z2386⟩,⟨⟨Z331,Z3895,Z331,Z331⟩,(R u20 Z944 20),(R u101 (R u65 Z1698 65) 101),Z2649⟩,⟨⟨Z515,(R Z3970 u42 42),Z515,Z515⟩,(R Z1154 u151 151),(R u101 Z1940 101),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R Z640 u5 5),(R Z4061 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1358,(R (R Z2191 u44 44) u171 171),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,Z797,Z1553,Z2421⟩,⟨⟨Z400,Z3913,Z400,Z400⟩,(R u20 Z995 20),Z1782,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z534,Z3989,Z534,Z534⟩,(R u20 Z1193 20),(R u101 Z1996 101),(R u121 Z2945 121)⟩,⟨⟨Z675,(R Z4082 u42 42),Z675,Z675⟩,Z1393,Z2256,(R u128 (R u127 Z3293 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z724,(R Z4115 u42 42),Z724,Z724⟩,(R u85 Z1475 85),(R u101 Z2311 101)⟩,⟨⟨(R u36 Z159 36),Z3661,(R u36 Z159 36),(R u36 Z159 36)⟩,Z822,Z1596,Z2483⟩,⟨⟨Z465,(R Z3936 u56 56),Z465,Z465⟩,(R u85 Z1068 85),(R u37 Z1878 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z562,Z4011,Z562,Z562⟩,Z1256,Z2064,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z767,(R Z4133 u114 114),Z767,Z767⟩,Z1512,Z2362⟩,⟨⟨Z288,Z3813,Z288,Z288⟩,(R u20 Z899 20),(R u128 Z1642 128),(R Z2620 u179 179)⟩,⟨⟨Z497,Z3955,Z497,Z497⟩,(R u85 Z1110 85),(R u37 Z1906 37),(R u57 Z2914 57)⟩,⟨⟨Z600,Z4047,Z600,Z600⟩,Z1325,Z2161,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z785,Z4151,Z785,Z785⟩,Z1537,Z2395⟩,⟨⟨Z343,Z3899,Z343,Z343⟩,Z956,(R u36 Z1724 36),(R u20 Z2656 20)⟩,⟨⟨Z519,Z3974,Z519,Z519⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R u121 Z2933 121)⟩,⟨⟨Z647,Z4066,Z647,Z647⟩,(R (R Z1365 u28 28) u155 155),(R (R Z2195 u44 44) u171 171),(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R u65 Z127 65),(R u65 Z127 65)⟩,Z804,Z1559,(R u127 Z2427 127)⟩,⟨⟨Z404,Z3918,Z404,Z404⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z542,(R Z3995 u42 42),Z542,Z542⟩,Z1216,(R u101 Z2000 101),(R u57 Z2950 57)⟩,⟨⟨(R Z696 u142 142),Z4086,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1426,Z2265,(R u128 (R u127 Z3297 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z743,(R Z4119 u42 42),Z743,Z743⟩,(R u85 Z1487 85),Z2325⟩,⟨⟨Z178,Z3668,Z178,Z178⟩,(R u21 (R u1 Z842 1) 21),Z1600,Z2548⟩,⟨⟨Z476,Z3941,Z476,Z476⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u127 Z2840 127)⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,(R u121 Z1274 121),(R Z2086 u42 42),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3425,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z772,(R Z4137 u56 56),Z772,Z772⟩,Z1516,Z2370⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,Z926,(R u128 Z1651 128),Z2639⟩,⟨⟨Z501,Z3959,Z501,Z501⟩,Z1129,(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨⟨Z611,Z4052,Z611,Z611⟩,Z1337,Z2167,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z789,Z4156,Z789,Z789⟩,Z1543,(R u127 Z2411 127)⟩,⟨⟨(R Z352 u69 69),Z3904,(R Z352 u69 69),(R Z352 u69 69)⟩,Z981,(R (R Z1761 u100 100) u114 114),(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨Z524,Z3978,Z524,Z524⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u121 Z2937 121)⟩,⟨⟨Z657,(R Z4071 u114 114),Z657,Z657⟩,Z1373,Z2218,(R u128 (R u127 Z3240 127) 128)⟩⟩,⟨⟨⟨Z139,Z3608,Z139,Z139⟩,Z808,(R Z1577 u63 63),Z2437⟩,⟨⟨(R u1 Z411 1),Z3923,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1048 21),(R Z1813 u100 100),Z2770⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,Z1228,Z2020,(R u121 Z2975 121)⟩,⟨⟨Z705,Z4090,Z705,Z705⟩,Z1433,(R Z2275 u100 100),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z753,Z4124,Z753,Z753⟩,Z1500,Z2339⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3703,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R u85 (R u65 Z868 65) 85),Z1614,(R Z2563 u178 178)⟩,⟨⟨(R Z484 u42 42),Z3946,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1083 21),(R u101 Z1892 101),(R u127 Z2852 127)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4039 u42 42),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1296,(R u121 Z2102 121),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3443,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,(R Z4142 u114 114),Z776,Z776⟩,Z1520,Z2376⟩,⟨⟨Z305,Z3825,Z305,Z305⟩,(R (R Z933 u84 84) u114 114),(R u37 (R u1 Z1672 1) 37),Z2644⟩,⟨⟨Z505,Z3965,Z505,Z505⟩,(R u21 Z1133 21),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨Z615,(R Z4057 u114 114),Z615,Z615⟩,Z1341,Z2181,Z3168⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z793,(R Z4162 u56 56),Z793,Z793⟩,Z1548,(R u127 Z2416 127)⟩,⟨⟨(R Z375 u136 136),Z3909,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z985 u84 84),(R u36 Z1771 36),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨⟨Z530,Z3985,Z530,Z530⟩,Z1182,(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),(R Z4075 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1389,Z2222,(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3635,(R u36 Z150 36),(R u36 Z150 36)⟩,Z812,Z1585,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z437 65),Z3927,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1057 21),(R u36 Z1825 36),(R Z2777 u56 56)⟩,⟨⟨Z551,Z4003,Z551,Z551⟩,(R Z1233 u84 84),(R Z2035 u56 56),(R u121 Z2982 121)⟩,⟨⟨Z714,Z4094,Z714,Z714⟩,(R Z1445 u84 84),(R u37 Z2284 37),(R u128 Z3307 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z721,Z4099,Z721,Z721⟩,(R u21 Z1456 21),(R u101 Z2304 101)⟩,⟨⟨(R u36 Z156 36),Z3645,(R u36 Z156 36),(R u36 Z156 36)⟩,Z818,Z1591,(R u128 Z2473 128)⟩,⟨⟨Z459,Z3933,Z459,Z459⟩,(R u85 Z1064 85),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2803⟩,⟨⟨Z558,Z4008,Z558,Z558⟩,(R u57 Z1245 57),Z2052,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z763,(R Z4129 u56 56),Z763,Z763⟩,Z1507,Z2356⟩,⟨⟨Z285,Z3752,Z285,Z285⟩,(R u20 Z896 20),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2616 u179 179)⟩,⟨⟨Z492,Z3952,Z492,Z492⟩,(R u85 Z1105 85),(R u101 Z1901 101),(R u128 Z2902 128)⟩,⟨⟨Z596,Z4044,Z596,Z596⟩,(R (R Z1312 u28 28) u154 154),Z2150,Z3102⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z782,Z4148,Z782,Z782⟩,Z1532,Z2387⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,(R u20 Z945 20),(R u101 (R u65 Z1703 65) 101),(R u36 Z2650 36)⟩,⟨⟨Z516,Z3971,Z516,Z516⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u121 Z2930 121)⟩,⟨⟨(R Z643 u5 5),Z4062,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1362 u28 28) u155 155),(R (R Z2192 u44 44) u171 171),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3548,(R u65 Z118 65),(R u65 Z118 65)⟩,Z798,Z1554,(R u127 Z2424 127)⟩,⟨⟨Z401,(R Z3914 u56 56),Z401,Z401⟩,(R u20 Z1001 20),Z1784,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z538,Z3990,Z538,Z538⟩,Z1196,(R u101 Z1997 101),Z2946⟩,⟨⟨Z690,Z4083,Z690,Z690⟩,Z1421,Z2259,(R u128 (R u127 Z3294 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z730,(R (R Z4116 u42 42) u114 114),Z730,Z730⟩,(R u85 Z1478 85),(R u101 Z2317 101)⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z3663,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z827,(R u127 Z1597 127),Z2488⟩,⟨⟨Z470,Z3937,Z470,Z470⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R u127 Z2837 127)⟩,⟨⟨Z564,Z4012,Z564,Z564⟩,(R u121 Z1265 121),(R u57 Z2076 57),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z768,Z4134,Z768,Z768⟩,Z1513,Z2366⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,Z901,(R u128 Z1645 128),Z2627⟩,⟨⟨Z498,Z3956,Z498,Z498⟩,(R u85 Z1111 85),(R u37 Z1907 37),(R u57 Z2915 57)⟩,⟨⟨Z601,Z4048,Z601,Z601⟩,Z1327,Z2164,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z87,Z3503,Z87,Z87⟩,⟨Z786,Z4152,Z786,Z786⟩,Z1538,Z2400⟩,⟨⟨Z344,Z3901,Z344,Z344⟩,Z962,(R u36 Z1728 36),(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨Z520,Z3975,Z520,Z520⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R u121 Z2934 121)⟩,⟨⟨Z648,(R Z4068 u42 42),Z648,Z648⟩,(R (R Z1366 u28 28) u155 155),Z2201,Z3193⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3599,(R u65 Z128 65),(R u65 Z128 65)⟩,Z805,Z1561,(R u127 Z2428 127)⟩,⟨⟨Z405,Z3919,Z405,Z405⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z543,(R Z3996 u42 42),Z543,Z543⟩,Z1218,Z2009,(R u57 Z2951 57)⟩,⟨⟨(R Z697 u142 142),(R Z4087 u114 114),(R Z697 u142 142),(R Z697 u142 142)⟩,Z1427,(R Z2270 u100 100),(R u128 (R u127 Z3298 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z745 u143 143),(R (R Z4120 u42 42) u56 56),(R Z745 u143 143),(R Z745 u143 143)⟩,(R u85 Z1490 85),Z2329⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3670,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u21 (R u1 Z847 1) 21),Z1606,Z2551⟩,⟨⟨(R Z481 u42 42),Z3942,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u127 Z2841 127)⟩,⟨⟨Z570,Z4035,Z570,Z570⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R u127 (R u121 Z3038 121) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z773,Z4138,Z773,Z773⟩,Z1517,Z2372⟩,⟨⟨(R Z296 u69 69),Z3821,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z930 u84 84),Z1653,Z2641⟩,⟨⟨Z502,Z3961,Z502,Z502⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R u57 Z2922 57)⟩,⟨⟨Z612,(R Z4054 u42 42),Z612,Z612⟩,Z1338,Z2168,Z3158⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z790,Z4157,Z790,Z790⟩,Z1544,Z2413⟩,⟨⟨Z353,Z3905,Z353,Z353⟩,Z982,(R Z1763 u114 114),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u121 Z2938 121)⟩,⟨⟨Z660,Z4072,Z660,Z660⟩,Z1375,Z2219,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,Z809,(R Z1579 u63 63),Z2439⟩,⟨⟨(R u1 Z415 1),Z3924,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1049 21),(R Z1814 u100 100),Z2771⟩,⟨⟨Z547,Z4000,Z547,Z547⟩,(R Z1229 u84 84),(R u36 Z2022 36),(R u121 Z2976 121)⟩,⟨⟨Z706,Z4091,Z706,Z706⟩,Z1436,Z2276,(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z756,(R Z4125 u114 114),Z756,Z756⟩,Z1501,Z2343⟩,⟨⟨(R Z270 u5 5),Z3743,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R u65 Z873 65) 85),Z1620,(R Z2565 u178 178)⟩,⟨⟨Z486,Z3947,Z486,Z486⟩,(R u21 Z1085 21),(R u101 Z1894 101),Z2855⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4040,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1305,(R u121 Z2106 121),Z3052⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3447,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z777,(R Z4143 u114 114),Z777,Z777⟩,Z1521,Z2379⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,Z936,(R u37 (R u1 Z1677 1) 37),Z2645⟩,⟨⟨Z506,Z3966,Z506,Z506⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨Z616,Z4058,Z616,Z616⟩,Z1352,Z2183,Z3175⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z794,(R Z4163 u56 56),Z794,Z794⟩,Z1549,Z2417⟩,⟨⟨(R Z379 u136 136),(R Z3910 u114 114),(R Z379 u136 136),(R Z379 u136 136)⟩,Z988,(R u36 Z1773 36),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,(R u20 Z1187 20),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),Z4076,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1390,Z2250,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3639,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,Z814,(R u127 Z1586 127),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z443 65),(R Z3929 u42 42),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z1831 36),Z2794⟩,⟨⟨Z554,Z4004,Z554,Z554⟩,(R Z1234 u84 84),Z2045,(R u57 Z3001 57)⟩,⟨⟨Z717,(R Z4095 u56 56),Z717,Z717⟩,(R Z1446 u84 84),(R u37 Z2287 37),(R u128 Z3308 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z722,Z4100,Z722,Z722⟩,(R u21 Z1458 21),(R u101 Z2307 101)⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z3649,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z820,(R u127 Z1592 127),(R u128 Z2477 128)⟩,⟨⟨Z460,Z3934,Z460,Z460⟩,(R u85 Z1065 85),(R u37 Z1873 37),Z2806⟩,⟨⟨Z559,(R Z4009 u56 56),Z559,Z559⟩,(R u57 Z1248 57),Z2053,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z764,Z4130,Z764,Z764⟩,Z1510,Z2359⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,(R u20 Z897 20),(R u128 Z1636 128),(R Z2618 u179 179)⟩,⟨⟨Z495,(R Z3953 u114 114),Z495,Z495⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R u128 Z2903 128)⟩,⟨⟨Z597,Z4045,Z597,Z597⟩,(R (R Z1314 u28 28) u154 154),Z2154,Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z783,Z4149,Z783,Z783⟩,Z1533,Z2389⟩,⟨⟨Z335,Z3897,Z335,Z335⟩,(R u20 Z946 20),(R u101 (R u65 Z1704 65) 101),(R u20 Z2651 20)⟩,⟨⟨Z517,Z3972,Z517,Z517⟩,(R u85 Z1157 85),Z1957,(R u121 Z2931 121)⟩,⟨⟨(R Z644 u5 5),Z4063,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1363 u28 28) u155 155),(R (R Z2193 u44 44) u171 171),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R u65 Z125 65),(R u65 Z125 65)⟩,Z799,Z1556,(R u127 Z2425 127)⟩,⟨⟨Z402,Z3915,Z402,Z402⟩,(R (R (R u20 Z1011 20) u28 28) u148 148),Z1785,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z539,Z3991,Z539,Z539⟩,(R u20 Z1199 20),(R u101 Z1998 101),(R u57 Z2947 57)⟩,⟨⟨Z691,Z4084,Z691,Z691⟩,Z1423,Z2261,(R u128 (R u127 Z3295 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z731,(R Z4117 u42 42),Z731,Z731⟩,(R u85 Z1481 85),(R u101 Z2320 101)⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z3665,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z830,(R u127 Z1598 127),(R u57 Z2490 57)⟩,⟨⟨Z471,Z3938,Z471,Z471⟩,(R u85 Z1073 85),(R u37 Z1882 37),Z2838⟩,⟨⟨Z565,Z4013,Z565,Z565⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z769,Z4135,Z769,Z769⟩,Z1514,Z2367⟩,⟨⟨Z290,Z3817,Z290,Z290⟩,Z903,(R u128 Z1647 128),Z2630⟩,⟨⟨Z499,(R Z3957 u56 56),Z499,Z499⟩,(R u85 Z1112 85),(R u37 Z1908 37),(R u57 Z2917 57)⟩,⟨⟨Z603,Z4050,Z603,Z603⟩,Z1335,Z2165,(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z787,(R Z4154 u56 56),Z787,Z787⟩,Z1539,(R Z2406 u63 63)⟩,⟨⟨Z346,Z3902,Z346,Z346⟩,Z979,(R Z1737 u42 42),(R u36 Z2661 36)⟩,⟨⟨Z521,Z3976,Z521,Z521⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨Z650,Z4069,Z650,Z650⟩,Z1369,Z2205,Z3209⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3601,(R u65 Z129 65),(R u65 Z129 65)⟩,Z806,Z1565,Z2430⟩,⟨⟨Z406,Z3920,Z406,Z406⟩,(R u21 Z1045 21),Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z544,Z3997,Z544,Z544⟩,Z1222,Z2011,(R u57 Z2953 57)⟩,⟨⟨Z702,(R Z4088 u114 114),Z702,Z702⟩,Z1430,(R Z2273 u100 100),(R u128 (R u127 Z3299 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u143 143),(R Z4121 u42 42),(R Z748 u143 143),(R Z748 u143 143)⟩,(R u85 Z1493 85),Z2332⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3689,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u21 (R u1 Z849 1) 21),Z1608,Z2560⟩,⟨⟨(R Z482 u42 42),Z3944,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u127 Z2849 127)⟩,⟨⟨Z576,Z4036,Z576,Z576⟩,Z1288,(R u121 Z2096 121),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z774,Z4139,Z774,Z774⟩,Z1518,Z2373⟩,⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z931 u84 84) u114 114),Z1659,Z2642⟩,⟨⟨Z503,Z3962,Z503,Z503⟩,(R u21 Z1131 21),(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨⟨Z613,Z4055,Z613,Z613⟩,Z1339,Z2169,Z3166⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3521,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z791,Z4158,Z791,Z791⟩,Z1545,(R u127 Z2414 127)⟩,⟨⟨Z359,(R Z3907 u42 42),Z359,Z359⟩,(R Z983 u84 84),Z1765,Z2678⟩,⟨⟨Z528,Z3983,Z528,Z528⟩,(R u85 Z1171 85),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨(R Z666 u69 69),Z4073,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1384,Z2220,(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3613,(R u20 Z147 20),(R u20 Z147 20)⟩,Z810,Z1582,Z2444⟩,⟨⟨(R u1 Z417 1),Z3925,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1050 21),(R Z1815 u100 100),Z2773⟩,⟨⟨Z548,(R Z4001 u114 114),Z548,Z548⟩,(R Z1230 u84 84),Z2026,(R u121 Z2978 121)⟩,⟨⟨Z707,Z4092,Z707,Z707⟩,(R Z1441 u84 84),(R u37 Z2278 37),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z757,Z4126,Z757,Z757⟩,Z1503,Z2344⟩,⟨⟨(R Z271 u5 5),Z3746,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 (R u65 Z875 65) 85),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2567 u178 178)⟩,⟨⟨Z488,Z3948,Z488,Z488⟩,(R u21 Z1086 21),(R u101 Z1895 101),(R u128 Z2893 128)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4041,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R (R Z1309 u28 28) u154 154),(R u121 Z2109 121),(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z778,(R (R Z4144 u56 56) u114 114),Z778,Z778⟩,Z1525,Z2382⟩,⟨⟨(R Z321 u5 5),Z3866,(R Z321 u5 5),(R Z321 u5 5)⟩,(R u20 Z941 20),(R u37 (R u1 Z1678 1) 37),Z2646⟩,⟨⟨Z512,Z3967,Z512,Z512⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z617,Z4059,Z617,Z617⟩,Z1353,Z2185,Z3178⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z795,Z4165,Z795,Z795⟩,Z1550,(R u127 Z2418 127)⟩,⟨⟨Z392,Z3911,Z392,Z392⟩,(R u20 Z990 20),(R u36 Z1774 36),Z2700⟩,⟨⟨Z532,Z3987,Z532,Z532⟩,(R u20 Z1188 20),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨Z671,Z4077,Z671,Z671⟩,Z1391,Z2252,(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3641,(R u20 Z153 20),(R u20 Z153 20)⟩,Z815,Z1587,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z447 65),Z3930,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1060 85),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2795⟩,⟨⟨Z555,Z4005,Z555,Z555⟩,Z1235,Z2046,(R u57 Z3002 57)⟩,⟨⟨Z718,(R Z4096 u56 56),Z718,Z718⟩,Z1447,(R u37 Z2290 37),(R u128 Z3310 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
