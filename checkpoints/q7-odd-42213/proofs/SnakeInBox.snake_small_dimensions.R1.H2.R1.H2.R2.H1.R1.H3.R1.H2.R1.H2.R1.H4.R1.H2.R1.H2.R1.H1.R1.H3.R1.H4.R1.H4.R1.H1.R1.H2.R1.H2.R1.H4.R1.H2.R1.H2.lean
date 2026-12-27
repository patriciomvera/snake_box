import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2740175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (lf 4094042157) (lf 12027736546106338197510) (lf 132507057823917)) (node (node (lf 1384585) (lf 100067638165556) (lf 1384585) (lf 1384585)) (lf 8855234388183685070992) (lf 62128917192721) (lf 2056437)) (node (node (lf 50029859676187) (lf 15772418144) (lf 50029859676187) (lf 50029859676187)) (lf 4501284810151336230938) (lf 15101304989) (lf 141304224522429)) (node (lf 6641602578041397330052) (lf 96111964126363120197550110) (lf 130307766132901) (lf 3178821))) (node (node (node (lf 1409359877) (lf 15771877406) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 792713258540826760) (lf 12214517814) (lf 792713258540826760) (lf 792713258540826760)) (lf 4279914871868140961812) (lf 8855446076609906966672) (lf 958565)) (node (node (lf 121508719730843) (lf 16912449643) (lf 121508719730843) (lf 121508719730843)) (lf 35738221977629) (lf 52232909938719) (lf 9445881521099734106302)) (node (lf 127005338443943) (lf 140200551768223) (lf 9076870068535266394278) (lf 3293521))) (node (node (node (lf 13221666949) (lf 704547) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 29139004465171) (lf 15772155968) (lf 29139004465171) (lf 29139004465171)) (lf 531455546046693414) (lf 134155184144532) (lf 8523800663)) (node (lf 53328528777233) (lf 139100906021021) (lf 1144037465621479582) (lf 1157564758318907584)) (node (lf 3837174995301750308872) (lf 106115557171377) (lf 132506789404901) (lf 3219847))) (node (node (node (lf 1122313) (lf 17046683683) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 6375989319) (lf 8892402629997261095088)) (node (node (lf 12147990677) (lf 16107724912) (lf 12147990677) (lf 12147990677)) (lf 4362543145) (lf 16846119067) (lf 17114833147)) (node (lf 55528894308389) (lf 35738356244535) (lf 140752589652176) (lf 3178789)) (node (lf 8560118009301034123400) (lf 1728707) (lf 1958123) (lf 138548129792016)))) (node (node (node (node (lf 9518817198302440767492) (lf 10940039198) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 918828891648401540) (lf 12080300084) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 14027448465) (lf 2056439)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (lf 16845873339) (lf 14832738461) (lf 9445872513900345131196)) (node (lf 1368103) (lf 140200686117051) (lf 9003074085041039229092) (lf 3342661))) (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 1925325) (lf 110621361574202983892762670)) (node (node (lf 936845489248256136) (lf 12214689846) (lf 936845489248256136) (lf 936845489248256136)) (lf 103916265447589) (lf 12470404365078690807826) (lf 7852564533)) (node (node (lf 990895282651873428) (lf 138554572243056) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723839311901) (lf 69825364418591) (lf 9408965512754617893054)) (node (lf 127005875364007) (lf 1581121) (lf 9076870067985174806694) (lf 3211615))) (node (node (node (lf 2617319431) (lf 15301640227) (lf 2617319431) (lf 2617319431)) (lf 35737416622097) (lf 14832771277) (lf 508967238281003088)) (node (node (lf 1220755) (lf 704579) (lf 1220755) (lf 1220755)) (lf 16577405111) (lf 794711) (lf 7986667575)) (node (lf 303139) (lf 106115557073053) (lf 53332690051153) (lf 3227907)) (node (lf 97318121824393) (lf 9445602264933595545776) (lf 132506789404841) (lf 92368640737296))) (node (node (node (lf 9731907719) (lf 105564391079976) (lf 9731907719) (lf 9731907719)) (lf 132503030849681) (lf 14966989007) (lf 1007733)) (node (node (lf 1302663) (lf 17047249022) (lf 1302663) (lf 1302663)) (lf 106115288719529) (lf 53332555816989) (lf 17114816699)) (node (lf 88253503491431971867082756) (lf 35738356211743) (lf 8634112179769926238370) (lf 3162411)) (node (lf 1433773) (lf 1679557) (lf 68727060930661) (lf 10940022812)))) (node (node (node (node (lf 1597573) (lf 105563719991326) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 15637995657) (lf 9298240007368015970476)) (node (node (lf 113809185431687) (lf 12080472116) (lf 113809185431687) (lf 113809185431687)) (lf 12282405043) (lf 15101206733) (lf 2056419)) (node (node (lf 981886983952629915) (lf 138553766936676) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 53332690034775) (lf 9445872510601273245884)) (node (lf 56628540153895) (lf 106115691307167) (lf 9003074085041038983332) (lf 3162443))) (node (node (node (lf 9463472261) (lf 12214255651) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 1794243) (lf 140203907735759)) (node (node (lf 369322658980069395) (lf 139650191573046) (lf 369322658980069395) (lf 369322658980069395)) (lf 9002857885867424759956) (lf 14832787605) (lf 2007269)) (node (lf 14966579343) (lf 68723570745373) (lf 140202833862875) (lf 141304358904033)) (node (lf 8486285992611741450374) (lf 35738221944865) (lf 57731273498665) (lf 3342701))) (node (node (node (lf 11208302727) (lf 876579) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 13758931085) (lf 141303419363565)) (node (node (lf 10537312389) (lf 15301640259) (lf 10537312389) (lf 10537312389)) (lf 31339772813353) (lf 4501428942933745877018) (lf 974953)) (node (lf 1351843) (lf 139100905971885) (lf 141302345490653) (lf 3350935)) (node (lf 128104984289445) (lf 1153027620096901296) (lf 16175145129) (lf 9664225296))) (node (node (node (lf 9731907717) (lf 123156577386536) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 13893165199) (lf 974899)) (node (node (lf 12282224775) (lf 876630) (lf 12282224775) (lf 12282224775)) (lf 12953526453) (lf 12839366271999406604316) (lf 68727732019261)) (node (lf 95119098552453) (lf 69823350956063) (lf 59930162274341) (lf 3309867)) (node (lf 1433763) (lf 1613957) (lf 68727060930605) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 1044949476048404616) (lf 62129856897103)) (node (node (lf 113811198828687) (lf 139650057355316) (lf 113811198828687) (lf 113811198828687)) (lf 12282388627) (lf 16175079633) (lf 1859763)) (node (node (lf 51129237069845) (lf 138553901154406) (lf 51129237069845) (lf 51129237069845)) (lf 33539064504349) (lf 53332690001951) (lf 572024230804963390)) (node (lf 88858040197222780681601030) (lf 140200551866527) (lf 4353927054535982596134) (lf 3293515))) (node (node (node (lf 10000375941) (lf 548899) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 5436448837) (lf 140203773452463)) (node (node (lf 1466515) (lf 123158187999296) (lf 1466515) (lf 1466515)) (lf 1499191) (lf 120960373522580) (lf 974951)) (node (lf 35736342749201) (lf 106115557187741) (lf 140202833862815) (lf 141304224686273)) (node (lf 26940786663433) (lf 292766964886405152) (lf 7584161893) (lf 3309935))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 62126769446953) (lf 1695823) (lf 141303419314353)) (node (node (lf 1220741) (lf 1925187) (lf 1220741) (lf 1220741)) (lf 3825655849) (lf 14832853147) (lf 8389615707)) (node (lf 1351717) (lf 9298023808194401697964) (lf 123709958095056) (lf 3293455)) (node (lf 6789194545579406164104) (lf 680003) (lf 909419) (lf 125353990062096))) (node (node (node (lf 11342520453) (lf 15771959336) (lf 11342520453) (lf 11342520453)) (lf 132503030800529) (lf 8781650092566125265038) (lf 811059)) (node (node (lf 1515657) (lf 17046683734) (lf 1515657) (lf 1515657)) (lf 1531963) (lf 16980353243) (lf 563017031415988284)) (node (lf 99517413499013) (lf 34638307647519) (lf 4280131069392286416932) (lf 3277117)) (node (lf 1925307) (lf 1630279) (lf 110016824881924623630434348) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 138548935098396) (lf 286725) (lf 286725)) (lf 7315267629) (lf 15503843527) (lf 139104396091597)) (node (node (lf 24740957921293) (lf 105565196386356) (lf 24740957921293) (lf 24740957921293)) (lf 8855301943827497320592) (lf 12396644407632502292496) (lf 2007267)) (node (node (lf 87421711769747) (lf 131956428636256) (lf 87421711769747) (lf 87421711769747)) (lf 12819341499) (lf 139103322218701) (lf 139104664395965)) (node (lf 8412490009117514285188) (lf 96114251527134608856825886) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 2483101701) (lf 131951999451166) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 1695949) (lf 69826438291503)) (node (node (lf 936828446616682632) (lf 123157516910646) (lf 936828446616682632) (lf 936828446616682632)) (lf 4279896855820162596884) (lf 1728595) (lf 958517)) (node (node (lf 121506572181645) (lf 16913358972) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311925) (lf 69825364451359) (lf 9445881521099733975230)) (node (lf 100616656707719) (lf 7084410014100092207262) (lf 8781695141208057757862) (lf 3342673))) (node (node (node (lf 13221798021) (lf 1335382) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 7315497029) (lf 1974385)) (node (node (lf 29139004465157) (lf 131954281152576) (lf 29139004465157) (lf 29139004465157)) (lf 531458844648726566) (lf 5839151175) (lf 8523800631)) (node (lf 53330676293661) (lf 106115557138605) (lf 1144037465621381278) (lf 1157563658807279808)) (node (lf 101716168335525) (lf 141300197728433) (lf 15638257893) (lf 86871082516496))) (node (node (node (lf 22541129293831) (lf 17046986878) (lf 22541129293831) (lf 22541129293831)) (lf 132503030849705) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 12147925125) (lf 16912449603) (lf 12147925125) (lf 12147925125)) (lf 106115288719541) (lf 9224371956933029675162) (lf 16980599003)) (node (lf 55528088969221) (lf 35738356244511) (lf 1859683) (lf 3227941)) (node (lf 8560118009301034107016) (lf 1859779) (lf 1925347) (lf 139647641436176)))) (node (node (node (node (lf 1106053) (lf 92369580261406) (lf 1106053) (lf 1106053)) (lf 3984766962290204639244) (lf 1035941177349128326) (lf 139104127590573)) (node (node (lf 918828892453732493) (lf 123157382692916) (lf 918828892453732493) (lf 918828892453732493)) (lf 3557187603) (lf 132506252353743) (lf 2023651)) (node (node (lf 120409073885339) (lf 15301697636) (lf 120409073885339) (lf 120409073885339)) (lf 12819325083) (lf 16980353181) (lf 9445872513900345000124)) (node (lf 30239724216359) (lf 106115691372719) (lf 8707908163813707907236) (lf 3211591))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 1695939) (lf 140203907735783)) (node (node (lf 936845489248239752) (lf 15772074038) (lf 936845489248239752) (lf 936845489248239752)) (lf 103915996881045) (lf 1794259) (lf 16980549861)) (node (node (lf 990895282651824268) (lf 139654083887216) (lf 990895282651824268) (lf 990895282651824268)) (lf 33538661785629) (lf 69825364353055) (lf 141304359002353)) (node (lf 127005338427527) (lf 35738356260913) (lf 1908841) (lf 3318163))) (node (node (node (lf 4764803079) (lf 15302156388) (lf 4764803079) (lf 4764803079)) (lf 62126769446959) (lf 15906513101) (lf 508967238281003056)) (node (node (lf 99516339626131) (lf 1597526) (lf 99516339626131) (lf 99516339626131)) (lf 9076653869361651925158) (lf 1794139) (lf 17114783975)) (node (lf 319523) (lf 139101174472877) (lf 53332690051105) (lf 3252619)) (node (lf 128104984289447) (lf 1153027620231151800) (lf 15638257833) (lf 98965710602256))) (node (node (node (lf 11342520455) (lf 11274838056) (lf 11342520455) (lf 11342520455)) (lf 106114751766697) (lf 16040730831) (lf 958515)) (node (node (lf 1499295) (lf 15033172054) (lf 1499295) (lf 1499295)) (lf 12953526455) (lf 68725718605853) (lf 16846119099)) (node (lf 88255274378863047984037892) (lf 69823350956087) (lf 1876069) (lf 3195179)) (node (lf 1417379) (lf 15369609413) (lf 62129722662989) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 15638077637) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 15772057652) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 16174948557) (lf 2056403)) (node (node (lf 981886983818403986) (lf 139653278580836) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 69825498701915) (lf 2089087)) (node (lf 56627600613383) (lf 140200686117039) (lf 1892455) (lf 3195211))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (lf 11879702671) (lf 1925339) (lf 140203907735727)) (node (node (lf 1220755) (lf 12885450816) (lf 1220755) (lf 1220755)) (lf 9002839869819446395028) (lf 14832672917) (lf 16443547829)) (node (lf 14966841503) (lf 95507501207548606221221916) (lf 123710025195679) (lf 141304358904001)) (node (lf 8486322021408760414342) (lf 292768064666533936) (lf 7584161895) (lf 3211631))) (node (node (node (lf 13355786375) (lf 1925155) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 15906611405) (lf 132507192107217)) (node (node (lf 12147990677) (lf 15302418532) (lf 12147990677) (lf 12147990677)) (lf 3825655861) (lf 14967087323) (lf 860217)) (node (lf 1368227) (lf 139100905971869) (lf 141302345490641) (lf 3178761)) (node (lf 101716168319113) (lf 1597507) (lf 1080992019110461608) (lf 13087408144))) (node (node (node (lf 9731907717) (lf 125355600674856) (lf 9731907717) (lf 9731907717)) (lf 132503030833297) (lf 16040845519) (lf 1007715)) (node (node (lf 100066162524294) (lf 1925206) (lf 100066162524294) (lf 100066162524294)) (lf 12416622761) (lf 15101305051) (lf 68726792364093)) (node (lf 99517145063557) (lf 34638576148511) (lf 4280131071041755430980) (lf 3326251)) (node (lf 1532079) (lf 15369543813) (lf 68726792429645) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 125354929586206) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 127556637982856) (lf 62129856897071)) (node (node (lf 927837191354310790) (lf 105565330604086) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 15101206673) (lf 1728691)) (node (node (lf 51129505521685) (lf 139653412798566) (lf 51129505521685) (lf 51129505521685)) (lf 68723570860085) (lf 69825498701903) (lf 572024230268092478)) (node (lf 88859811084653856798556166) (lf 105015642808479) (lf 4353900032388126785574) (lf 3342667))) (node (node (node (lf 11074117765) (lf 1597475) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 6241787981) (lf 131407143362735)) (node (node (lf 1728659) (lf 125357211287616) (lf 1728659) (lf 1728659)) (lf 279253966913945638) (lf 134155184259220) (lf 974935)) (node (lf 53328528793617) (lf 139101174472891) (lf 140202699612319) (lf 141304224555201)) (node (lf 3837174995301750325284) (lf 106115691421873) (lf 62129454227497) (lf 3342703))) (node (node (node (lf 1368199) (lf 16107462768) (lf 1368199) (lf 1368199)) (lf 62125695639569) (lf 5436465223) (lf 132506789224625)) (node (node (lf 1482901) (lf 1597547) (lf 1482901) (lf 1482901)) (lf 35737953542185) (lf 14967070931) (lf 8389615675)) (node (lf 29140078370853) (lf 9298023808194401632412) (lf 140752589668572) (lf 3178773)) (node (lf 8560118009301034123428) (lf 811075) (lf 876643) (lf 126453501706256))) (node (node (node (lf 11342585993) (lf 131952670539816) (lf 11342585993) (lf 11342585993)) (lf 132504104607889) (lf 1712209) (lf 679987)) (node (node (lf 12349243528) (lf 125359358771296) (lf 12349243528) (lf 12349243528)) (lf 4228358203) (lf 14832853149) (lf 563017030879117372)) (node (lf 125906229502117) (lf 69823216672815) (lf 4280131071041755185188) (lf 3211583)) (node (lf 1053944579064430754) (lf 56630687948871) (lf 110016824868412175078228012) (lf 125354795368476))))) (node (node (node (node (node (lf 286727) (lf 139648446742556) (lf 286727) (lf 286727)) (lf 4094009381) (lf 13893165191) (lf 139104396091565)) (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 15101206735) (lf 2007251)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 12685107379) (lf 139103322218653) (lf 139104127525053)) (node (lf 8412526037914533249156) (lf 106115691405495) (lf 130307497435301) (lf 3260741))) (node (node (node (lf 4630585349) (lf 138549069316126) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 7674638247921714299016) (lf 125356540198966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4279914870218672078868) (lf 6107619411) (lf 8389566565)) (node (node (lf 846763051944411276) (lf 17046683755) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738221912093) (lf 69825364418639) (lf 9445881521099197104318)) (node (lf 127005875314855) (lf 9371810785588751483038) (lf 9076843046387410583718) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941189333009) (lf 7315628109) (lf 62129856946257)) (node (node (lf 1243008891726479364) (lf 138551351017536) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12819308727) (lf 6376054855) (lf 7986798679)) (node (lf 53330676293649) (lf 106115557138589) (lf 1144036915530023070) (lf 3162371)) (node (lf 128104447402149) (lf 141300197695665) (lf 128108608659625) (lf 9663963152))) (node (node (node (lf 1188959098322862084) (lf 98967321215016) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 106114751783057) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 1302675) (lf 16913031292) (lf 1302675) (lf 1302675)) (lf 101717107974313) (lf 1810525) (lf 16980598971)) (node (lf 55528894341157) (lf 69823350956091) (lf 6913040483) (lf 3211559)) (node (lf 385059) (lf 1613893) (lf 2056427) (lf 86871887822876)))) (node (node (node (node (lf 1204357) (lf 98966650126366) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 14027382981) (lf 130307497500845)) (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959873587) (lf 123709085573265) (lf 2023635)) (node (node (lf 837756402579759250) (lf 15772450916) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845889723) (lf 9298167940976811278492) (lf 9445872513899808129212)) (node (lf 56628003282983) (lf 106115691372703) (lf 9003056068993060733092) (lf 3293511))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 1794255) (lf 132507192058063)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 6936804533563976614036) (lf 1728659) (lf 2072821)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 105784551419033653416149022) (lf 141304359002337)) (node (lf 127005875298439) (lf 35738356260897) (lf 62129454243941) (lf 3178861))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 14832738501) (lf 508967238012370992)) (node (node (lf 10537312403) (lf 15033172035) (lf 10537312403) (lf 10537312403)) (lf 1515577) (lf 6376104027) (lf 17114783927)) (node (lf 417827) (lf 139101174472861) (lf 53332555735073) (lf 3293443)) (node (lf 101716705222821) (lf 1153027620231151792) (lf 16175145189) (lf 100065222246416))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 132503030833321) (lf 14966972615) (lf 1007735)) (node (node (lf 1499271) (lf 15301640278) (lf 1499271) (lf 1499271)) (lf 12416639145) (lf 68725987057693) (lf 9372081034554964132026)) (node (lf 88255274414894044026257412) (lf 35738356146207) (lf 59930162520101) (lf 3244331)) (node (lf 1532077) (lf 13758931077) (lf 62129722662957) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 13087522846) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 127557309087940) (lf 1957999)) (node (node (lf 113810124972175) (lf 131953475846196) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 132506252353741) (lf 2056371)) (node (node (lf 981886983952621714) (lf 15772467302) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026781) (lf 53332690034719) (lf 572024230805094494)) (node (lf 56628540203047) (lf 140200686117023) (lf 61029808365607) (lf 3244363))) (node (node (node (lf 11074084997) (lf 12885426211) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 1053962173398220994) (lf 132507191861423)) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 16443482261) (lf 2007221)) (node (lf 999903581552459918) (lf 95509714816837451367415836) (lf 140202833862863) (lf 141304358772929)) (node (lf 1384489) (lf 292768064666533920) (lf 62129454243881) (lf 3244399))) (node (node (node (lf 1171591) (lf 1335403) (lf 1171591) (lf 1171591)) (lf 62126769446957) (lf 14832738445) (lf 132507192074417)) (node (node (lf 1286293) (lf 15435874371) (lf 1286293) (lf 1286293)) (lf 35737953558569) (lf 14832853203) (lf 2056315)) (node (lf 1466531) (lf 139100905906333) (lf 141302345474257) (lf 3211529)) (node (lf 128105521160357) (lf 565315) (lf 1925227) (lf 9664380944))) (node (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 14966972559) (lf 1007699)) (node (node (lf 1220745) (lf 16107044950) (lf 1220745) (lf 1220745)) (lf 12953526441) (lf 139103322218715) (lf 563017031416119388)) (node (lf 125906229469349) (lf 69823216705591) (lf 4280131071041755430948) (lf 3178801)) (node (lf 1925295) (lf 15369609413) (lf 68726792429613) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 126454441230366) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 127557309087880) (lf 69826572574799)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 2213861519564692815892) (lf 16174948497) (lf 9224480056518695862450)) (node (node (lf 51131384602653) (lf 16107044971) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860061) (lf 69825498701855) (lf 572022031244836926)) (node (lf 88859811120685952352403462) (lf 140200551833775) (lf 4353927054535982366758) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1335363) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 7315529805) (lf 140203773255855)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 4353710855362368127014) (lf 134154513055892) (lf 974903)) (node (lf 53330676293663) (lf 103916399665309) (lf 140202699514015) (lf 141303419248833)) (node (lf 3837174991453258285064) (lf 106115691389105) (lf 7047258153) (lf 3252619))) (node (node (node (lf 1630343) (lf 16912449571) (lf 1630343) (lf 1630343)) (lf 62126769446929) (lf 6376005711) (lf 9445818464107210014928)) (node (node (lf 99516339626117) (lf 1925315) (lf 99516339626117) (lf 99516339626117)) (lf 4362543157) (lf 14967070875) (lf 8523833435)) (node (lf 55528357437477) (lf 9298010295745849426076) (lf 1153045214564942032) (lf 3227925)) (node (lf 8560081976655523119240) (lf 1614019) (lf 1007723) (lf 15771762704))) (node (node (node (lf 1187977) (lf 138549740404776) (lf 1187977) (lf 1187977)) (lf 7084346957107568115856) (lf 62128917192783) (lf 4501537042519412064306)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 4094124083) (lf 15101305037) (lf 563013732344234044)) (node (lf 125905692565637) (lf 69823216672799) (lf 128108474425509) (lf 3277119)) (node (lf 1417261) (lf 56630687883271) (lf 139104396091621) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 10603487262) (lf 286739) (lf 286739)) (lf 7315234853) (lf 15503777927) (lf 132507057627309)) (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 16174948559) (lf 2007219)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 16980353229) (lf 9445872513900345131228)) (node (lf 8412526040113556504708) (lf 106115691405471) (lf 9003074085041039229124) (lf 3293509))) (node (node (node (lf 4630618117) (lf 139648580960286) (lf 4630618117) (lf 4630618117)) (lf 7449485359) (lf 1794253) (lf 110621361578709332567638062)) (node (node (lf 936845489248256140) (lf 126456051843126) (lf 936845489248256140) (lf 936845489248256140)) (lf 4279914871868140847124) (lf 5839151123) (lf 8389566517)) (node (node (lf 990878240020267148) (lf 17047576702) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723839311917) (lf 52232641437727) (lf 9445881518900173848766)) (node (lf 127004935774343) (lf 9371806279240076607646) (lf 9076870068535266164902) (lf 3178845))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 14027432133) (lf 62129856946225)) (node (node (lf 12147925139) (lf 139650862661696) (lf 12147925139) (lf 12147925139)) (lf 12416639143) (lf 531476438915366982) (lf 7986798647)) (node (lf 1335331) (lf 139101174472885) (lf 1843297) (lf 3187075)) (node (lf 101716705222823) (lf 869299194305118384) (lf 16175145191) (lf 10939924496))) (node (node (node (lf 9731907719) (lf 100066832859176) (lf 9731907719) (lf 9731907719)) (lf 132504104607919) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 1499283) (lf 17046683715) (lf 1499283) (lf 1499283)) (lf 12416639157) (lf 68725987057755) (lf 17114816731)) (node (lf 55528894275589) (lf 35738356211759) (lf 15504023779) (lf 3227943)) (node (lf 10994736881380318609442) (lf 1459208065340948484) (lf 1941613) (lf 10469269532)))) (node (node (node (node (lf 1335429) (lf 100066161770526) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 15637995717) (lf 8855504637150434525356)) (node (node (lf 9961593105864873598982) (lf 126455917625396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3691405331) (lf 132505178595473) (lf 2023603)) (node (node (lf 981871590655615122) (lf 131956697071716) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824091) (lf 1826911) (lf 9335178535360133824700)) (node (lf 30239321546759) (lf 140200686117047) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 2508919334607006007301) (lf 12080930868) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879702695) (lf 1925327) (lf 132507192058031)) (node (node (lf 5570207763) (lf 138550679928886) (lf 5570207763) (lf 5570207763)) (lf 9002857885867424759972) (lf 14698569875) (lf 16980549813)) (node (lf 12819095695) (lf 68723570810909) (lf 105785658228184424664121374) (lf 141304359002305)) (node (lf 6715398561535624495238) (lf 35738356162593) (lf 7047274597) (lf 3309933))) (node (node (node (lf 1122439) (lf 15436374118) (lf 1122439) (lf 1122439)) (lf 26941055115281) (lf 15906480325) (lf 508966138500743216)) (node (node (lf 12147925139) (lf 15033983072) (lf 12147925139) (lf 12147925139)) (lf 35737953558581) (lf 6376087635) (lf 16577781943)) (node (lf 811043) (lf 103915996946589) (lf 436900847076114464) (lf 3326211)) (node (lf 97318121808009) (lf 1153027620231119024) (lf 15638241449) (lf 105562780467216))) (node (node (node (lf 11342520455) (lf 11274993704) (lf 11342520455) (lf 11342520455)) (lf 106114751766673) (lf 16040714439) (lf 974931)) (node (node (lf 12282224787) (lf 15435874390) (lf 12282224787) (lf 12282224787)) (lf 106115288703145) (lf 68725718491165) (lf 2072701)) (node (lf 99517413531813) (lf 69823350956079) (lf 59930430971941) (lf 3260715)) (node (lf 1925293) (lf 1876165) (lf 68727060930637) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 10603905054) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 114362498449544) (lf 69826572574823)) (node (node (lf 113811198713999) (lf 138550545711156) (lf 113811198713999) (lf 113811198713999)) (lf 12550856883) (lf 123709085556881) (lf 1859795)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 69825498701911) (lf 572024230805094462)) (node (lf 56628540137479) (lf 140200551866551) (lf 4353927054535982596166) (lf 3260747))) (node (node (node (lf 13221568645) (lf 12886237248) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1679437) (lf 140203773452495)) (node (node (lf 1269907) (lf 12885606464) (lf 1269907) (lf 1269907)) (lf 9002857885867424645268) (lf 134155184259268) (lf 1040503)) (node (lf 35736342749213) (lf 106115557187765) (lf 123710025097375) (lf 141304224686305)) (node (lf 26940786663461) (lf 292768064398032928) (lf 7047274537) (lf 3285391))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 15906480269) (lf 141303419363537)) (node (node (lf 12147925125) (lf 15436636262) (lf 12147925125) (lf 12147925125)) (lf 4362543159) (lf 16846135515) (lf 8523849851)) (node (lf 1859747) (lf 7084401006900703232156) (lf 1153045214564942032) (lf 3326217)) (node (lf 128105521225897) (lf 581699) (lf 893035) (lf 123154966773776))) (node (node (node (lf 1122437) (lf 11275165736) (lf 1122437) (lf 1122437)) (lf 132504104607913) (lf 16040714383) (lf 1007667)) (node (node (lf 1515669) (lf 16912449622) (lf 1515669) (lf 1515669)) (lf 864792845495992488) (lf 123709890977949) (lf 563017031416119356)) (node (lf 125905424130181) (lf 69823216705567) (lf 4280113054993776934948) (lf 3178813)) (node (lf 1532067) (lf 15369543813) (lf 110016382146554406048989228) (lf 10469687324)))) (node (node (node (node (lf 1089541) (lf 10604077086) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 127557309071496) (lf 69826572574767)) (node (node (lf 1771031555610981269512) (lf 13087719478) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 4279914871868140961828) (lf 132506252353681) (lf 1024117)) (node (node (lf 51131384569877) (lf 16108052592) (lf 51131384569877) (lf 51131384569877)) (lf 35738221977645) (lf 69825364451415) (lf 9445881521099734106334)) (node (lf 96218610196615) (lf 140200551833759) (lf 9076870068535266394310) (lf 3211601))) (node (node (node (lf 11074183301) (lf 1597603) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 5436448781) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 12885778496) (lf 1220629) (lf 1220629)) (lf 531458844648726578) (lf 1098999269451923604) (lf 8523800679)) (node (lf 35736342732817) (lf 139100906021045) (lf 1008928926708908190) (lf 1157564759124345024)) (node (lf 3837174995301750325256) (lf 141300197744817) (lf 7584161833) (lf 3187075))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 91882494649641645491191824) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 10537312389) (lf 16107044931) (lf 10537312389) (lf 10537312389)) (lf 3825639465) (lf 14698569883) (lf 8523833403)) (node (lf 29139809902597) (lf 1564735) (lf 140752589668560) (lf 3277077)) (node (lf 8560118005452542083208) (lf 1630403) (lf 1941739) (lf 131951059927056))) (node (node (node (lf 11342585993) (lf 139649252048936) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497320616) (lf 62128917192781) (lf 2023669)) (node (node (lf 17044376608787) (lf 15033262176) (lf 17044376608787) (lf 17044376608787)) (lf 8254906427) (lf 16980386013) (lf 141304224653533)) (node (lf 125906229436549) (lf 69823216607263) (lf 125909316706469) (lf 3350935)) (node (lf 3288703013) (lf 12027664488512300269574) (lf 132507057823949) (lf 15771861020))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4dc497c3690769 0x228426488a29263 0xab434382b69267 0x3740bc834f055b) (w 0x24de36b8718926b 0x7ea49cc6c306fa 0x1c6249dc3890726 0x1582337c66f0cea)) (q (w 0x114404446758e6a 0x1c44340870c927b 0x1c4617882b08e1b 0x19e4160493f868a) (w 0x147449c49418b36 0x162c34185909287 0xdec0c582bc8b17 0x1d843b6816b03ce))) (q (q (w 0x1d143a487470e96 0x16822c8c6c30012 0x1c5a4a2c68f0d32 0x24405249478c2e) (w 0x1c7a052c435011a 0x4324a4c68d0d26 0xc1c08a410d816a 0xafa4a5c1270256)) (q (w 0x14cc21a494d8cee 0x1a1425c494f8a6e 0x1a4c25d44b98982 0x254635687070983) (w 0x1c1a4a9c287057d 0x1be24aac6ad0dc2 0x3a400e49578dae 0xfc425e495981ca)))) (q (q (q (w 0x1a044aec0e312b7 0xbc4434495f8d26 0xe440fd496185e6 0x15942cb4387870e) (w 0x1b84397870a8723 0x259606d84ba92c7 0x155a4b3c7c10f25 0x1b8438549698932)) (q (w 0xd1c357896292d7 0x25be39a855a92db 0x1cb437083510e15 0x25ce2d9864c92e3) (w 0x25d643485cf1175 0x226a4bbc5cf0b0d 0x219a4bcc86905da 0x25e64bc82eb05ea))) (q (q (w 0x1c524bdc2d30545 0xfa425b497d8dae 0x2606370870892ff 0x7ea4c1c6b512c9) (w 0x5440b78175121a 0x261e1b58718930b 0x25aa4c4c2cd076d 0x16bc47d498b8e5a)) (q (w 0x263e35b8716931b 0x7ea4c8c0db0fd9 0xbd4405499384d6 0xa1c4bd49959022) (w 0xfa425c497b8d46 0x266613b83d0932f 0xa724cdc4990ac1 0x219214ec2a70cd6))))) (q (q (q (q (w 0x36c44042a781b6 0x267e2fe870c933b 0x258444182f510c9 0x268e06d88989343) (w 0x22524d2c6b70e31 0x185c4b949a781b6 0x1dc43d587989353 0xac24d5c1e70842)) (q (w 0x26be06789ad852a 0xf3a4d8c16f0559 0x1d443b949b3872a 0x19e42bb477383ce) (w 0xd4c357870a936b 0x26e637281fa936f 0x26ee43782f31111 0x12ea4c8c0d51321))) (q (q (w 0x22024dec50b0d5a 0x219a4dfc86505da 0x26fe4df82f305ce 0x270620d84470839) (w 0xac24e1c20d03f5 0xe5c0fd49c586a6 0x27262b28576938f 0x272e0a8815303bd)) (q (w 0x1c624e6c5e70e19 0x1b8c27149cf8dba 0x1dc63b881e693a3 0x1c724e9c5390abd) (w 0x8dc1d349d58c2e 0x13642ad49d78606 0x172c0d381e093b3 0x1906237864093b7)))) (q (q (q (w 0x11b4269844d0869 0x165a4eec55f0ac2 0x27862b289df8c2e 0x278e135816f03c5) (w 0x724f2c277079d 0x205a40ac809102a 0x256642188cb12b2 0x271614886af1389)) (q (w 0x279e07680e70039 0x27a62e8827703c1 0x27ae47489e71161 0x1be24f6c34d07a1) (w 0x27c627689ef865e 0x265a4f9c4d70d39 0x18407d49f58a12 0x27e60a0854e93ef))) (q (q (w 0xaf24fdc4e50df1 0x3ea4fec6c306d6 0xfbc2c640d181a2 0x10844b387b293ff) (w 0x6ea501c6251403 0xdc41db4a0582b2 0x1c7a504c13d140f 0x1ef43a44a0b8dc2)) (q (w 0x1842506c0090eda 0x283e2c3858d0432 0x1844109821903c5 0xcfc1a881fa9423) (w 0x285619486f89427 0xa7a0bcc1790565 0x19cc2ba4a17850e 0x286e30485869433)))))) (q (q (q (q (q (w 0xb3c50ec2870579 0xd041aa81fa943f 0x1d3e3a8874e8683 0x26b23a8c2970d39) (w 0x5840dd49ad8196 0x1bd2511c5bb1443 0x5641514a258dae 0x22942f488ac944f)) (q (w 0x119c30384349453 0x181e1ef86650cbe 0x28ae33282130cb9 0x184a516c6c912a5) (w 0x7ea515c65d1456 0x17c437b4a2f8dd2 0x1d2c3a480089463 0x8dc11783c88e93))) (q (q (w 0x199422586128e97 0x110c37a4a338cbe 0x28de14882ae946b 0x7ea51cc2950039) (w 0x28340f34a3b8342 0x28f633b82a0941b 0x15ca3b6c76d03cd 0x1e542104a3f8ce6)) (q (w 0x290619b81fa8f2b 0x290e1a7833d03f5 0x1b9c29d810709c5 0x291e12c8a22948b) (w 0x1622524c2150561 0x19dc38c4a4b8c16 0x1d1c3a28008949b 0x1d1e1c787208e8b)))) (q (q (q (w 0x1ca2517c5e5145d 0x29463738a4f8a76 0x294e36483690585 0xaea52ac6e10e41) (w 0xb0215dc2c30ce2 0xdc00e42c3850e 0x29661fb858c94af 0x1bd252dc0430039)) (q (w 0x297e3528a5d8bd2 0x1be2530c1030251 0x29961508a638cee 0x28a533c3f70971) (w 0x1b0c4c34a6980e2 0x29ae28584ba930f 0x287a536c1070251 0xcb437b4a6f86d2))) (q (q (w 0x259c3d44a718be2 0x8e405049678842 0x29a60428a688143 0x3ea539c30706b1) (w 0x95c1dc4a758102 0x29e619787f094ef 0xac453dc3431481 0x8541ad4a7d8352)) (q (w 0x1634227858894ff 0x2a0e1f284b89503 0xdc438c4a858ae6 0x19e42ba4a878a52) (w 0x197a545c2a31513 0x26a546c6650896 0x5e45204a8f8472 0x99453d41798562))))) (q (q (q (q (w 0x24ea520c3cf0796 0x2a461e583d104de 0x1c2434a820d055d 0x26409a4a938426) (w 0x2a5e30b8714952b 0xa0254cc63903f5 0xf3c1e58235041e 0xf4410682ac9537)) (q (w 0xd1c4918a7a953b 0xce41a481fa953f 0x2a862b285988673 0xaba3c1c7c10f05) (w 0x2a8e0f682930306 0x18fa552c1590559 0x85c095463f88de 0x188431189aa954f))) (q (q (w 0x2aae02181829553 0x1662556c5670b41 0xd41594aaf8c2e 0x24e2558c0d701f6) (w 0x99c1e74ab38a52 0x2ade2488560956b 0x253c4064ab98a06 0xe1a4a7c8871126)) (q (w 0x2aee1e583d104e2 0x6c255ec48b0abd 0xb2c0a9822f01da 0x2b0603b80d0957f) (w 0x15ea561c5e90ded 0x139425c4ac58bd2 0xac41818a7e958f 0x34c1564a7f8566)))) (q (q (q (w 0x2b2e11783ce9593 0xe141c5827103f5 0xb2a566c3cb07a2 0x1a7c4ab4acf8352) (w 0x296a569c4e515a3 0x2b4c25d84b90176 0xe140fd4a5b8566 0x2b5e35b893695ab)) (q (w 0xe3c1654ad98a52 0xd41564adb8d9a 0x36c1584add8066 0x2b8655889e695bf) (w 0x1a6c14a8a570979 0x2b8e2fe870894af 0x22aa4eac6b713a9 0x8c44e14ae585b2))) (q (q (w 0xf4410682b69387 0xa4c4e14ae78686 0xade1e882b1056e 0x25f2574c0db0979) (w 0x2b7451c4aeb8c2e 0x267407d4a398562 0x2ac40c14add8536 0x1ad4576ca570566)) (q (w 0x13c07a889f0686 0x227c35a8a3895df 0x296a51cc04f01ea 0xc4457786b314ae) (w 0x227c07a804f1472 0x1a0c34c82b29473 0x2bbe11a83ce94b7 0x2ac2578c44b0ac1))))))) (q (q (q (q (q (q (w 0x2252bc6b314ae 0x1b2c2d0474f8e9e 0x2bb257ac56715e7 0x267435a8ae7009e) (w 0x2b7444f829b036a 0x2ec1f78ae8933b 0x227c0278a57003a 0x26764ce86b315ba)) (q (w 0x267252bc26714f5 0x243a4cecadd01ea 0x2082573c5bf0b7a 0xe34576cad70a52) (w 0xe2c53d4af786be 0x2b8257cc3d1079e 0xf7425e4ae18d6a 0x2ac44f380db07c2))) (q (q (w 0x2bee16682910d6a 0x2b744578a391161 0x6d44ce873b0e6a 0x26761668afb05b2) (w 0x271a51cc6c1150d 0x7cc1ad49c7873a 0x1acc0bf82b295bb 0x2bf611d82ca95f7)) (q (w 0x2ac257fc6cf159d 0xb345704b018d6a 0xb6444d8291116a 0xaca4cec99d05c2) (w 0x2c0794a499492 0x185c3254ae1801a 0x2a961888aa49607 0x2c1612c82570fbd)))) (q (q (q (w 0x2c1e17082d91135 0x4aa584c32912ad 0x15942cd4b0b8076 0x1b0436b8a86961b) (w 0x2c3e04a8478950f 0x60a588ca2f0e41 0x2c4e15984bd07de 0x2c5624c85c70839)) (q (w 0xb2a58bc387079d 0x36c1594b1980b6 0x1ad40a881551637 0x26764ce82cd163b) (w 0x161a58fc4ff0975 0x156a590c5ff07d6 0xcec0fd4b238a1e 0x1dc07d4b258696))) (q (q (w 0x279c594c0d9164f 0x267416f82cd110e 0x2c9411a8a5493cf 0x2cb601b84bc9657) (w 0x2cbe3e7825b1185 0x2cc616f82d91101 0x20ba4f3c99d13ce 0x26764ce89e705be)) (q (w 0x1fba4f3c4071629 0xaca599c8af0652 0x1a6c30285fd1556 0x13fc4b284b912a2) (w 0x16143074aab81b6 0x1a6c22782b31492 0x13fc4b284b912a2 0x177c4a8496581b6))))) (q (q (q (q (w 0x2aac06d84ff12ca 0x2be452b8acc92cb 0xd0c13883d094af 0x1c1c348858e9557) (w 0x1a542ef870895f3 0xd1c1e582b1056e 0x1c943448726856f 0x2a4c4dc870a8e4b)) (q (w 0xa4414a80f28e4f 0xec10b8182966b 0x24f601e893c966f 0x2cda02bc057151d) (w 0x54c0d94a8f82a2 0x1bb62f286ec8367 0x15a2205c3df0815 0x54c0d7456987c6))) (q (q (w 0x6c60a981b0835f 0x1842307c5df0c1d 0x177c30946118bbe 0x60e0a881828c27) (w 0x6120c0c1510301 0x5440c3418582a2 0x19062f08640830f 0x18fa4e1c1511385)) (q (w 0x34c49f463f8bc2 0x17ee2eb85fa927f 0x17da2fcc5d70bf1 0x52c0cc45f78bae) (w 0x6760a5819c8333 0x12a20cdc14b0335 0xf5c1ff44a987b2 0x10061eb840087ff)))) (q (q (q (w 0x189a0b4c14902d1 0xf541f346278bb2 0x18a62ec862887cf 0x5aa312c5d90c49) (w 0x5240b6416b8292 0x25c6357897082db 0x278a4edc06f13b5 0x218c4f549e385de)) (q (w 0x27fe35889fe93d7 0x2962525c6ab1495 0x1ad45744a598d62 0x291e16d8a4695d3) (w 0x2a4a57cc6ab15f1 0xf744ee4a9386a2 0x181e0f7860693bb 0x2a8a508c5df1421))) (q (q (w 0x1b0c38c4aa383ee 0x5e60078178966f 0x2aa2595c3c31655 0x5c0524aa98bb2) (w 0x16460a48590814b 0x79a004c74d0011 0x1dac0f3474d8ed2 0x79e3b781e68ed3)) (q (w 0x10823b5c7910841 0x1e5c210476f8f26 0x1e4e3cc84208f23 0x12a2210c79b0841) (w 0x1efc3a644a98f4a 0x1dae3df876a8e9b 0x1dba3b4c7c10ed1 0x1ef43ae476f8f82)))))) (q (q (q (q (q (w 0x1d8e3de87628ebb 0x1e123b3c7bd0ecd 0x1edc0f347858f6e 0x1e463db879083cf) (w 0x1e1a3acc7ab0eb1 0x1eac3c647878f56 0x1e5e3d587a08f1b 0x1e4a004c7ab0011)) (q (w 0x1dfc3ab47938f56 0x1dfe46e801c8eaf 0x72215c42b0039 0xf7400e43e187c2) (w 0x1e6641d801c87bb 0x723cdc8db0039 0xf7c00e43d387a6 0xf8e1f1801c87bf))) (q (q (w 0x72212c4250039 0x21b400e44318862 0x1e96469801c8f43 0x723d5c8b50039) (w 0x23a400e47b791ca 0x1efe470801c8f7b 0x723e0c8cb0039 0x235c00e483b913e)) (q (w 0x227e467801c90db 0x72443c8870039 0x1fd400e47d38fa6 0x6e00d8434803b) (w 0x10d23fac83f0869 0x5c21a40118022 0x10d642b87f4802f 0x15a23bfc8570efd)))) (q (q (q (w 0x51c3cc456982ae 0x1e6e42a879a8f33 0xf8a1e9c83d07a5 0x20ac3d043e382ae) (w 0x1e9642587a48f43 0x1eda3d5c8370f55 0x218c3de47b790be 0x1efe42d87be8f7b)) (q (w 0x20ea3e0c8430f81 0x213c43647f59066 0x20fe423889e9077 0x1f4a436c82f110d) (w 0x1fa400e47c78f8e 0x1f4e3578a92803b 0x292443c3bb1655 0x58454540a58016))) (q (q (w 0x3b407387aa913f 0x1bf42f3858e916b 0x12e425e84e50d2e 0xda451648cb8d62) (w 0x234e0b0857a919f 0x235e0b089b5053d 0xf8246dc06d13cd 0x12ec25c84ad07e2)) (q (w 0x200a46ec6ad09fe 0x2832470c3210646 0x57c472c28b0512 0x107a474c29d0542) (w 0x26d624c85cd07de 0x107a46bc6a911ad 0x2a2e2e6849907e6 0x2a4e07680e707b9))))) (q (q (q (q (w 0x2b0a595c3210771 0xda415f4b398d4e 0x2b0e3528ac29677 0x69459ec6cf0b49) (w 0x17fc24a865c967f 0x14c429a80169683 0x2d1610e870a9687 0x113c3498b478c1e)) (q (w 0x1ab425d84b91693 0x61a5a5c4ff12a2 0x172c4ed81df041a 0xb4c5164b4d834e) (w 0xa1c1504b4f86fa 0xf9425e4b5185a6 0x2d561b883b496a7 0xb745954b5785ba))) (q (q (w 0x32406c87a09657 0x12642e8841c96b3 0x2d5e1908b5696b7 0x2d7616b82dd1101) (w 0x2d7e2e4862b0cbd 0x2d8629385210f25 0x2d8e44a8617111d 0x2d961b883691161)) (q (w 0x22b45b3c2871675 0x2dae12e83b696d3 0x106a5b6c2d71261 0x39c0768a9307be) (w 0x2dc60b982b296df 0x22325b9c6af0522 0x24aa5bac8950b72 0x22b25bbc9130b72)))) (q (q (q (w 0x24a25bcc8a50b72 0x245a5bdc9110b72 0x1fb25bec5af0b72 0x1c1a5bfc3230652) (w 0x1a844884b47968e 0x122c2ab4b818d3e 0x12b41ee4b838a6a 0x2e1e25c8983170b)) (q (w 0x2e2635086a31119 0x233a5c5c3e50ae5 0x39c3d04b8d859e 0x39c4364b8f81da) (w 0xc844984b9181da 0x2e560d285a09727 0x1aa414f4b978c56 0xe4c1e74b9982c2))) (q (q (w 0x2b52443cb25110e 0xf441e5826504de 0x2e6e1c583ce84df 0x9be1378b2504ca) (w 0xf2a5cec3e5097d 0x19dc5cc4887910e 0x185438b4b399672 0x2e7e34886d50b52)) (q (w 0xaba5d0c3110771 0x2a8c1498ba3807e 0x2e963c083e69547 0x2e9e1568a8f0255) (w 0x1a942ba86730de9 0x2eae0ac85769753 0x114c5d6c2190c1d 0x1a3c384870b055e)))))))) (q (q (q (q (q (q (q (w 0x84c4dc4baf8d12 0x28324dcc70d0e16 0x1c8a506c18d0326 0x8640c14bb18dc2) (w 0x1a5415782b1007e 0xac25d9c70d0e16 0x1662551c2931546 0x2ed62b286170322)) (q (w 0xee25dbc1911541 0x17643254bb984b2 0x5240dd4bbb8bae 0x1ebc2fd4bbd8296) (w 0x1b943854bbf8f26 0x2f0e04a80a69783 0xcd619a81e70ef1 0xee23bcc4510119))) (q (q (w 0x6442cd4bc5864a 0x105a5e4c565178f 0x1b0c5da4bcb880a 0x2f3607084ba976b) (w 0x1eaa4bfc50712fd 0x2f3e00880170036 0x1ef25e8c18f0581 0x2f4e4938011002e)) (q (w 0x2f5604280730155 0x19221bbc3770e31 0x21225ebc5d70bb2 0x2f660a4814f0aea) (w 0x238c5edc5e90ae5 0x2f761ea83db11a2 0x175c2ee86f71241 0x2f8636b8ac297bf)))) (q (q (q (w 0x1df2199c7770665 0x1dde17d838303ce 0x1be25f1c5dd0de9 0x1ad44ae4be58db6) (w 0x186c0c6859892bb 0x894113871697cf 0x2fae397898097d3 0x97e12f874d0ee9)) (q (w 0xaf23bac02b0af5 0x1e225f6c28d06ea 0xf5401583e70e9e 0xa4417182b08057) (w 0x2fc61cf8bb097df 0xaf25f9c5db0ae9 0x175c5f14225844a 0x52c0a481bc97c7))) (q (q (w 0x2fde18b8be497eb 0x17cc21c8a3f0de9 0x2fee2b2857497f3 0x2fbe357834717dd) (w 0x19925fec43907cd 0x15942b94bff8c56 0x1dd60b187749803 0xb8c3578347146d)) (q (w 0x1104222857a9807 0xad434a870a980b 0x17742ec8714980f 0x302e33987149813) (w 0x30361b286df1349 0x2c32603c6af180d 0x179c3834b0d8d72 0x2fce2eb8bf2981f))))) (q (q (q (q (w 0x8062fa82010ded 0x19f2608c3650769 0x28fc37b456d8ada 0x305602183dc9827) (w 0x6f260bc6050305 0x5c3d24c198052 0x1d0a60dc0110036 0x307639187290c56)) (q (w 0x2a7a60fc6b91541 0x305254fc34710be 0x23045e74c1582a2 0x30860ac857a979f) (w 0x1ca2047c08f013d 0x1b7c38b409f8daa 0x12f4226850c9847 0x309e3028980984b))) (q (q (w 0x25aa614c6af06a2 0x30ae357896b8e56 0x1ebe3c987af0bed 0x1c82616c7bb0c49) (w 0x2e2c25f4c2f9276 0x171c31585a09717 0x304618b8c109863 0x30ce121824d0ee1)) (q (w 0x168261ac36f076d 0x2eda61bc62f0352 0x1cac6144c398d7a 0x4400b87c09877) (w 0xf2261ec8f30036 0x1ca261fc2e30716 0x29245894c418d22 0x1ad414a80cf1627)))) (q (q (q (w 0x19b438d4c4392ba 0x19dc4c3466d8e3a 0x24ec588471b857e 0x1c76399827104ce) (w 0x166a588c48708f1 0x15942d88bb708c6 0x1c225dbc1910d8e 0x18143844c458dca)) (q (w 0x3052623c1fb1426 0x13b450a4c49802e 0x146c2898792942b 0x146c28987949897) (w 0x249c00d8bd28a37 0x3136361871697a7 0x193a5e3c6c7178d 0x99c0fd4c4f8bd2))) (q (q (w 0x5441574c5184e2 0x30a449d4c5382aa 0x315634a82b29853 0x1efa28dc51b0e29) (w 0x315e48f801b002e 0xf7a38dc6c30e35 0x1b6437a4c59819e 0x3176034841c98b7)) (q (w 0x6ba38dc36b0e35 0x8ee2d2859f0476 0x317e034849d0839 0x10522b4c5e30ad1) (w 0xeda630c41d006e 0x33c25e4c6386d2 0x2e8e5d182b098cb 0x2a82633c1910375)))))) (q (q (q (q (q (w 0x135c3764c698c2a 0x1bb63188a2a89af 0x31ae301850712a9 0x29a636c6d50df1) (w 0x2b3a637c2690126 0x290c158439b8736 0x1a6c15a4acf81c2 0x31ce25982b498e3)) (q (w 0x1c245d18c17055d 0xb0260bc6890d1e 0xffa63ac14b029a 0x65c160404d809a) (w 0x117c22d859698ef 0x2a401880a698f3 0x18ac2e3859e98f7 0x2e5e2e48b9698fb))) (q (q (w 0x45263fc3230ded 0x25745894c81816e 0x320e1f781829627 0x29c05480310119) (w 0x3216242855e8063 0x1afc5754c878a6e 0x11d402a809a95d7 0x1154091808c9913)) (q (w 0x28c05482110072 0x48e236840a8073 0x322e03b80d701f5 0x1cd449d83431539) (w 0xade35782b6953b 0x2ec1698c4310c9 0x1b45c787a110ce 0xb3441580fb00ee)))) (q (q (q (w 0x2e3a647c2a7191b 0x323c169886701b2 0x1b3452a4c8d991a 0x39407487a0991f) (w 0x324e27f84b89923 0x221a64ac5fd0e0d 0x2e6a443c38f0d9a 0x2b3419d8b2518a2)) (q (w 0x32662f48c12992f 0x17a4609c6a51825 0x1b2c315871c9937 0x327e01a8a58993b) (w 0x21c4650c4c910dd 0x1aa41918c989947 0x32962f385729933 0x329e43985b910f5))) (q (q (w 0x325a654c72f14a9 0x1c407d4cab8e72 0x32be240864e995b 0xf2a658c06d07c1) (w 0x2a82659caab1276 0x305c5d74cb5832a 0x10c2c18182975f 0x305e02780fa8b07)) (q (w 0x1842641c3f11905 0x29240c14cb788ae 0x32ee2d98b029973 0x162265ec6b50561) (w 0x1b0449b4cbf8ace 0x8f611e8afc9983 0x6c257ecc830971 0x142c4b14cc380b6))))) (q (q (q (q (w 0x187438a4cc5869a 0x2a5e35f8a96998f 0x2ea25edc6a517b5 0xfbc25b4cc982b2) (w 0x333657e82b29997 0x199a667c4ff0e19 0x16b42ba4cd18932 0x1b5c4c74cd38aca)) (q (w 0x335624c855e931f 0x335e46885b917b9 0x2b561e48c3f15a9 0xafa4ccc2ef1331) (w 0x2ce261fc2870d7a 0x1b5c33e4cd98646 0x12dc02084ba99b7 0x337e03a80d099bb))) (q (q (w 0xab415882951829 0x1fcc0838812982b 0x338e29484c699c3 0x1c9205ac0b507a5) (w 0x36405a4ce58c66 0x136426f84bb016b 0x33a647186ad19cf 0x165a675c6b51109)) (q (w 0x185431588d50b5e 0x19f436b88e70e3e 0xf641eb8cd711be 0x234434f86ef07b6) (w 0x2dc1e94ced8d62 0x33c61978b5099df 0x33ce06f83f10971 0xf5435085b90ae5)))) (q (q (q (w 0x126c2ac4cf587b6 0x4e409f8ce099ef 0x33ee2f48cf499f3 0x155c3988cdb11cd) (w 0x33f614383db07b2 0x19fc26e84e119d9 0x33b644e86bd050e 0x1cc446f86b119ad)) (q (w 0x19f436b88e719da 0x1af41ed83d9050e 0x33a434f86ef113a 0x232266bcce719d6) (w 0x33a64668ce78992 0x100c2cf4cd799ae 0x33b6365863719d7 0x1c7a67fc5bd0aed))) (q (q (w 0x33ba680c6cb0c56 0x11ec2ac4cef87e2 0x341609c8a069a07 0x338e1ec83d719c5) (w 0x12141f8801b07a5 0x156405a84b90922 0x23641eb84c70a1e 0x33a446486bd07b2)) (q (w 0x1c92683c89d19ae 0x342e3188d098a6a 0x43c088801b0616 0x6c00883d28223) (w 0x1124686c48b0617 0x14040884d0f91b2 0x236439889d309fa 0x1fcc34f8b088223))))))) (q (q (q (q (q (q (w 0x139427f850111c6 0x341c687811111ce 0x4464598cd719d2 0x3ea687c3210541) (w 0x5dc0bf8d1185ee 0x184434b858f006a 0x44c1fb81ed097a 0x2dc3588cd707a6)) (q (w 0x14044718cfb11a2 0x33a468384ff09fa 0x238a088c11111be 0x442683c69f09fe) (w 0xd140894111816a 0x1a8467f4d13860e 0x5fc0b988d110d6 0xf4c68982ad02b2))) (q (q (w 0xbc405a83db07aa 0x2c9c1e94d13816e 0x33fa68ac0b5016e 0x1a8c1ed83d502c2) (w 0x345e10c818099ff 0x26d44ff858700ee 0x23442b386b107de 0x16dc2de88df11aa)) (q (w 0x235643585ab0b7e 0x56468cc3ef1195 0x235c14f88d11a37 0x238c3f9832f11aa) (w 0x132446684ff0a02 0xb4c14380b507aa 0x232443588850d46 0xbd444e8cd71a26)))) (q (q (q (w 0x1c32088c1111a2a 0x33bc25c48d5869a 0xbd453a40b5816a 0x33be31b85a899af) (w 0x2d2689c34d0e15 0x125468640b58222 0x34362c284be8223 0x1c9268ac3ef0979)) (q (w 0x347e3188d1d8a7a 0x3486356850b0e1d 0x1aac370834b0e11 0x1b5433e4d238c16) (w 0x349e3568b1e9a4b 0x113625d844d0979 0xeda612cc250975 0x23640884d2984ae))) (q (q (w 0x34ae36b89868223 0x14e440988cf1191 0x34b669588e6919f 0x2f7646886a517b9) (w 0x34be23d84e50ab1 0x183a698c4fd0971 0x4f41db4d33889e 0x1bc42b94d3586d2)) (q (w 0x34e623480169a6f 0x34ee23d850f0aad 0xa8269ec3ef0b0d 0x34fe14386a7059e) (w 0xa840ac80bf1195 0x1c041584d41853e 0x36c57484b90d36 0x34563588d149a87))))) (q (q (q (q (w 0x25324bfc6ad12fd 0x1384089494d8d7a 0x35453544e18dca 0xe1c1e34a6b8d5a) (w 0x351e243841e9a8b 0x352626f84d90975 0x44c1ab84df1305 0x1c2c3838307043a)) (q (w 0xea435684ff09c2 0x353609f83b69a97 0x2d426a7c4070835 0x3a44094d518642) (w 0x354e39688e719c6 0x1af405a80131a96 0x352e67388cd113a 0xc1c08984dd0ab5))) (q (q (w 0x352c459873b0e16 0x339c46684ff0d5a 0x138605a801309c2 0x34e264ac6ab1929) (w 0x1c1c2b0855b089e 0x12ec64986931aa6 0x236435680d51a92 0x141444e86bd016a)) (q (w 0x138667388cd09c2 0x156a69cc6930e15 0x1a8c6a84d498e76 0x138627088c89a97) (w 0x127c3e88cf90769 0x156c2ac83290e7e 0xdac40981070fe6 0xb5c1d48713150e)))) (q (q (q (w 0x354626c84dd11c6 0xee41b4832919c1 0x1f4467c825d076e 0x1564398849b11be) (w 0xb5c26c84dd0ab6 0x23244718d5111ce 0x22145bf8b508fa3 0x1a7c05f80db01aa)) (q (w 0x1ad457e82b499c3 0x2e3444282f30a02 0x4540f6830f060e 0x3ec0748813021e) (w 0x238c03688c919c2 0x233427087d10026 0xc3e44e80b519ce 0x1fca3e8c5010975))) (q (q (w 0x13744ec4ce199e2 0x156c2488b4289bb 0x137408785010cea 0x204c55988e70e6a) (w 0x4c46c80e91192 0x13762488558821f 0x22ca4ecc617131d 0x1384471830f021e)) (q (w 0x227405a8ce7119a 0x43e1f784b8816b 0x34b4471430f81b6 0x1cf439b87311166) (w 0x13862ac85610a1e 0x2272088c0170221 0x12ea270c49909c2 0x5c1854cf1895a)))))) (q (q (q (q (q (w 0x76c11b83ce8617 0x34b609f83b899f3 0x442622c5fd1889 0x446224848b11b2) (w 0xf641eb84c71191 0x23641854d518a1e 0x4446a8855e8617 0x354e2698cd49aa3)) (q (w 0x35466a986bd1aa1 0x354e39e889d09c2 0x1be419485010fe5 0x1cc447188e70dae) (w 0x341c2728d510e6e 0x138444e8d531166 0x36c17980fa89c3 0x1dc5454d078102))) (q (q (w 0xc2c2428bca9517 0xc3c27984fd07de 0x87c3084d5180da 0x5fc022858f1aa7) (w 0x2ba434b84ad07c2 0x13f41f780db09fe 0x13846a886b3061e 0x12b468a4d55907a)) (q (w 0x1dc1e980c71aaf 0x15626a8cd511aaa 0x338c4098d558a6e 0x5c396848511ce) (w 0x324c46e8b4b07d2 0x232467d88e309fe 0x1af446c883d0956 0x238a671c8d111be)))) (q (q (q (w 0x237c6718b1f19f6 0x227406d86b511a2 0x2b8a270c4e11aa2 0xdac1d94ae38d56) (w 0x33163568cc499c7 0x354629886e709c5 0x3566234846b0e49 0x2d4405f8d1b053d)) (q (w 0x1fcc19786a3050e 0xb4c67d88d10a02 0x105268dc4ff11c6 0xf6466d4d5b8806) (w 0x14d42af4cdb87b6 0x336c47387311abb 0x238c1858d1b11be 0x1af427f84f309fa))) (q (q (w 0x237a66dc6a3050e 0x336c27981111a36 0x336e1908b6c8223 0x221408884850ab1) (w 0x239c5a788c89a37 0x346c29b85351026 0x3a41e94d1b910a 0xc2c4cb80d90192)) (q (w 0x346c44281110a66 0x2ada6afc89d09c2 0x14c4459830b0e6a 0x204c5a788e7119e) (w 0x221408882d31abe 0x232444e84e11a36 0x12dc3498706919f 0x239e35684470896))))) (q (q (q (q (w 0x274618584ab13a1 0xf642558d2509c5 0x33f2692c6a307b6 0x1af467d88df092a) (w 0x3546704cfb8d46 0x23441fa84b9017e 0x233c692830b19f6 0xa1c35181111a36)) (q (w 0x227435e84e1110a 0x44426e4ce1816a 0x233c67088e313a2 0x221408880b51a36) (w 0x105a05ac89d09c2 0xc9c518411180ee 0x22761b582be89c3 0x12ec467c0c907a5))) (q (q (w 0x274627984ab19ba 0x292a518cbdd11c5 0x9643264a4b841a 0x3376191829e97bb) (w 0x1992467c0d9119d 0x11ac32f4ce1890e 0x100c20e4cfb8cce 0x346e0a183b499fb)) (q (w 0x33a2692c37d12b1 0x69c0ef40b5816a 0x358609e83b49abf 0x161a6b1c6970b0d) (w 0x1a1434b858d1a2e 0x359624c841e9a2f 0x107a6b3c1431655 0x13244668d69890a)))) (q (q (q (w 0x289e05f8a269ad7 0x12f41e98697193d 0x2d407a804f01ce 0x327e4648d6b0d62) (w 0x265a6abc0c91aad 0x35b606c8d6b89fa 0x3b44e883d30616 0x33a43588c9f1aae)) (q (w 0x2ca41e9430b816a 0x274605a8d5701da 0xee264fc35f0765 0xc8c3f98259026e) (w 0x1734471850111be 0x13244668c930972 0x3dc07588c91026 0xbb4459888510d6))) (q (q (w 0x274416682eb05ce 0x1c1a07bc0b50616 0x1aac37085fd0e56 0x1fce67f886a8617) (w 0x20420f48138102 0x237c43584991167 0x3dc46885b90b7a 0x234246fcce7119a)) (q (w 0x233a409c0f71026 0x204c05a80fb01da 0x204c17687f29027 0x1fce07b88d1016a) (w 0x12da409c5ab11bd 0x2552467c4ff0d5a 0xaca46fc4ff0e5a 0x2eac471c0db0d6a))))))))) (q (q (q (q (q (q (q (q (w 0xa44173881313a3 0x234435087f3110a 0x2d41ed83d501ee 0xf560218a9281ef) (w 0x2a4a1edc2571655 0x2d441e87f387e2 0x4dc5ab40f781ee 0x234606d8bee9027)) (q (w 0x6025abc7670339 0x1e40ef4ce7842e 0xc8c1da40798b96 0x33fe039841699d3) (w 0x1cc4211848b0dd9 0x27de4fb81be8ddb 0xabe0ba8293055d 0x7824c9c2611325))) (q (q (w 0xb2a6b7c1a104c6 0x14c2054d718d9e 0x35ce20a841f08de 0x169a3a8c6cf0ea1) (w 0x26aa6bac62b0d96 0x6026bbc37506f6 0xd4c3f84d798086 0x2c3e2448b0e9af7)) (q (w 0x35f62428491002d 0x7ea647c9c7191d 0x1c2c383821d0606 0x247c0088c569aff) (w 0x239647282a098af 0x1be24f8c6d713e1 0x2f440b54d81865a 0x1dc43b680090ec6)))) (q (q (q (w 0xa7c10386fc82d7 0x116c2004d83865a 0x5240a68cdc88b7 0x29f41654d858d4e) (w 0x51c17182910d6a 0x2bea53ec6cf10a6 0x39c3cc8d8781ae 0x2f626c4c29101da)) (q (w 0x36364248d8b8bd2 0x3626173869f1b12 0x2c4a6c7c3d50971 0x51c2e886b501b6) (w 0x362442c82e70522 0x1b5c2d5867d0946 0x53434f86b7029e 0x362603687989627))) (q (q (w 0x2dc2557caaf1099 0xb2a6c8c6b501c6 0xacc52481c5138e 0x1b341488853028e) (w 0x364e06d81c585ca 0x365635a8b1310c2 0xca46cbc1370769 0x29244e38b189b33)) (q (w 0xa44429814701b6 0x1a7258cc6b50d9a 0x12fc2be84e518da 0x292418885830306) (w 0x33c25682b10566 0x1a7c1488b190f32 0x1ad458988610d9a 0x1c822bec2e71b2a))))) (q (q (q (q (w 0x29f411e85d30e66 0x2bec0e286cd02f2 0x1ad40718a49138e 0x5e642981470522) (w 0x1941f387830ea9 0x95c0de85770be6 0x20d417089f71752 0x12e44af84e502f2)) (q (w 0x52400280030296 0x20a434f85ab029e 0xfc45898861038a 0xb9c57d88490d6a) (w 0x162be80e30522 0x21640bcc2591779 0x8f62648840838b 0x364a2bec0ed0f31))) (q (q (w 0x160e002885d0d5e 0x2b523aac25b1779 0x214c0a3816f03a2 0x211439d834705c6) (w 0x1442e8c03047a 0x1d54655885892bf 0x51c39d826f0f8a 0x257c414899d10a6)) (q (w 0x1442e85ab05c6 0x25923aac23d108a 0x217435781470e6e 0x6d411e8845000a) (w 0x1d5441a85ab038a 0x52c55741c585ce 0x216435b85ab029e 0x714414858310c2)))) (q (q (q (w 0xb9406b8b7292bf 0x2594063857c92cb 0x1442e81c51052 0x201c09b8b548afb) (w 0x17444af86cf0736 0xac43f383111426 0x160c430857d138a 0x51c0e2882905ca)) (q (w 0x2174357829110a6 0x7163aa8835000a 0xe6e07680e70f31 0x7144ce882912ca) (w 0x1442e823d108a 0xa446c8839a800b 0xcc0ef41c585ca 0x1264330457d82e6))) (q (q (w 0x1d560d48aac8b07 0x424afc49f0151 0x3b43cc80771ad2 0x13cc27e8ae9095a) (w 0x238c5248ccd1906 0x211417386b501b6 0xa4442988410992 0x1e62002c1c5000a)) (q (w 0xb5c4fe41c58022 0x5e62df817893ef 0xb0253ec69b0565 0x5340a5882905b2) (w 0x1441888410d92 0x20c43648c74955b 0x1c22557c841000a 0xc3415785030c1e)))))) (q (q (q (q (q (w 0x1f4c13089930e4e 0xd1c1e883cb1332 0x2ab455782d7106a 0x144188853028e) (w 0x27dc430430d8d5e 0xc3439d872d106a 0x14418814d0296 0x1cdc0bc8858861b)) (q (w 0x5c00d87988e4f 0x115426987d38022 0x2ac2af856108ea 0x95c3e2849f12be) (w 0x2ef442c80610482 0x1c9c429817917ea 0x18bc62281fa88ab 0x162432e82a902f6))) (q (q (w 0x212424c85670bfa 0x16dc2de8859109a 0x1c9c22a85ab0b7e 0xbcc1788829106a) (w 0x214c0a3830d059a 0x1af463a42a98d5e 0xdf44a68b36861b 0x18ac3658a5488ab)) (q (w 0x179c188870e8e4f 0x12a63c884a88f8b 0x8f6154823d1089 0xc320e2c0170389) (w 0xaa6002883105ae 0x7ea186c5b70b31 0x76c0d08a7b055e 0x214c0a382770c02)))) (q (q (q (w 0x1624154883505de 0x17142b386b302ea 0x21242dc8d8a8f23 0x36c53a49998d3e) (w 0x2ab62568c4293ef 0x16242c6844f1421 0x1ccc3158a329423 0x2acc6a2880695ab)) (q (w 0x35bc53d8ad510c2 0x214c0a382770f22 0xb34420823d10ba 0x20d42e5808113c6) (w 0x2abc16c88290552 0x21623c8c0051062 0x8f442e87911332 0x159c0ba8a10900f))) (q (q (w 0x2043c888070d66 0xb3416c88290b96 0x8f40028831155e 0x1acc19b82ae8f23) (w 0x2040f1480785de 0x264c0ba82ef0b9e 0x51c1548835100e 0x322c6c442ef90a6)) (q (w 0x51c55680db01f6 0xaa441a82f105de 0x29ec49d8ab48553 0x189a177ccb31556) (w 0x79436b86d91402 0x17a42f988511072 0x8f442e869f17b2 0x53c2cd859908c6))))) (q (q (q (q (w 0x16bc00288310d7a 0x1e4442682a91092 0x128c57441e58296 0x15dc1f281e50cfa) (w 0x213415488490b5e 0x217435e869f0f22 0x5340028831047a 0x1f9a002c14f0292)) (q (w 0x2fc06a82a5065e 0x20b43538149029a 0xb4441841e5800a 0x2b0453a839b1052) (w 0x8f6002882d059a 0x15dc2ba85f307cd 0x1a9c0a781490006 0x20a2152c005105a))) (q (q (w 0x1e1415285bd19ae 0x8f415180c50ebe 0xc8c19788350fce 0x5240038003029a) (w 0x794002882d0d4e 0xe6c16988308007 0x1441684b907e2 0x1a9c14f81e513f6)) (q (w 0x5340a48005105a 0x79468a88490006 0x1e1c789e48007 0x1a9c33e84a30005) (w 0x5340a78005105a 0x20b43538d8c8007 0x5c3cc423d800a 0x142427d87d2854b)))) (q (q (q (w 0xfbc25f42a990a6 0x8f442c475f8d62 0x15e41548a828f0b 0x2d7c33285e7090e) (w 0x21242d7884d0c56 0x16ac0a781491a2a 0x20b435382770e66 0x53e36b8861000a)) (q (w 0x1d7c2b38509141d 0x213442486b107de 0x214c42c85b30b72 0xb746c242a98b56) (w 0xaa22bcc005105a 0xa7c19787e7029e 0x1bbc0a4814d0da6 0x20d4002882d0d4e))) (q (q (w 0x18c4670414f8af2 0x17fc0bb82a48553 0x21342d7884913fe 0x214c33286670c56) (w 0xaa425684ab0d2e 0x124c0e242a58b56 0x9dc39982a9054a 0x12b425585ab10a6)) (q (w 0x69c20385a4838b 0x27fc0bb8799054b 0x16cc2dc884d1092 0x1a5c25681c510b2) (w 0x53a0e2c5ab0d1a 0x15e441a81c503ca 0x36120a7c6d710c2 0x716002882d05b6))))))) (q (q (q (q (q (q (w 0x161c3008733185d 0x18ac35883ef0ace 0x213442488590d96 0x20d42db85bd0b7e) (w 0x51c0a78829038a 0x1b5c43086d510a6 0xb04418414f8b56 0x5340a582cd05d6)) (q (w 0x18062bc81c5906a 0x90453a8bbd1051 0xb04418838f078e 0x20d436b88610296) (w 0xc4415180bf0af2 0x1a9c0a68149053e 0xc0a78005105a 0xaa4205841a8297))) (q (q (w 0x5dc11e88590e66 0x7840f181a50086 0x1b4e1cd807501da 0x5dc2c58cb70089) (w 0x9ac42c823d07ee 0xe6c03a86d304ee 0xb4c414883103ca 0x20b4300814b05be)) (q (w 0x1b5c43086ef000a 0xc2bc8835029e 0x17442e7878483cb 0x20b40a582df1052) (w 0x794001814f000a 0x2732001c579038a 0xb74151414b8622 0x115c10f860e829f)))) (q (q (q (w 0x5240a6814e838b 0x2a0a0a7c005105a 0xbd41e541e5817e 0x15e62648844847b) (w 0x1ab427f8d39163d 0x1b4e23485608c03 0x113c41a80171a92 0x1e643f388cf0642)) (q (w 0x35406486930dc6 0x1804667870b01b2 0x1441688530622 0x2d1a300c4ff0d5a) (w 0x151425586e31996 0x221c64b88e708d2 0xbac6a480eb0ac2 0x13fc3568853028e))) (q (q (w 0x2114300829e828f 0x21740a4814d0992 0x1441686a30006 0x3ec03a839a8293) (w 0x20b4351814f017e 0x5e441482ed000a 0x1cec39b883510b2 0x31d4418800310ba)) (q (w 0x1d520a4c5790292 0x1cec0a3414d8d9e 0x1b341c78ca8828f 0x20d40a38578829f) (w 0x52416982dd1062 0x14416800310ba 0x1d407d40038d76 0x2c320a3c2f5000b))))) (q (q (q (q (w 0xc42041498b5e 0x5e603b841a8007 0x18421cdc49f0abd 0x4c4644457988a6) (w 0x180622b8d528263 0x1c9a3aac72f1a45 0x1cc45c147278e56 0x1e462d78c1e8f0b)) (q (w 0x332a3ccc6cb172d 0x112447347d38d62 0x201e3558c448fcf 0xaba414c5c91add) (w 0x16d45da42af8d66 0x16b62d689e0905b 0x234a418c6c91675 0x6455648358d52))) (q (q (w 0x80635282009073 0x27c2376c42f0dd9 0xb8c52b48418d4e 0x21160058b4c85c7) (w 0x2efa424c0db170d 0x1ad4567484d8bae 0x214e33f8bae90a3 0xbba42cc6af1765)) (q (w 0x1ccc61442ef8e66 0x21861308cf890bb 0x9ba443c6b51a85 0xb5c61f426f8e76) (w 0x239e2dc8bda91a7 0x2e7a44fc6a9113d 0x1abc62349998d12 0x27863528bf8939b)))) (q (q (q (w 0x150a4f1c6cb1839 0x169a2a0c541085a 0x32322a1c5a30d16 0x16c461c45a385c2) (w 0x16b635f85ac8b4f 0x2d42422c06f1089 0x10ec4f049e58d46 0x16dc2de890893c3)) (q (w 0x584354857693e3 0x1a4c6864a118aca 0x295e385870d180e 0x26da541c01b1891) (w 0x1ab428580e10982 0x2ab62d78a10936f 0xb0a0e2c1c50255 0x189a557c1910d8e))) (q (q (w 0x1ed42ec876d0bda 0x59c1514ab58006 0x18141398666959f 0x2c360c882c095ab) (w 0x21c2589c6cd17e1 0x2c6645188fd0b4e 0x1a7258fc90d1835 0x1c3259bc6e10d9a)) (q (w 0x15821a8c60506a2 0x2d3639e84990a02 0x2d4603581a303bd 0x14ba5afc5bd10fd) (w 0x3162297c76f0f52 0xb023b7c4bb01c6 0x8ac31447a9851e 0x2e0e3b0816c96e7)))))) (q (q (q (q (q (w 0x238a5c3c0d71959 0x2e5e06d86b51972 0x23e2002c0db0009 0x209a28cc51d0a32) (w 0x145e28c88170a2e 0x146635b86bd1161 0x2e7e35d86bd1141 0x2b0a5d7c5e919a5)) (q (w 0x39441f4a199432 0xbc44fb4bb381d2 0x73e0e780fa976b 0x23b25dec4c911ed) (w 0x305c1ee4bbf8992 0x16a42f08a9897b3 0x6c3e34a998d96 0x2f6e3ee80170022))) (q (q (w 0x1c3a369c6d30ab5 0x8ac3264bf18a0a 0xe8454a4bf58446 0x110c2f689aa952b) (w 0x2fe600185770aea 0x33fa601c37d0575 0x147c38a4c1b87e2 0x253438b4c1d8dba)) (q (w 0x147c29289aa983f 0x1cb45894c298006 0x1a0c34b84be985f 0x2aa60018aa89873) (w 0x2832474c00311d1 0xc3a24a0d8006 0x1d3e001874e8e8b 0x223a4c0030e91)))) (q (q (q (w 0xc3b840098006 0x1dce00187728ee3 0x1d323b6c0030ed9 0xc3b4474d8006) (w 0x79e00181e68ed3 0x30ca4d5c0031355 0xc12f4c338006 0xcd6001833484bf)) (q (w 0x1dda015c0030055 0xc6bb47778006 0x239600188e49887 0x14fa001c00302d5) (w 0x19c4526416b89a6 0x1ac0d181e08ce3 0x31161f8841a949b 0x1ed2623c0090ee1))) (q (q (w 0xf7a3dac6250e92 0x5844374c4981b2 0x110c2fc4c5991da 0x1aa42b28a110aea) (w 0x1d143a945f982c2 0x1db43b381988ea7 0x4400b883e98db 0x108263ac9010036)) (q (w 0xd846194c898e9e 0x287264bc3b50772 0xa8a656c19506f6 0xd40ed4cb382c2) (w 0x8740954cb783c2 0x54c51d4cb9843e 0x2f426f81129477 0x1dac3d384f0817b))))) (q (q (q (q (w 0x137e1788c8a8227 0x187438a845d0c91 0x7a40f9835689e3 0x1a8c0b2829e8f4f) (w 0x33861138624999b 0x33e606b82e715f5 0x12e267fc9c70e51 0x105a686c3f101b2)) (q (w 0x348e1f884b90066 0x12fa69cc2e51b21 0x21e26a1c6b501c6 0x16f46a2c91f04ee) (w 0x126432e4d538b72 0x1c226b4c5df0bc2 0x35be2ef85e50d56 0x1ac469ec5c31a79))) (q (q (w 0x30fa6bbc5e30bbe 0x1ab43844c3f85a6 0x249a6c2c5df0bca 0xd7c1c7838d15da) (w 0xb4c4a9438d91e6 0x1aec1c688ab15db 0x3614491835f11e6 0x24321c6c3bf0776)) (q (w 0x2e521dfcd531aee 0x17042d04b958d9e 0x362634d8ae89aa7 0x36c60b82b1182a) (w 0x17c2cf4c158d6a 0x362e2f185e10b42 0x224c1de83bb1829 0xb640dd438d871a)))) (q (q (q (w 0x179435787088777 0x64415e43bd8bbe 0x36460c881be9b1b 0xb7c35c82871b19) (w 0x364e05980fa9b1b 0x365607380ed0efd 0x35162d985b71a89 0x161a4a3c6d7128d)) (q (w 0x178c2ef83ef0d62 0x224c1a387089b37 0x179434f86a31246 0x17346cd4d9d8bbe) (w 0x22ac5728c669b3f 0x368e358890c9b43 0x5646d2c3ef0b1d 0x16d42f185df0376))) (q (q (w 0x22aa6d3c879123e 0x36a643c81911b2a 0x36a46d5c03f01f5 0x177c03083ef0b1e) (w 0xfcc6ca4da98bc6 0x36a40e081590b1e 0x368c6d381911156 0x16d42f185df0482)) (q (w 0x21e44868d9f123e 0x5fc6ca4da3878a 0xb7c44986b3146e 0xf0c1e28da315ca) (w 0xf2a6d1c90d10f2 0x157a6d3cad10622 0x193438a847b0a1e 0x36b617588aa9b53)))))))) (q (q (q (q (q (q (q (w 0x17c423e85131886 0x2c0c32687150bde 0x175430b86d7128e 0x11f635c85b511b2) (w 0x1ac42f185df1b49 0x36c627f89549b5f 0x179439086cd1b41 0x146a6d0c5b50bc2)) (q (w 0x30433b847f0e92 0xa7414f864d0326 0xb7c00f8c750376 0x1ffc449818109fe) (w 0xd341a387070622 0x10a42f281ef1ade 0x177c2ea8433085e 0x1ae443c85b511b2))) (q (q (w 0x185c0ac86b11b3a 0x152423e8da688ff 0x1ae42da87150c9a 0x247a23ec6d70c2e) (w 0x146e49186d71b52 0x248c28d847d18e9 0x3684493861708fe 0x90435c8daf02b2)) (q (w 0xe34219842f0852 0x24346cf891f0b6a 0x26aa23ecda310f2 0xbc458d447f8be2) (w 0xeec0ac81611126 0xfe40a443bb8482 0x22ac0c883ba8a37 0x1c8433f868f0d9a)))) (q (q (q (w 0x17841c688790b62 0xab21ddc47d0bca 0xf0c0b0889301b6 0x17a443c8cd302b2) (w 0x11f4350872f1246 0xeec1e28733123e 0xf0e16c8d908777 0xa4458dccc30595)) (q (w 0x35be074877e9987 0x20840308d9309be 0x6442d88c030786 0xeec493847d0482) (w 0xeee43c88ab15ca 0x330c346895d172d 0xe340fa83bb0522 0xeee23e856b0b26))) (q (q (w 0x3652572c0d901f5 0xb440dd4c039652 0x58460188ab0322 0x16c412083bb1126) (w 0x36b21ddc87908fa 0x9040b081bb0322 0xeec16688790b62 0xbc4449447d88fa)) (q (w 0xbd41ddc3bb08fa 0x279405f8a7488fb 0x1c2445583111807 0x1cbc654867f0d9a) (w 0xe3423e83bb0bbe 0xd72661c5e50bc2 0x1cd453a83cb01aa 0x17a432784811202))))) (q (q (q (q (w 0x7bc1208cc31246 0x10bc13a8bdb03f2 0x9dc48f84290866 0xe346a2847d0776) (w 0x32bc63a4cc38536 0x9d45ed82410e6a 0x35142148433085e 0xeec13b891f0bd2)) (q (w 0x36c0e788e29a8b 0xeec6a287210d1e 0x17942f0838d08fa 0xef20e7ccc31126) (w 0x7d44918a9f0e5e 0x330c44981cf1a8b 0x24342e78d9a839f 0x364626488f29987))) (q (q (w 0x73e0e78cc30775 0x1cec63a848112e5 0xf2c38185609b3b 0x25cc23d84811202) (w 0x365403a8ae48e07 0x120427f89009b3f 0x904381870712e6 0x2f6c1c685df0bca)) (q (w 0x10a4219842f04ea 0x247c491861708fa 0x73c49383bb04ee 0x9d45ed82411b3a) (w 0x185c2148433085e 0x9dc48f81cf124e 0x1dfa381c9230776 0x364c20f805d0082)))) (q (q (q (w 0x173c0408a75083a 0x25cc2f4847b121a 0x249c48f86171606 0x9dc48f82410b66) (w 0x1c0c0e7847d0776 0xeee3658720839f 0x11f62e585c70501 0x1c0e4918d210ffd)) (q (w 0x248c0fa8a9f0779 0x16246bc85869607 0x35e605f89e497b7 0x1dfa654c6cb1951) (w 0x323206bc0c701ae 0x3941ef4d9d933a 0x215c1788c8b1b43 0x31266c98c489b47))) (q (q (w 0x104642b841101f6 0x368642b8b291b41 0x3942808d0d07bd 0x58414f832f0ffe) (w 0x35dc667890d1246 0xa1c47984c91202 0xbac43c88ab0d46 0xb341e283c105ea)) (q (w 0x215c6d188931b42 0x36860e789150bbe 0x22ac4938ab31245 0xf0417583bb199e) (w 0x177c2f085e5078a 0xe360e78915071a 0x1f4140873d1ad1 0x2ca41ef8d930102)))))) (q (q (q (q (q (w 0x7d442b81ef0822 0x23cc6d08821071a 0xe342648900871b 0x73c48a840711e6) (w 0xa0424d80a2871b 0x35402a8845011a 0x240407d89e701b6 0x7bc005806d0992)) (q (w 0x24546bb842903ea 0x11f42a14281839e 0x364c040807d035e 0x7bc3678b290efe) (w 0x24541c681f50bc2 0x3652208c281039e 0x11f40d7807d15ca 0x10442d4859f0396))) (q (q (w 0x7d42f081ef0502 0xe340e789150bc6 0x19fc34687d08503 0x2fc19785a90ffe) (w 0x6ec4bd829f0312 0x24046bb890d02c2 0xa1c49184c9077e 0x361443c88ab0d46)) (q (w 0xf0417a82eb1126 0xa0416682f1078a 0x245412085e30bc2 0x6ba0e7c38d039e) (w 0x73c479428180b6 0x171c2e5827e839f 0xe360e781f503de 0x29d21dfc137140d)))) (q (q (q (w 0xf7a1e0c8571892 0x24046b283f11b26 0xf02208c8570992 0x362c2d081c9038e) (w 0x178c2f0838d0b3e 0x1f41638410838f 0x9f413f81af11e6 0x16846c5859f038e)) (q (w 0x7d42f081ef071a 0xad20e3c1cf0bc6 0xbdc06d83b30622 0x107c20e84111906) (w 0x9fc24d807d11b6 0x9040fa81ef04fa 0x249c1b5868f0cfe 0x1b3c45582d70d96))) (q (q (w 0x132448081cf1182 0x10a60e388f3071a 0x248c449832319c5 0x35a4208873705e6) (w 0x73c46082d70482 0x104604084c91202 0x32640648d271245 0xf941f8889307be)) (q (w 0x126c1e0841f05e6 0x104448f82830b72 0x1a3442b81ef080e 0x22ac365892703ea) (w 0x24040e788c10d9e 0x35dc486838d0992 0x71c47984290102 0x107424d8282838f))))) (q (q (q (q (w 0x10a404081c7162a 0x23cc2648901071a 0x71e0e781f503de 0xe3614882e7172d) (w 0x1c1a1e0c5010ab9 0x10462ef85e50d5a 0x7d448689850b11 0x10a62f185df03f2)) (q (w 0x11f62f185e11729 0x1c0a3e8c31f1999 0x179418883210646 0x17420547038bbe) (w 0x281e16b8ce2930b 0x10a25cac2910595 0x15d2214c90d0d66 0x61a102c2050412))) (q (q (w 0x1dfa104c1cd1b56 0x3a4072840b188a 0xbb445583691042 0x366c1d9820903be) (w 0x10bc0f780810e06 0x224c16e81c70482 0x8260e788c11a0e 0x1072622c03f0efd)) (q (w 0xa2c5064c4980fa 0xdc44104ccd8512 0x6441b582ba99c7 0x1cc205841c9b0b) (w 0x1ce0e3842f0016 0x71c217840b1891 0x28441c688929893 0x35941f28d9b121a)))) (q (q (q (w 0x22ac0398c4900d2 0x9f4480849f1b0a 0x168c0fa81ef04fe 0x245410488790b6e) (w 0x13240e788c1038e 0x1cc432e406991e6 0x1ce2ef85e1093e 0x24023a9c75300c9)) (q (w 0x1a449380731b22 0x7bc104827d04fe 0x1ffa034c1cf03ea 0x1e0c5fe40738652) (w 0x10e463c84830f3e 0x15d42b9864f005a 0x71c48a85650482 0x16ac2e7890d0bd2))) (q (q (w 0x2740e389150d72 0x1ca2016c9230d3e 0xd7c41082098a72 0xa0c016827e8f07) (w 0x7bc32c872d123e 0x240403481cf03ea 0xda4410479f9b22 0x1c9436685391156)) (q (w 0x17842f2835f0e42 0x1ffc19483b29423 0x36c4491899b0a02 0x177c0fa81ef04fe) (w 0x73c4608a110482 0x247c016828297fb 0x7d40f785d11b62 0x2ff448081cf0bbe))))))) (q (q (q (q (q (q (w 0x3644480879f00d2 0x224c14888e28f3f 0xb5c16e81d11156 0x1e7c1668d9d1893) (w 0x240403481cf1182 0x31242d1479f9b22 0x73c4608069059a 0xecc1888ade9893)) (q (w 0x31240e788c10482 0x2b7c0758ce295bf 0x249c0e788c10cfe 0x3ac1d24adf8f3e) (w 0x7e40fa8adf0596 0xe96173879f039e 0x208438183710765 0x230412080eb0e07))) (q (q (w 0x31243cf8927039e 0x1c3a1d2c3a51126 0x1ab406a8adf86ae 0xb453a88e309fe) (w 0x7440eb84c91202 0x7bc48f828304fe 0x177c0fc81f50bca 0x7460e788f300d2)) (q (w 0x7460e885d100d1 0x22ac0e88d8510f1 0x23040e38915074a 0x31243cf8927039e) (w 0x248c5c08b0883a3 0x139428084ff0ffe 0x132448085610b9a 0x9fc32c865b074b)))) (q (q (q (w 0x230403481f503de 0x23cc3cf8927039e 0x29ac4fb8ade8cb7 0x247c141802d09fe) (w 0x75c26489010ba2 0x744343869b0cb6 0x17940f7806911e6 0x73c2ef81f903ea)) (q (w 0x16e02d840a805b 0x1324480849b083a 0x72c14181c7085e 0x73c0f7827f0392) (w 0x23cc034c02d03ea 0x19641d288f283a3 0x9f40e8849d18be 0x17c0e788c103de))) (q (q (w 0xb40e381f50362 0x240402d8b5a80bf 0x71c21788f30992 0xb402f81c903a2) (w 0x72c2d18bfc80b7 0x1a448087311ad2 0x73c46088f30992 0xb602d8927005a)) (q (w 0x189c02dc7730f75 0x1a63988d6880bf 0x26aa0e3c159053d 0x1b5c37b41c98c36) (w 0x73e1b589468397 0x16620e8c1590539 0xb41e741d7836e 0x1a6c38089828507))))) (q (q (q (q (w 0x17ac4d543a5855a 0xf94563442f8bda 0x73e35f81ce8cb7 0x17842f286cd0e8d) (w 0x1e7e0ac858e8e8f 0x21e23ddc03f0301 0xa2414f44298852 0x27de14682bc928f)) (q (w 0x52256fc74d0f59 0x308a584c19307fa 0xd4c5f84bfd86ca 0x2fc62ef85e50d5e) (w 0x1d22322c645131d 0xeca624c76d031e 0xe7c1044c5f84b2 0x1b6c18d86f68413))) (q (q (w 0x104627f8410873f 0x1b342f085e50411 0x1d1e39a87468413 0x338e19382550765) (w 0x193a3b2c7690ec9 0x10ec3244d698876 0x76221dc5ef0dea 0x13942ad41c7838e)) (q (w 0x66e3b2819a9b17 0x1d961b783650ee1 0x364627f8d0d1b29 0x366e3ee813f0769) (w 0x198c1de849f0622 0x2c0a1dec91f0e6e 0x1c3a581c9230e76 0x17941d9831109fe)))) (q (q (q (w 0xa145b84da18bbe 0x3a415f80d70efe 0x96443c82f301ca 0x230449186af1b42) (w 0x14a438d40d79606 0x1adc06b88211b43 0x248c6c888ab06d6 0x17841de8b031182)) (q (w 0x2fc43ff802d0bbe 0x248c6c888ab06d6 0x35e4798b031182 0xef654380eb1041) (w 0x2fc647988c101ae 0x30a42f78d690de9 0x23642ea83b3062e 0x1b5c38b861f09c2))) (q (q (w 0x1bd26b4c6b70d3e 0x1cfc6b486471b16 0x230437787130c86 0x1adc34f86d70e2e) (w 0x7c3da4d698a1e 0x1dfc147818b031e 0x39407482bf0576 0x1c5c23288d91b0a)) (q (w 0x2acc4108d690dae 0x22ac1b586b71a56 0x1ed606b88c117e2 0x62403a817303b1) (w 0x39407482bb0efe 0x20843da887905e6 0x22ac1b5802d1566 0x23cc06b88c117e2)))))) (q (q (q (q (q (w 0x2b0c67c890c8f6b 0x1cf41888d95123e 0xb457b83cf078e 0x23cc14882f10dae) (w 0x310c6148cc697e3 0x1ffc27585ef0be2 0xd1448f86f90dee 0xf3c1e3873d0622)) (q (w 0x17541af837506f6 0x1a7c35b802d11b2 0x2b0a663c2f10dae 0x23642ea8bf9154a) (w 0x12643314aa58d3e 0x2a9448f873d1ad3 0xa341158afb121a 0xaec3bf82850cf2))) (q (q (w 0x36c07280e9057e 0x2b5c38b84650a3e 0x17845598821198e 0xbc436b802d0bbe) (w 0x1adc3da8bf11156 0x35a206bc8f301ae 0xb42ef85e10e6e 0x96438147b59246)) (q (w 0x224c176887901d6 0x23043da891f01ae 0xdc07d47039202 0x365427f80d90972) (w 0x1c0e48089230e06 0x1ed645582871139 0x35c44988c10e06 0x12e2381c6b71202)))) (q (q (q (w 0xef44604aa5806e 0x23043da88f30e06 0x240406b88930d6e 0x1c0e39d8410877b) (w 0x24346ca80df14cd 0x247c37c8ac309ca 0xf1c39e831106ba 0x7e40f78af70506)) (q (w 0x1c0c49186d7005a 0xbac06b88930d46 0x43c486428391e6 0xd7605f84e502c2) (w 0x3ec07280750efd 0x21e417a877f982e 0x279414f80bf06ba 0xa1c35186d70df2))) (q (q (w 0x1c0c4918ab31042 0xa0c45580d71126 0x40c01e8d6e86bb 0x35425c81290256) (w 0xcbc3ff81038a02 0x2acc410835d0622 0x35c44987031246 0xef447982831156)) (q (w 0x34e46ca40d79202 0x230416b88ab0522 0x1dfc41042839b3a 0x36c5f888ab1566) (w 0xb3414188f31606 0xb346cf42839b3a 0x224c16988ab1b3a 0x35e48080d70506))))) (q (q (q (q (w 0x3652141c72d0821 0xd7614882e71602 0x139428080730df9 0x243448f84b90bd2) (w 0x16846bb85c7081e 0x1a7c2f185e10b52 0x294c3c182ba80e7 0x179403989150322)) (q (w 0xca453140738bc2 0x14040c887ff0582 0x1b2c25d891509ca 0x1ad414080730d1a) (w 0x1a7c06d81f510f2 0x1aec46082831246 0x35c493835d1156 0xbcc53a40739202))) (q (q (w 0x3652039c0db00e6 0x367416b88ab000a 0x24044608073059a 0x1a7c4a686f880e7) (w 0xd7c42b884909ca 0xbc41e88311079e 0x2046ce4281805a 0x305c07d8ae10502)) (q (w 0x1cd445589b301b6 0x1cc6a282f10e8e 0x35c4938901005a 0xa0601e812a80e7) (w 0x198a1aec35f1459 0x247c3ee8731093e 0x177c2f0825904ae 0x355c48643bd805a)))) (q (q (q (w 0x3540948cd9022a 0x1cc43ff8551123e 0xd7c50881370e52 0x17941de83b30772) (w 0x208421981f90bc2 0x36521dec2dd0646 0x1f72208c2ed19be 0x9746ca813118f6)) (q (w 0x1ca43988553123e 0xed41dc835f1422 0x21e420887ff026e 0x248c1ac8323077a) (w 0x1b3410488210506 0x7d42f085e503de 0x230416e802d03f2 0x34bc32741319126))) (q (q (w 0x7d61038d8303fe 0x3262104c2dd12a5 0xc33f868d16a6 0xd7c1b083670e52) (w 0x17842f281f50412 0xa405f88d90baa 0x14e419189e5053e 0xa0c49188311042)) (q (w 0xa1c16e86bb0d46 0x127c5088d9a83eb 0x7d448f87310cc6 0x208408187ff0182) (w 0xd6419189e51062 0x22ac14382831246 0x7bc46082dd0262 0xb42ef81f90bc2)))))))))) (q (w 0x224c06b89271202 0xb4c1ae410380e6 0xeec58689148263 0x1aec2f085e50262) (w 0x22ac14382d30e6a 0x1ef8e8e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10779756650934845220637710896424085492102898794500),(2,101167217844357),(3,77380661380287484470419625),(4,1823994134176776196),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,342311506240749574),(22,1925297),(24,62871669684270893469147278),(28,8154397711225463095432),(38,1468220762757849127),(43,113260906135695),(45,1652879341253935148),(47,311994743918519647700338982956),(52,1148550411903107297),(57,1058445425214488663),(60,8523224517305122979973),(71,44863027004546143139845368848773611526),(79,9408947493956987895931),(80,6494042135699504857224),(82,38884340957047103400135936313234882695),(90,1491011),(94,116010960257179),(104,101165606961285),(107,129201139941472),(123,67),(129,1058451472528441431),(134,837756402579759253),(135,15369732244),(136,114362498449541),(137,262472305979671133941301526556),(145,126458804101254),(152,105009199374389),(163,106114214690949),(164,56631627399206),(165,1153060607592603709),(166,8781695141208258961583),(167,1148557009173881015),(180,10773132750418941878276),(181,1008928926910234782),(182,10773348927599370608644),(188,127556637982853),(192,810742502202318980),(193,1026915284316102788),(194,1026919682362613892),(195,1026919682631049348),(204,10846928735012546469894),(205,262474118076930293647676858374),(206,10847144912193109417990),(215,819750800968704134),(216,1035923583082487942),(217,1035927981128999046),(226,72544293960510362747117716),(227,30575814025617216488791555724208939058),(228,18777597050402363529304283675741339692),(229,572025879938302012),(231,4686036006804967137335),(232,743126927623495700),(235,292187098568775839151062065189),(242,14764515349),(243,1806001728584532012),(247,77077691983563278246125609),(256,563017030409003053),(258,4280113054993776877613),(260,531460494318821429),(274,35665377961693286708404262),(285,609136625549358428175966994566),(286,1153027620231151785),(303,277330607695589446404865884176),(311,626468390340754003970409906321),(320,8117454704923425013893),(334,270246767524872212),(338,9076843046387410346119),(339,92368976379944),(340,9445881516150992003248),(342,846777897163456660),(343,8449455565305607004329),(347,77380587377133459514605716),(349,34088619008038),(353,531455546046717990),(369,77380144839928223144255650),(375,77077913385024565917687970),(389,1148557009375502556),(390,4353927053985890770982),(391,15369732277),(409,117268165960611931365933084),(410,307041168527758110209454997532),(412,8633945525139679756445),(416,9335106447525364908189),(424,9445872508950931742893),(430,860235361342119989),(443,4686022498754260066335),(451,8633945526239057166495),(454,1026921332502495364),(456,4353927054535982620742),(461,1153054010859307153),(463,563013732343963701),(466,77682818791503070760304788),(477,9445881521099197178046),(479,4685765759487552249885),(480,1153045214564843677),(481,3837386668332997222408),(489,80273342496835),(490,108314177609890),(493,2398315442904628437009),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(511,1468220762757849094),(512,1468229558850871302),(517,126457663250566),(528,15053020595190753755202),(530,923326993851793540),(532,1058473467928412200),(533,932334193106534532),(535,2292182188181463838263381710028846),(536,986377388634980484),(538,119860593524899),(541,37783433390990833404936269),(550,134154513129620),(554,572008833481105439),(557,1468229559052197894),(574,1058473471284535465),(575,20771479616327491572077834781940203566),(596,262470492332655769768214151186),(604,14765555860),(608,138005085651092),(619,1144052860663341242),(622,123709958095053),(623,12953493637),(624,4612235521361185349677),(632,38387896309805347112812623),(651,139648580722783),(652,17047142519),(653,109408320004134),(663,2555846082366163931527589801771038),(672,139653010940062),(673,1071984270166769830),(692,15436906723),(694,302093037177446991626880040997),(700,1135039063399309484),(702,70124486754712069675851909),(705,8892402629997261234352),(709,1062977070777794724),(712,11601851321933478112127283614826985679610540244996),(721,11274821689),(723,495452590638030889),(726,572019281996062790),(763,13429734148748914294828),(764,7383104138712711144528213442920489),(765,13429788191944442740780),(768,138554573168781),(771,633898146676441616215547707565),(775,1080994217999302828),(776,1135039063399170220),(777,1135037413527748780),(786,13503521126143398363182),(787,13503584177088541343790),(788,13503584176538181550126),(799,1144046262788087982),(800,1144045712428294318),(802,4686036006805369921598),(813,9932873797),(822,69826371108926),(823,69825297276990),(824,69825297104947),(826,1148541614803255489),(873,140752589652175),(886,77078319244940828349309135),(902,1153060608667254972),(904,9002880406064584867988),(909,572008834085093431),(910,631423777865852868787929751714),(914,1153061708313116862),(915,1148557009375518910),(930,1751936540138848260),(931,1148547112696815799),(932,1787965337157812228),(933,9445602263833815408807),(934,1751958533056086060),(935,1842008532686258180),(936,75566866777478066511241399),(937,2435051291319650533380),(938,1148557008569901229),(939,3350793),(940,3318031),(942,3252501),(943,125908847050900),(945,3252517),(946,14905541226988472623148),(947,3252519),(948,1769972931565568044),(949,14352044320389790793794),(950,1783483730447679532),(951,73752592509750147162587270),(952,1819512527466643500),(953,1842030525603495980),(954,35062833733974056664997893),(955,311992928795602618697247981598),(956,887303695062114436),(962,1148550411231920335),(963,3318085),(966,3318087),(968,60480052568102),(969,14942340130748496445506),(970,14610298737421724516418),(971,3318097),(972,9408924972110828724393),(973,80273342496875),(975,9003074083391570214949),(976,756685010740740136),(978,1026900988382969956),(979,864795044384989340),(980,531455546046595091),(981,864771401797632064),(983,2271899778577775274351287710793772),(986,71031107089224322515402805),(987,1134987379439861884),(989,810742502202318997),(990,1143994578694602878),(991,1080944183911415920),(992,80273342496854),(994,9335178535359059173437),(995,657604719426961424),(1000,3726535067654991265837),(1001,15369732306),(1011,140754468610253),(1017,13221945506),(1018,819735405523927094),(1027,9445872508951535780027),(1033,571992890360979485),(1034,711649014467035166),(1044,8892371076208741654664),(1046,4685981958111746252841),(1048,3210026233591258038303),(1050,3984965149812410720297),(1052,101167217836179),(1053,1035908187637710950),(1055,1008886589873487968),(1056,572025878662783005),(1058,8523422683936004055175),(1060,990891434696556676),(1062,307042076661112988414421516332),(1064,70728949664524332602507421),(1065,633901773785923822537653264552),(1068,633901773084911518939671339176),(1070,631425893486019157450353451170),(1072,77379812613882363310842020),(1078,810728206269186100),(1091,1157564205609975989),(1102,4686004455216142278706),(1103,32644834507256671550906388),(1113,127557309071529),(1114,105565398270016),(1125,69218235035286125534937148),(1127,139103322128580),(1128,139101174423733),(1129,35738289102901),(1130,9445872506202152771741),(1131,31435797858561011640344617),(1133,132506655137927),(1134,1139534411655708806),(1135,140204713017569),(1136,1134992872366907445),(1137,101167217918116),(1138,157908631861047200754963323571790759903236),(1139,563012082607079492),(1140,157908631861047200754963323571792169304070),(1175,2398346976349900767263),(1176,2398346976349900759069),(1177,15033876534),(1178,828761848849604741),(1179,572025880072405054),(1180,572025878461472799),(1181,9408893426020367302818),(1182,108313439240333),(1183,1098984424098644125),(1184,35667149065308140525248550),(1185,572025878662799391),(1186,1071984270166614182),(1187,4279914873517609754660),(1188,1153061708313116883),(1189,66498963570875804693971084),(1191,8302039248048467902494),(1192,1153060608667254932),(1194,1153061709319864540),(1195,572025879938170940),(1196,8859074590),(1197,134154512662661),(1198,14094344325),(1199,8892344050210917433480),(1200,101716972797992),(1201,9408979022452780179644),(1202,1139511323186765957),(1203,12950091770787864870978),(1204,1153054010859307228),(1205,9408979022454189686972),(1206,1148557007965921461),(1207,1148541614937571521),(1208,9408979012007419617453),(1209,508967237945262128),(1210,1049444273005002792),(1211,9003074083391570215081),(1212,101709120978984),(1213,30240126828564),(1214,572025880072536158),(1215,16980263117),(1216,9445881522748867313852),(1217,14765670581),(1218,15436726471),(1219,572024229194113079),(1220,833201669352587296),(1221,9408979022453115945148),(1222,1026943867390058592),(1223,69827377872958),(1224,9999646748),(1225,8633945523490613698722),(1226,833252796777431070),(1227,14765629588),(1228,75868618468384028733915198),(1229,140753663434972),(1230,15099961385),(1231,9445872508951536042172),(1232,101709120962600),(1233,139647976980532),(1234,69827176415294),(1235,131951395471412),(1236,572019281995890736),(1237,262470492037476332793191841836),(1238,9002857885867424587923),(1239,1098981675520925843),(1240,6936804533563641110676),(1241,9445881489759491457183),(1242,132506520920200),(1243,140754468380829),(1244,5192923329947815094563755007525026),(1245,101710597357608),(1246,139102315061396),(1247,101708449873960),(1248,127557107761288),(1249,1053947328648847525),(1250,9334881264245931221140),(1251,9408893424920318804130),(1252,4280113056093489889316),(1253,1044936279962443912),(1254,5192923331761462141452026243301538),(1255,572022030171070526),(1256,455616644917920868111791964228),(1257,1153061707440586911),(1258,572019281996005438),(1259,9371806280889343991966),(1260,572025879736934462),(1261,1040432680804884615),(1262,9445786931761113522373),(1263,38387748713329811161628742),(1264,563007134804615245),(1265,631425591586592153365460287678),(1266,32989040254996),(1267,1085494518889906311),(1268,8892199939422498898056),(1269,139646836129846),(1270,9445872482560236716189),(1271,4612235521359775965213),(1272,126459138875433),(1273,74357940935342691024781490),(1274,13758603412),(1275,4353710857011702718502),(1276,3579091739247529664529),(1277,995364245313847356),(1278,4685765759488022167590),(1279,127558718603428),(1280,13540387581146570522690),(1281,2271904730338006202848682145497134),(1282,6087893949474945703974),(1283,571992890830938160),(1284,4685909879623967440927),(1285,9445881522749001547998),(1286,2150190453584585897409895756611588),(1287,5111771407403575510474127448834244),(1289,9335106447525834768546),(1290,4612235521360111607837),(1291,4279914871868275204132),(1292,309520072839564499570345345060),(1293,76473561146694288360972484),(1294,4353710855362368151590),(1295,4353724369459785146406),(1296,31435797804513967284232230),(1297,34155880898646882927321126),(1298,572025879938302044),(1299,6088096644444063178802),(1300,8855464076159572877366),(1301,5192920853161189796119410466488524),(1302,391847256200241205),(1303,1148555905367113890),(1304,1135032458007085123),(1305,5192920853161189796119410466226348),(1306,4612235521359776161861),(1307,9002857885867559002276),(1308,572024228724351007),(1309,8634116660276118233255),(1310,4538421492678432038932),(1311,4538421519069932724292),(1312,633896029395861154103377019025),(1313,8633927506343123763357),(1314,9408830389920510238877),(1315,4169419059958408093734),(1316,9002839869819446468756),(1317,9335097462319832506541),(1318,8560118013149794607239),(1319,77078245480485829578571935),(1320,9408947493956786569375),(1321,3210026233591257939999),(1322,9445881522749001547966),(1323,633901773675247879287477805204),(1324,1044961022799282309),(1325,1022418282630906004),(1326,4612235521361185644636),(1327,563017031214735452),(1328,8117414156583860076691),(1329,563013731270230067),(1330,37783211921946417150992404),(1332,936835043887792261),(1333,16980263069),(1334,8117553784115361456276),(1335,4353724365611360108575),(1336,4612235521361185251373),(1337,9298023808193998979227),(1338,12349415572),(1339,2398346976348961243153),(1340,7084252354570109820981),(1341,8633945525140149616802),(1342,9002961468658854166676),(1343,5111771392894879038909064716451988),(1344,9003056068993060806820),(1345,8634058124478226407589),(1346,66496380837527360019144802),(1347,572025877991792671),(1348,4280131071041755045924),(1349,132506520920197),(1350,9445818464106941358256),(1351,125355601207437),(1352,633902377769060657948834152593),(1353,108314177585284),(1354,9408839390520346402970),(1355,572024230469492830),(1356,631419243840446821342454792354),(1357,633897844481704544926036197520),(1358,5172593872878760172899240877768852),(1359,869298644079460476),(1360,4353927054535982620710),(1361,73752887558569537844977832),(1362,120956212289669),(1363,8117414164280978415764),(1364,314470321470415540720478142508),(1365,9445818439364708311213),(1366,463926291520200745),(1367,463901551636160553),(1368,1098979476296319109),(1369,572025877991710751),(1370,980486596373007170792585642030),(1371,140752589652173),(1372,140754468741325),(1373,633898146528692006746722680991),(1374,1153054010859307215),(1375,609136019573626447386241278120),(1376,12349317253),(1377,563017031214735420),(1378,37783212016546201601605668),(1379,13154549853),(1380,846777897163456669),(1381,9445602264933327036583),(1382,633898146528692006746722853026),(1383,35062575263357854942396421),(1384,69827377725500),(1385,121504558719036),(1386,77380587593332631719485585),(1387,69827377741886),(1388,572025877991768095),(1389,9408708773487305965734),(1390,9298023808193663434908),(1391,1643872141999194156),(1392,12215107717),(1393,9445872513900143747260),(1394,12349145221),(1395,131956697014313),(1396,14094467253),(1397,572025879736934494),(1398,64875347238965),(1399,9445809432165856247983),(1400,1153051811836035277),(1401,9408911461862038323366),(1402,9408911461862038347942),(1404,77380587570812985120686244),(1405,8449437547608159715461),(1406,990886487297138836),(1407,8523251547150365376687),(1410,1080943079768596521),(1411,105565330546729),(1412,463926292795170823),(1413,8117414159882394960005),(1414,4353895502947090317353),(1415,8781650092015765151889),(1416,8892402622299001897102),(1417,9445881522747390484639),(1418,1085494518890414216),(1419,633896029395834128106962305183),(1420,69521499588933697965695072),(1421,609136019573626447386241253544),(1422,12349513891),(1423,1026940575633997924),(1424,9003096603039176081613),(1425,140752589652063),(1426,9335106449725394895010),(1427,12349243525),(1428,1507461),(1429,292763116058705949),(1430,1098993767732551813),(1431,8855301925678172479529),(1432,100067638190121),(1433,9297978754048064987190),(1434,99517816094854),(1435,77078356151936474907336882),(1436,37783101282014371540017193),(1437,4353724366161250238495),(1438,8560329705973257527462),(1439,8560329705973257527465),(1440,77380144857964065217847501),(1441,9408893443614701092999),(1442,77380587633871627382128813),(1443,633901773896676373164203933900),(1444,5192923329948036532075826305982661),(1445,9445872508401713160340),(1446,132506252222621),(1447,572004985123282975),(1448,8560118013149324804231),(1450,4685765761687112384543),(1451,14647174191377277050886),(1452,92368977051688),(1453,1085491218543353992),(1454,100067638255673),(1455,1144006672785416293),(1456,122407650373614628820762655),(1457,8855473082259450224692),(1458,1144014365272825887),(1459,4353724366161250263071),(1460,594266229335711037870634868767),(1461,4169256928722756567057),(1462,292766964819157021),(1463,1044935729736646788),(1464,73751264213560905203613829),(1465,13503584176538181550119),(1466,1080989266974941236),(1467,1144046262049292393),(1468,1080989267109158966),(1469,1135039062794535017),(1470,131956831232101),(1471,810733703222796349),(1472,16913301621),(1473,14315123789751604518916),(1474,950367834143244420),(1475,101167217647749),(1476,15302295669),(1477,4949452700382359439254872010825826),(1478,391848905400557599),(1479,100616589312040),(1480,100617394618420),(1481,2398328961401501245469),(1482,9076653869361651949734),(1483,8412544059460740776068),(1484,3726512549656854413353),(1485,9445602261634725052591),(1486,1098999269451530309),(1487,1491063),(1488,851216067459416096),(1489,9002857885867424759941),(1490,213310356627460),(1491,564567155771016743521914953876),(1492,4612172464368527310884),(1493,6087948019062310453316),(1494,1080994217999302821),(1495,4612208498113482891300),(1496,9445881522749001416894),(1497,123155973701728),(1498,12953493673),(1499,463926292258414633),(1500,4169256927623245013024),(1501,62129588469808),(1502,16912449633),(1503,15301640289),(1504,9445872510600199241915),(1505,7674777876553733906572),(1506,2398328957552673685533),(1507,3837386691973973729321),(1508,35667149065325183895003177),(1509,936862535100989575),(1510,1098999269451800733),(1511,981897982156210240),(1512,4353683833214512472071),(1513,1144034165945630846),(1514,936845490053587077),(1515,62129588469840),(1516,7268845916443374665860),(1517,604186074354943536044875022504),(1518,4169459613797343305769),(1519,138546250604604),(1520,572025879736918076),(1521,68727262240860),(1522,563013731270230075),(1523,35667481111223211684913193),(1524,572024230804594735),(1525,9408979022453853921468),(1526,4686004451917607395366),(1527,1139516820879220884),(1529,522476387627212836),(1530,508963937866604583),(1531,563013731270271035),(1532,1293597046759004971236982133828322460260745252),(1533,4280131071041889673252),(1534,572022031244599355),(1535,77380661380308928101482672),(1536,4280131071041889673284),(1537,828755244195700789),(1538,4280113054993441464356),(1539,77380587498732848476881044),(1540,69826908086366),(1541,572022031244877918),(1542,69825297129531),(1543,9445872513900345000045),(1544,4686035980413735206944),(1545,4612172464368527114300),(1546,12617973941),(1547,12349243527),(1548,31434137529985090864611333),(1549,114362498031749),(1550,572022031244812375),(1551,4686004479955556565047),(1552,6087948021261535060036),(1553,572022031244574779),(1554,76171329655755785660235924),(1555,77380661434358721370620077),(1556,2576128491667288936085707345477676),(1557,9408979020803512697013),(1558,15053047628335000698926),(1559,9408979012007553851551),(1560,9408947495606859612326),(1561,14905446628855839596585),(1562,4685765759487552380960),(1563,74357830281905344559374511),(1564,124809335308436),(1565,1148557009375109293),(1566,119860593524822),(1567,4161200181),(1568,9408947493957323702462),(1569,2576128490155799620174094440783916),(1570,1058436632141774982),(1571,262463237744553761983627837444),(1572,17613609726801645310645872814238875652),(1573,122408425186410819356295234),(1574,572024230267830327),(1575,4612194982366664065072),(1576,8892384591956164354210),(1577,1098981675520925859),(1578,9261364504478491115668),(1579,1080983771162443888),(1580,1026913079789002789),(1581,563013732344234075),(1582,1044949476047986823),(1583,4169256928723025199145),(1584,127557309087877),(1585,2398328961401165709343),(1586,1098993770954137747),(1587,31435871591491361634066468),(1588,8818075149170713075750),(1589,1153061709319905485),(1590,262460819745340580137078677510),(1591,8892267488468435869836),(1592,9002961470857877422228),(1593,73752629344685452112052388),(1594,1008926177124515936),(1595,4353895502947090317319),(1596,4353900032388126875727),(1597,936845489248256133),(1598,9408947495606859612358),(1599,4612235521360849805365),(1600,119859250970779),(1601,108313439436965),(1602,140752589668559),(1603,140752589545631),(1604,262470492037476332790507159556),(1605,12349513861),(1606,11274756136),(1607,633902378470239620021729198242),(1608,92369648123944),(1609,139103322013844),(1610,9445872513900143747292),(1611,1000287590675154026141522927648),(1612,37783101295547711215902773),(1613,4612194982366663966780),(1614,77077913385045457242562722),(1615,860223266982658096),(1616,11275083816),(1617,15033761832),(1618,8744279165676485886020),(1619,1080989266169634856),(1620,9408979019154983493822),(1621,76473450475217251330351266),(1622,38387748668267423387263023),(1623,4169450606599229276177),(1624,950348591616041092),(1625,35062575263357854942568468),(1626,35667370430758769628995631),(1627,8560118009301034123397),(1628,1067474069576982676),(1629,572019282331623472),(1630,846777897163571348),(1631,9003074085041173471396),(1632,572025878461734974),(1633,15771967588),(1634,140204712665245),(1636,6087988553658181394524),(1637,134155788320978),(1638,2150190453584401461496005454520324),(1639,1153060608667295932),(1640,9445818463007429894320),(1641,4280153591239049781284),(1642,140753663434974),(1643,12953395348),(1644,37783101282017120319086633),(1645,292764215905869853),(1646,37783211800347027987382308),(1647,101166412439685),(1648,13503521126143398363185),(1649,4612194960923569881133),(1650,9445881516150320775343),(1651,810740302977540228),(1652,4611978786491785977888),(1653,9076870068535266394319),(1654,1148545463832297679),(1655,77078097838972647616594086),(1656,134155183751315),(1657,14765236357),(1658,62129655554115),(1659,123709958094993),(1660,1031424932129947781),(1661,9445818463007429746864),(1662,1044962121103302792),(1663,5172633493308538258687149508755618),(1664,9445881521099398504670),(1665,123709958094929),(1666,4685765759487552249873),(1667,1482921),(1668,9445881514501254799550),(1669,9445881516150522241214),(1670,1802373),(1671,35061247097784547854753812),(1672,7084369478403971252360),(1673,77380587633871626241056925),(1674,15369650324),(1675,70126147096801536703266948),(1676,8449347457470113415228),(1677,3578961118364319547421),(1678,9445881514500046700703),(1679,9445881516149314142367),(1680,1139548160517439645),(1681,120960239321221),(1682,594544975573147703),(1683,139103322128532),(1684,2398355983548215984145),(1685,572025878461554743),(1686,2398346976349430980625),(1688,123708817047700),(1689,1080994217999245484),(1690,3578961115065449054239),(1691,309522188570411273565680205885),(1692,824258249557876869),(1693,1153045214429700177),(1694,1099008066954502370),(1695,4611978785392207241236),(1696,567035779970073751706629742642),(1697,990907379897245829),(1699,1085495067438252168),(1700,1139534415682830529),(1701,292764215905853460),(1702,2398355983548685721617),(1703,1044962120297414791),(1704,9408852908469007302810),(1705,74357830308926942525276326),(1706,1013430876397756575),(1707,1876115),(1708,1153061706366836926),(1709,1044962121103302852),(1710,1153061707440586959),(1711,70126220762165797121491079),(1712,3578961118364319547423),(1713,9003074085041039106244),(1714,1085495068646211720),(1715,436884901540003869),(1717,15101173908),(1718,15101173893),(1720,8523251547150365376678),(1721,1076487869727113412),(1722,9408924972660920205478),(1724,81917643251765),(1725,9334917296341484306460),(1726,1053966022494265479),(1727,5192923331761572821935160869372066),(1728,4612235521359775965229),(1729,37783211921944217926385709),(1730,4685936901221731721257),(1731,1031425481885761669),(1732,13154820275),(1734,463904850171043881),(1735,990892534409740436),(1737,12349235336),(1739,2398355985748245864477),(1740,4611978786491785797661),(1742,15100870713),(1744,4685864843627693793311),(1746,1099008066820260004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740175,get4 s2740175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e417a8131079d 0x1d1c39a88ab03de 0xb403988930206 0x23cc06b89271202) (w 0x177c2f0858280e7 0x1cc2d58901005a 0x16e42df842881af 0x1cc2d580d7123e)) (q (w 0x40e2c1891e81af 0xb42ef85e10b7e 0x4c603985ab1202 0x177c2f085b30205) (w 0x1cc2d58901005a 0x245423e87b48207 0x16ac09888790206 0x1adc06b889300e6))) (q (q (w 0x364c62281e283df 0xb40408a7513b6 0x40c48a80730b56 0xb6098887905ea) (w 0x11f445582d303dd 0x4c443c8103122a 0x35c44980730b56 0x330a016c02d1182)) (q (w 0x2404034891f0b72 0xb4493813110f2 0xb626480730b56 0x185c54b86730b31) (w 0x1db43ae80c480d3 0x8a4116859880e7 0x28740db829e81af 0xb447941038766)))) (q (q (q (w 0x4c60a28d28805b 0x234a0f7c2d30585 0x5743b841f586d2 0x117432641f98f26) (w 0x14e4617428388ca 0x10462fa86f6877b 0xe0a214c3471af5 0x1aec60e43838ef6)) (q (w 0x117636d86f68867 0x294a23ec6491239 0x97432745538322 0x584190829c8b07) (w 0xc7c0b2829c8bab 0x104619384108bbf 0x20622f0c7371335 0x126420a45e381d6))) (q (q (w 0x1b43db45e58b8e 0x199e2e686668e07 0x1d1e06982e71389 0x11723aec5e31145) (w 0x9645dd477b862e 0xfec0c689aa8eff 0x1ed60d685a48f07 0x1c3460385e71841)) (q (w 0x860108c188fbb 0x35d23ffc2e7115d 0x314c15b48218b8e 0x1abc45182f10e76) (w 0x1db215bcbef068e 0x28944904857848a 0xc7c14e48798bae 0x1b7c1bb489382b6))))) (q (q (q (q (w 0xa1c0ad859086ef 0xbec38c459182c2 0x93c42b48ab8dbe 0x17f42e6858a90af) (w 0x234e17588a29183 0x215c11187530379 0x88e07b87490eda 0x1db242bc31b128d)) (q (w 0x6ea46cc36306da 0x88e07b8a0d0446 0x2f12479c6f10cf9 0xbfc33e4901849a) (w 0x19dc37a490d857a 0x245617882ac8deb 0x247e1788a9f0559 0x248e396872b1205))) (q (q (w 0x267c18881d115f1 0x1ce445c41d18bfa 0xec67349278e6e 0x253639d8906928f) (w 0x254e0aa81530595 0x2716397872d1171 0x25364e2894d118d 0x27160ad832b0539)) (q (w 0x1b2c2b3862b1aa5 0x1b341c7872293b7 0x28460c8859c941b 0x20fa533c2eb15b5) (w 0x3fc0584a9f81da 0x3fe07687b68163 0x1ffc1488afb01ce 0x2bde44b8911115e)))) (q (q (q (w 0xf2a57dc5c10b0d 0x2c0601682f1153a 0x193a581c60b0301 0x159c57d4b5384b2) (w 0x24ee016893a95f7 0x2920fdc02d03f5 0xb44ee40a5805a 0xe1e016838693bb)) (q (w 0xd02519c02d1465 0xb45214341805a 0x283e0168a0e9487 0xce253dc02d14f5) (w 0xb45154339805a 0x2aee0168aba9457 0x270a171c02d05c5 0xb44e349c3805a))) (q (q (w 0x2b360168acc938f 0x2c9258bc02d162d 0xb45094b25805a 0x29060168a409427) (w 0x2a42008c02d0021 0xb44dc4a91805a 0x5e01680169373 0x2d0a00dc02d0035)) (q (w 0xb438e4b43805a 0x273601689cc8e3b 0x2a72428c02d10a1 0xb46284a9d805a) (w 0xbbe01682ee9777 0x327242ec02d10b9 0xb46554bc5805a 0x9be016826e97df)))))) (q (q (q (q (q (w 0x323a5f8c02d1afd 0xb44c94c07805a 0x30660168d7c9327 0x33fa541c02d1505) (w 0xb451d4c1d805a 0x2436146890c805b 0x213a51dc0e7153d 0x212c431885b13b6)) (q (w 0x3943db49db82a6 0xb8a622cc17185f 0x4443642e38e7a 0x24fe359893e98a3) (w 0x323e3f780eb0fc9 0xa4464ec2e70561 0x32ae47d88a30d66 0x1fd2661c3670ee1))) (q (q (w 0x1d341994a6794ce 0x26ac1b9852e8667 0x19dc37b452f9886 0x115c65c860e9887) (w 0x115e0958c2b0e1e 0x32e6008801b0fe9 0x44663c01b0f6d 0x339e24884851832)) (q (w 0xd4c37086af08ad 0x6c00b883a88af 0x172c20a4cff8022 0x1cd439989029a5f) (w 0x354e2e48d749a8b 0x35926b4c3431275 0x31426b7c0810ba2 0x24ea6bac01b002e)))) (q (q (q (w 0x35de1e583d104d6 0x3c00a815314cd 0x1e82533c01902aa 0xf3a6bdc0110036) (w 0xd2c19d893b1326 0x264a6bbc72f1aee 0x35f61e883cb070a 0xcec59289931735)) (q (w 0xe846724b9b9afa 0x1126bfca131afb 0xc8c37e4d8b810a 0x365633b829e9b23) (w 0x331a6cdc62b1455 0x1faa663c011002e 0x365437c4d9f8652 0x2d6e0408b5a9b47))) (q (q (w 0x369e0aa81510565 0x1c926d4c3a10e49 0x17446684dab8c2a 0x1cac6bf8c2a99a3) (w 0x28ee0b98a3a9aff 0xe744e38a431361 0x98c13681fa9363 0x36be2e881dd1b5b)) (q (w 0x2ec452a84730a7d 0x36ce36c84d09b63 0x36d629d853d18e9 0x36de39687311251) (w 0x259415980b3153d 0x1abc17982911476 0x12642e8866492cb 0x3fe07f88ae9477))))) (q (q (q (q (w 0x3252154c5d10551 0x2a7e37089031246 0x32e26bdc0171af5 0xe140fd4cb9802e) (w 0x17446b98a3a870b 0x2ecc40c4a3b84ee 0xf4413583869767 0x264c58b423d847a)) (q (w 0x8f611e834b0676 0xe2c1c24d738e76 0x67c03581d8870b 0x3bc078883e9b73) (w 0x3c60ff83b881df 0x61a6ddc61f0e2d 0x7745ea80ab042e 0x14cc29b8d7497ab))) (q (q (w 0x25e46b9889a9b7b 0x36fe103829e9ae7 0x370638b8ce10765 0x2f5603f849b17a9) (w 0x35ca6e1cbe90765 0x187c3254d739066 0x6643b387949b8b 0x1e560698a748333)) (q (w 0x1126e3c63f0b41 0xfb420b46018c02 0x18bc2d04dc98922 0x174413181e28c5f) (w 0x98c0cf81e09b97 0x373639b8c94833f 0x357a564c3531591 0x3943fa4d5f8b96)))) (q (q (q (w 0x28fe51f8a5c9b9f 0x29763d280e51035 0x34e0698a430559 0x2bc65a38af10e0d) (w 0x357a6e8cbe91b89 0x5bc0fd406f80de 0x357e15882ad0526 0x65630d81950b31)) (q (w 0x21b223fc5ef08fd 0x17d46144dd381ca 0x375e3398bf89bab 0x37663f6834d1105) (w 0x37126e1c36f1b85 0x3a46174ddb8496 0x107c233840a985f 0x3a46e74ddd8836))) (q (q (w 0x3a407287bc9b9f 0x378602e83de9bbf 0x26aa6f1c1890581 0x11c420b4de58c3a) (w 0xb0411487769bcf 0x2b7e56f85f68eef 0x12645ad89dd1add 0x125624a85609bd3)) (q (w 0x37ae6c980ed0f49 0x49a6f6c5390ab5 0xfec6444def820e 0x65c6234c8987fa) (w 0x2cfe31f8b3e832f 0x2a2623c4810c99 0xb3c44e4df1812a 0xd84661489d850e))))))) (q (q (q (q (q (q (w 0x18e41d08a549987 0xdc44ea4df38d96 0xd3413089b89beb 0x3a43d549ed93da) (w 0xd043854df781ca 0x16460af85909bf3 0x16924dcc2311371 0x5842ba4dfb8806)) (q (w 0x24ea6ffc5651bfb 0x195438e4e018eaa 0x1c842398bb08cab 0xc4414e471d8dc2) (w 0xb2c3a58b1a9c07 0x38164e288e88e97 0x52e14e814b113d 0x24ea703c62d0a85))) (q (q (w 0x8540c04e098c0a 0x383631686649c17 0xf2c1e88a4b0709 0xe14577814c9497) (w 0x159c525834b164a 0x187c30e8dd69497 0x2bbe1bb866d0e32 0x1aac2c38b030b19)) (q (w 0x1c9c704865e9607 0x16326ebcbc50c56 0x2a0a1f9c3f302fe 0x1b8c5dd83eb19f6) (w 0x23ea541c5890b0e 0x323267dc8710b7a 0x2b9c6534e0f85be 0x272c4c981e0994f)))) (q (q (q (w 0x201c3488a829c23 0x2a0e2fe86ab15c6 0x24aa5afcb5f1225 0x276a709c87f0b7e) (w 0x32a24edc82b0b7e 0x16e447d4ca98c72 0x2044e54e159206 0x385e31c85a09397)) (q (w 0x386644a85bf10c9 0x245a70dc2f51395 0x384270ec8750b7e 0x384617a8081005a) (w 0x32a26ebc5c71bad 0x32a6592834b1276 0x2a5a541c5cd1505 0x2a0c47d4e1f8ce6))) (q (q (w 0x16cc4844e219206 0x100c7034e23921e 0x7ec0168e169c0f 0xfac50d4e178d96) (w 0x38362438e0c9437 0x7ea712c60503f5 0x18b46754e278732 0xd543198c0699d7)) (q (w 0x16c45fd43418682 0x38a631a865c97f7 0x32fa032c14500c9 0x187c6f24cbf8b82) (w 0x2c4e6da8b129bcb 0x2f6a3b2c7930ec9 0x23a26dac7070d22 0x112c5a34e2b86de))))) (q (q (q (q (w 0x18e40a64e2d8e0e 0xdb45ab88d8829b 0x7225abc36911b3 0x12446c41c98c32) (w 0xedc52381c1063e 0x16ec0b082590772 0x38be0ad829e91b3 0x34e23bcc03d0ef1)) (q (w 0xa4467c4d398522 0x373e0758dce99f3 0x2d42703c5c71c0d 0x14f454a4b5185da) (w 0x1ea636487a8952b 0x25f2526c2ed1499 0x1a7c5124e318d6e 0x224e16d8892944b))) (q (q (w 0x1e523bfc5bf0efd 0x1b0c44e479585e6 0xfce35983f29c67 0x33aa61bc6cf186d) (w 0x1a9c6c04ceb8b8e 0x2b3e3548ace9b03 0x30721e1c5b70785 0x3dc3a94c1d8d9a)) (q (w 0x28463638a108ea7 0x2c2538c6a714e1 0x1a9456240b1894e 0x1e3998006894f) (w 0x3642562c6a718fd 0x1b1c0ca4c7f8d4e 0x8f617a823c832b 0x38425cdc2e91735)))) (q (q (q (w 0x314c6af4d918b96 0xd06395834098a7 0x360a589c3bd1625 0x1ad43b74d5f8d4e) (w 0x360e1688aae8edf 0x2c02656c6c31959 0x35cc4334b018e6a 0x26c617289b09ae7)) (q (w 0x10ba23fc5d708fd 0xf5c644442f8bae 0x1a635f80689913 0x1be20e4c5d90391) (w 0x16c42fc4e118d3e 0x325e16a8c968bf3 0x37fa71ac2d51b09 0xbd44f64dff8b62))) (q (q (w 0x307e35b8c1e93db 0x16421ebc3d70f05 0x2fcc5fc459185a2 0x2fe636382c08f07) (w 0x26b2001c6c90005 0x33624d6c6af06a6 0xba40034cd985b6 0x37fe3548dfe800f)) (q (w 0x38de1f283f90829 0x389271cc3991399 0x3896385870d0dca 0x38ee24386350cc9) (w 0x37d271ec35f1b19 0x13d45784df58a52 0x1b420e4e3f8dc6 0x37cc71c87269c83)))))) (q (q (q (q (q (w 0x2c3a6f9c72b0dc2 0x6ea721c53d0c6e 0x16c31445b58b6a 0x383411781ae80b7) (w 0x2fba722c5c71c0e 0x12cc20b4e4785d6 0x14c460c44b381f6 0x1abc19f8aa29c93)) (q (w 0x392e30b8a109547 0x3142726c099035d 0x31462988b430036 0x284c6294e4f8a6a) (w 0x394649e812a98a7 0x394e43885b711f9 0x39562d985b710f5 0x395e43885bf1205))) (q (q (w 0x396627a85330ab5 0x2f6a6aac4851aa9 0x32fe2b38cbf042a 0x246a72dc40707bd) (w 0x23f272ec9130b5e 0x37cc40c498d931a 0x314e3578c529be7 0x1abc5098bc103f5)) (q (w 0x212c2d7884e9783 0x218c3158af29cbf 0x388a579c15302ae 0x1a0c3854b7d96fa) (w 0x16e44004e238d22 0xa5c70b4e618ff6 0x6944e38d710d32 0x216c2dc884a9c2f)))) (q (q (q (w 0x22542d9888e9cc7 0x374e0748dd29ccb 0x52a733c53118ad 0x59c472414b82c2) (w 0x177e35485df053a 0x672734c4331355 0x1b8c5a3419d8092 0x39b637187069cd7)) (q (w 0x27fc581803f1925 0x39be2b385c307de 0x2f3a738c48d0ab1 0x12b44de4e7387d2) (w 0xe3c38e4e75819a 0x235628588d49cef 0x12e273ccca912c5 0x2d144aa4e7b807e))) (q (q (w 0x243a5a2c6ad0dc2 0x30d273ec895113e 0x1cac4834c358486 0x16f444f4e7f8e6e) (w 0x3a0e1b78dba9d03 0x27fa742ce6f0ff5 0x2a2743c5670b86 0xfd42c74e8988d2)) (q (w 0xf42745c6ad0c12 0x61a4dcc3cb1372 0x32de0ed8cb70432 0x5de2b3817714b1) (w 0x55c0f88b3f0b41 0x1dc259fc1a50d9e 0x1dc2746c315064a 0xa82747c3190656))))) (q (q (q (q (w 0x126c20f4e918512 0x3345304e9387de 0xc7c078829c94c3 0x32ce3548cb281e3) (w 0x37e221bc4371355 0x25426fcc6ad0a16 0x1ab44de84b91692 0x6c1ee49bd8a16)) (q (w 0xfdc1fa8435002e 0x5840ad80029693 0x3a562558b488007 0xae405a82870005) (w 0x142c08789bc8007 0x108c213853e937b 0x3a6618383569d2f 0x3a6e01e80370145))) (q (q (w 0x3dc3a2875b0189 0xdec0c58a1c818b 0x1d6e12c8d668e8b 0x15842f3847b16a5) (w 0x38ac1d94a1d8e0e 0x19dc7414d679126 0xf4075894a9c57 0x3a7606080089d07)) (q (w 0x3a7e06480d9107d 0x1fe24dcc73b1371 0x2fc06a89e50642 0x3a8e1ba82be9d43) (w 0x16461438bd10b22 0x233c2e2858510c1 0x1b8c2558e3f0e0e 0x26e43698b250a8a)))) (q (q (q (w 0x226c6b9873b1a92 0x1ab45ae82d31066 0x2cc427f8c8d059a 0x20ce39b8de88b8b) (w 0x218639b84ff1335 0x5844dcca891731 0x1c1c47d85e71513 0x2fc5ce4b31992a)) (q (w 0x1ab40a588d7173b 0x17f46fe88fa9ae7 0x79414e4dfd8bce 0x33ec0f2c16111ae) (w 0x30b2752c87111f6 0x30c0044c2d8ee6 0x2e62753ce8f0182 0x1b3473b4ea9850e))) (q (q (w 0x3aae0368bca9cef 0x27344ae81e90305 0xac455186950d36 0xd1c1788a83055a) (w 0x34524e6c6ad176a 0x17f41f785cd1ac6 0x60c15a4a838d5a 0x2a8e346868f12ba)) (q (w 0xaa567c0c3159d 0x3ab614e8d638516 0x1ab427c84ab096d 0x3ac606487be9d5f) (w 0xb4c759c2871619 0x2fac70483c89d6b 0x3ade17a8d769c13 0x27a617a808113d1)))))))) (q (q (q (q (q (q (q (w 0x12ac271810d0975 0xf22086c6ad0dc6 0x32fa75cc27705ea 0x3aee2fe8cbf8b82) (w 0xbd432f85fd196d 0x52a016c5c9005a 0x2e7441a4cb7817e 0x31ce639858e973b)) (q (w 0x55c21a84ab0d39 0xa5c59b4ebd82aa 0xd5c182869c966f 0x12ac1858b450ad2) (w 0x1ab43938db109f2 0x83c33143058dc2 0xc843f74ebf8c0a 0x37e41824ec19136))) (q (q (w 0x295427c86330e16 0xc1637086ad1b62 0x32326fcc4691d7d 0x7b41d14ebf85a2) (w 0xe845f843a383d2 0x142c68943a18dc2 0x2eb43844d138d5a 0x23f2761c2ad0d2a)) (q (w 0x222c43888fb1bfe 0x3b1673b88a29bff 0x1ab46b986931661 0x3b1e1f288349663) (w 0x1c3434985e7097e 0x2fc59883110e16 0x234a598c6ad0296 0x234e166829f050e)))) (q (q (q (w 0x1d144bd8bd11d4d 0x234c764c6c1050e 0x1a8c47f88cd059a 0x21c40b082eb1146) (w 0x3b3650b88a29d97 0x3b3e423831117de 0x3b3a768c693096d 0x2d3c40c4ecf82c2)) (q (w 0x211c5f78abb1146 0x23f43678cea9da7 0x179c6fe8bfb0ac6 0x3b4c445456382c2) (w 0x17f42e68db49da7 0x121c3314db58696 0x13e42838c750c6a 0x3b5e71e88fc9dab))) (q (q (w 0x2c945dd8ed51b69 0x17f442386ad0676 0x15ac32188471c42 0x12fc05f81d09b6b) (w 0x1eec25f41d18d5a 0x271c1824ed58b1e 0x31ac42386cd1626 0x5845a28ecd060b)) (q (w 0x37e45054ecd9116 0x37e631886cd180e 0x3b6668f8b8d1031 0x214a680c5311a01) (w 0x13e463a871d05e2 0x211c1a3896d10ba 0x37cc47e485398d6 0x15cc33c85651062))))) (q (q (q (q (w 0x1ab406d84bf07ca 0xb8442ec6a1108e 0x30ec3198c071146 0x37ce4aa85e7108e) (w 0x23f42b280db1509 0x31d423682371532 0x1a5c255894914aa 0x25542f38df30d1a)) (q (w 0x18cc19f8c6b0d42 0xcfe4238c3b1426 0x347c47e85531031 0x198c32e82310b8e) (w 0x13e43828c75090e 0x18cc60388a3067e 0x30ec63588471426 0x31c4574433f85c2))) (q (q (w 0x15cc2ba83e502b2 0x10722a9c0db0aca 0x20842e38e4500a2 0x282c236855311fa) (w 0x179c35080db1546 0x301c24386ad1302 0x33ec4238c3b0c62 0x30ac27c8c7511f6)) (q (w 0x214c45c833f18d6 0x14647d8cfb10e2 0xcfe42380db1399 0x1c4215bc0db056d) (w 0xd1c710455381b6 0x19762b588470c86 0x1f5a388c53d1af9 0x90412b8663091e)))) (q (q (q (w 0x324c02188e290a7 0x36c14882e7071a 0x2a164238eb6939b 0xb447e898d1801) (w 0x180c1f28c750c6a 0x254425c810d0bce 0x27b413b88fb0d42 0x15040f981e90d5a)) (q (w 0xb6423823d150a 0x3892086c5d11c75 0x61c6dc4541964a 0xbd40168e9f01b2) (w 0x211c2a081e904ee 0x432016cbb50d5a 0x141c27c8c7504ee 0x107432086648a83))) (q (q (w 0x174404084871c1a 0xbd42a08b251c12 0x13e463a88470d5a 0x2e2a2a0c2770a0e) (w 0x23f463a85650956 0x20641d087271a3e 0x211c35688311d42 0x25542f38c6b0d42)) (q (w 0x36ba1d0c28705ba 0x2fc41818187046e 0x263439380811a1a 0x1b843858b45108e) (w 0xc1445183a10d5a 0x2d1445c88fb1116 0x263404088288607 0x12ac0868c748743)))))) (q (q (q (q (q (w 0x98c16b83a110ba 0xbcc4b28bc11146 0x2d144aa85e70606 0x31ac45c88fb108e) (w 0x18142e8865e821b 0x347c1cc8dad03f6 0xa1c41888190e22 0xb744838631108e)) (q (w 0xc146fc8c268607 0x1072182c8470d5a 0x26342018081090e 0xc0c45143998b56) (w 0x241c45c888b060a 0x314c13182a88607 0x31d418180db05e6 0x31ac423810d09f2))) (q (q (w 0x141c63a410d920e 0xe4c68442a989f2 0x25b42f38dfe8607 0x211c3568e7912aa) (w 0x8f21d0c9071172 0x1a344bf4605908e 0x24ec1d086051b62 0x1ab45a38b45084e)) (q (w 0x22e448386e1108e 0x181606d891e8743 0x31d4320c3ef1d5d 0x241c15489550c12) (w 0x34547558e9e9053 0x1c746ac868d07de 0x241c4238e011052 0xf8446748299172)))) (q (q (q (w 0x10d4008801b10bb 0x35242988b431692 0x247e46f860909fe 0x35444c18a6b1d31) (w 0x1ab427f898b0956 0x5c1ee84b692a3 0x36406487e7086a 0x2d2c2b08e3f0d26)) (q (w 0x25b627f86ad15e2 0x1f9c62b84ab0fa5 0xc0a3f3c4ff0ac2 0x13fc36943038c7a) (w 0x6ac20485a89317 0x1b4c4b641ab8c76 0x1aa4766463b89fe 0x1b8438583111116))) (q (q (w 0x10d41f049ed8d5a 0x122c29b855e950b 0xc447568b989547 0x15d422185e717d6) (w 0x15940b08b09155a 0x1444454b8b8d46 0x347c3888e2697e3 0x30ae1348030984f)) (q (w 0x3a3464b4c7183d2 0xc4406d8c9c992f 0x26e264ec29116aa 0x1c2c4aa83110bce) (w 0x26e637081610d5a 0x12e407480e507b9 0x383c5c54d099a1a 0x375c5f88b8b91fa))))) (q (q (q (q (w 0x23ec43888470d5a 0xd7c68d4d5199f6 0x347c3888e389afb 0x36c68447118dc2) (w 0x2fec0db87909a3f 0x142c68447918d42 0x171c7064dad81aa 0x38d41db88fd0482)) (q (w 0x347c40c4daf86d6 0x222c4db87f9026e 0x23f26d8c8471662 0x3b3c7694db99c6a) (w 0x2cc428587f91d96 0x33ec438833f1116 0x354448388fb0d42 0xadc445433f8992))) (q (q (w 0x21c419f8e0f05b2 0x3aa4451433f8992 0xaa43fc83050642 0x1445f889ed0a16) (w 0x14645c88fb10e2 0x12ac6d783e918e9 0x36c4c188a30972 0x2cc4686888b071a)) (q (w 0x3ba182c8fb10e2 0x1f5c40c847718f6 0x90412b8b550cc6 0x1a8459583210ac6) (w 0x32742f14563890e 0x36bc45185631116 0xc1428582a90ff2 0x14448388710d5a)))) (q (q (q (w 0x168c47d86a119f6 0xc16264833f1172 0x3a44518e451b71 0x1fe409b881901d6) (w 0xc146d8850b0552 0x22e42d18051120e 0x23ec67d86a1067e 0xc2028c4c910e2)) (q (w 0x1f0a018c0a70436 0x12fa053c48f1b9e 0x86e3568af90556 0x1324028865d1b69) (w 0x1c445b688188557 0x211c6fc88a30622 0x3aec76b8ed8860b 0x37e445183051116))) (q (q (w 0x260428582a90ff2 0x17f432186ad153e 0x22e4438884700a2 0x7ea182c4c90556) (w 0xfbc0e8433f84d2 0x132415588b90b46 0x7460288c950d26 0x4fc0538c6f0fad)) (q (w 0x206442983b9140e 0xfdc5a486351472 0x284c10d87f90ef2 0x74444589b706a2) (w 0x325434986d50dc6 0x21c442380510bfa 0x241c15588b90b46 0x29e18884c9060a))))))) (q (q (q (q (q (q (w 0x904429846b0ccd 0x86e3fc8b2b03a3 0x228c10d81370bc5 0x222c75d88fd1c6a) (w 0x1fe445c88710bfa 0x1f5c2478c708437 0x206404c83b9027e 0x284c31a8853077e)) (q (w 0x141c15487f90436 0x1ab418880a70a16 0x21c442380510bfa 0x241c15588b90b46) (w 0xee2053c4c9060a 0x173456a41d183a2 0x123c04a8c7103f6 0x4fc09b87d71032))) (q (q (w 0x211c2fe832103a2 0x3bc45141d18ff2 0x123c61540ef86d6 0x3bc1db813f0fae) (w 0x214c51c88190132 0x5fc0bd81fb0c6a 0x1fe40e8888b18e6 0x1b5428585070552)) (q (w 0x201c4cf86910d2a 0xc1448380a715c6 0x21c415588b90b46 0x1442fe84c9108e) (w 0x6740dd40518d5a 0x36c25c40998382 0x32ec30b8790814f 0x383c5ce814a81df)))) (q (q (q (w 0x2fc3af419d8d5a 0x6443d480c483a3 0x8435d828717a2 0x3762010c19113ca) (w 0x83c13f40c58852 0x86e29e8daa841f 0x107a13fc07d082d 0xbfc1c042ab80fa)) (q (w 0xf3a17fc9d5152e 0x303a132c26505d6 0x36242a943058daa 0xe0612d864e86a3) (w 0x3b4438543bf8902 0x6ac00b44298d5a 0x158e0c88068891f 0x18d6509863d1b51))) (q (q (w 0x1df231ec6ad14ad 0x2e2c44541e783ce 0x21c442383471952 0x1a3406d84be8cbb) (w 0x179c325861514aa 0x2d1c4aa888b089e 0x23ec37086ad1372 0x2c62227c90304b2)) (q (w 0x1b3436588190436 0xaa43fc871d026e 0xecc1af844f0a16 0x22e42d182590772) (w 0x1ab447d86a10cba 0x13244818e5710e2 0xa10dc31100a2 0x30c1d9829f06ce))))) (q (q (q (q (w 0xa1c4f282f90182 0x23fc44583570d46 0xc3c08b83a90622 0x4dc40c8b131146) (w 0x21c448182591742 0x2d1402888290b46 0x241c10d89550c12 0x8445142f98992)) (q (w 0x18541dd8c0711fa 0x222c1d9864b06be 0x179c17c87f9136e 0x395c4238955168a) (w 0x9642d186e10622 0x240c483821b1052 0x86264887100a2 0x83c0188c9f1ab1))) (q (q (w 0x168c1d483110f4e 0x18d4438890304b2 0x1f5c40c80950a7a 0xaa43fc813f026e) (w 0x2e84010850b0a0e 0x86c41485a304b2 0x240c4388847120e 0x23f2010c0510992)) (q (w 0x30a41c28a9715fe 0xa1c14485ed1146 0x234c22182850cee 0x58446b8b991512) (w 0x88442388ff119a 0x2a5c1828cba841f 0x1a4c1f78ed48437 0x32ec2f387070d22)))) (q (q (q (w 0x60474342f98d5a 0xd7c13243059a1a 0x14a45a789d51146 0xa8405e81d084cb) (w 0x16642878679026a 0xf3c46981b700d2 0x99440c83870126 0xbe4120825b0fae)) (q (w 0xcec18288fd0c2e 0x383c35d820f11f6 0xd341a3888b0d46 0x841a58847164a) (w 0x14472b89030622 0x1d3a049c4c910e2 0x6ec06080c30326 0x1084426815b138a))) (q (q (w 0x32ec219864d087a 0x170c5ed40bd8c2e 0xc20e8c6ad0ace 0x96c3eb80970912) (w 0x74447e80bd0482 0x141c154870508b2 0x383c10788fb0126 0x2c943fc888b0d46)) (q (w 0x1bbc1a6834b068e 0x21c442388ff119a 0x14426489031cae 0x228a018c0210622) (w 0x4dc40c8a0701d6 0x9642d180938772 0x149405e409790e2 0x22e20e8c6ef0436)))))) (q (q (q (q (q (w 0xc440108031012e 0x83e26480511206 0x35cc5448693181d 0xbe447e42658d5a) (w 0x1a8c13288fb060a 0x1fe44db83551116 0x841888e57041e 0xc445c82590b46)) (q (w 0x132443880511206 0x168c1888092841f 0x21c448188b904b2 0xc4107850b0ff2) (w 0x8602884c90042 0x1b2c451835d0e39 0x2fec45c88fd1cee 0x23ec54481610642))) (q (q (w 0x347440c40318bce 0x4dc30a809386be 0xc84595864b0766 0x1a8c018882904b2) (w 0x1444818e5710e2 0x1fe415489810bce 0x241c370870b0a16 0xc626480210d5a)) (q (w 0x222c37786051171 0x1f5c5e18818841f 0xad2132c13f026e 0xd7c38e868f01b6) (w 0x2d4c23d8265076e 0x86410f820f04b2 0x21c430781e90426 0x179c02889031cae)))) (q (q (q (w 0x1fe4154898108a6 0x1ab4370870b0a16 0x83e264888b0042 0x24e1d989310125) (w 0x6ec3b1802302d9 0x186c0c883c30eda 0xedc09b881882db 0xeec505835f0a7a)) (q (w 0xc540b688fd0d96 0x301c4518093064a 0x211c47f864b0c2a 0x20a430582590dc2) (w 0x21c4018820f0ad6 0x179c02889031cae 0x142c3fc82a91302 0x1ab448386e10e16))) (q (q (w 0x22e2018c4c90042 0xc417082d91d8a 0x241c370870b0552 0x8426488710d5a) (w 0x6742a9888a8063 0x1c2c2f386930d2a 0x8443886ad0e1a 0x1442648e5711f6)) (q (w 0xa742f58d628127 0x1245448b9911ae 0x58435081c11446 0x227c6e28ea682db) (w 0x6342198782841f 0x266219dc6170aca 0xbac20182cb06be 0x1a2434a833b11fa))))) (q (q (q (q (w 0x228c10785e70e12 0x1240b68ec90632 0x1ab451181c10312 0x1aec35088ff119a) (w 0x39a2107c16108b2 0x2e642f586470512 0xcee12882471512 0x228c1a5c2eb07a1)) (q (w 0x83c120833b1d92 0x22e447f88cd02c2 0x154a107c4590d42 0x1ab406d82f11d86) (w 0x1a2420185a88677 0xcec44543558d22 0x24c28382a9041e 0x240c72b887111f6))) (q (q (w 0x22e4018802100a2 0xd7c1e640938992 0x185c17c87170482 0x182c36a830511fa) (w 0x1aec356870d0e16 0x8402884c91206 0x5e4581420f8062 0x159c1f785c30806)) (q (w 0xf3471e88a282f3 0x23f405e82410696 0x83c154845902f2 0x23fc46686ef0536) (w 0x13244818e5710e2 0x15ac018802100a2 0x6ac65d88fc85f3 0x38c5e08c75107e)))) (q (q (q (w 0x182434486e3019e 0x388c31e85e70c16 0x211c356870d0e16 0x1c242c28ae881c7) (w 0x154c15686950d36 0x222c35680db05e2 0x8404982f91172 0x23ea049c4c91172)) (q (w 0x222c349819d041e 0x23544db8d130bce 0x22e404987f90a16 0x1442648e5710e2) (w 0x179c349819c8127 0x1fe4285870d0e16 0x84356816d0642 0x21c4481809304b2))) (q (q (w 0x5b602884c91cae 0x30a406d84390fb9 0x1ab438586d5130e 0x67417388a2833b) (w 0xc9418a8ddb16a6 0x1c3404b88590bce 0xc401088ff119a 0x1a8443889030126)) (q (w 0x26dc3fc80511cae 0x132447d816d1116 0x87c23d8264812f 0x179c3078b530426) (w 0x6241aa419d9206 0x1c5c0ac86150376 0x1c2434a86d5056a 0xedc47e80db033a))))))))) (q (q (q (q (q (q (q (q (w 0x964356836b105a 0x1fe447d88711206 0xb9c51b419d936e 0x178a107c60f0432) (w 0x83c38486d51472 0x141c154819d1146 0x23ec0b6888b012e 0x8472b86bb0d5a)) (q (w 0x132402880930062 0xc140bc82a8812f 0x179c3058cbb11fa 0x240c04982590062) (w 0x132414d809710e2 0x2f447e416d80a2 0x1c34154845902f2 0x2334377829b02da))) (q (q (w 0xc40108e5711fe 0x144481809304b2 0x25c2b584c910e2 0xfbc201827e82f3) (w 0x11ec1db813f0fae 0x9645a98cbb11fa 0x32aa0cec5e706d6 0x15ac0ce820f81b6)) (q (w 0x2064072842a833b 0x38d447e8a390356 0x5fc0fd820f108e 0x1b543728c7302f6) (w 0x1c2434486910d2a 0x222c07182a9033a 0x395c42386ad02f2 0x24c12c80310042)))) (q (q (q (w 0x132443880511206 0x222a018c0970ad6 0x142c4db870d02da 0x8426480310ff2) (w 0x222c15b88b88043 0x8470782e105b2 0x29aa010c4c910e2 0x3540e28d210d26)) (q (w 0x115a018c34d0a16 0x3052028c50b01c2 0x3ab446b409385e2 0x348204bc1611732) (w 0xe42071c50b038a 0x24920b6c61907f6 0x1dfc48e41799812 0x275411482fe833b))) (q (q (w 0x343458141ab80d2 0x1892109c3ef061e 0x12e2132c715045a 0xfbc285827f81aa) (w 0x90c47442b7900a 0x1a8c1908b2b01e2 0x1efc44a80bf008e 0x3dc686830f0972)) (q (w 0x3c648e8d5707de 0x2792121c15313d1 0x21b208ec11d0236 0x36475842f981b2) (w 0xc166868dea85ff 0x225219dc0c90f79 0x21221a5c85b1a3e 0x2254686835581da))))) (q (q (q (q (w 0x12e21aec85b115a 0x343406a83fb9526 0x113e42d88ad1002 0x20dc4088dad0fe1) (w 0xc8406189e488af 0x12fe05b80f28187 0xfbc04085cf083d 0x175c2ec847c8b0b)) (q (w 0x18162448cfc88fb 0x37c2307c6971435 0x396c20d46198912 0x5dc0408d5707de) (w 0x16ac2dc88bb02ef 0x5440bb4625906e 0x189446141779d0e 0x22f42d788ba8c4b))) (q (q (w 0x5c307897e8c6b 0x3abc20d84670816 0xfbc35680810b0a 0x2d4413681868c1f) (w 0x441f0463d949a 0x1c3c05f8e028cbb 0x199e34886ad1872 0x1a2646185b91175)) (q (w 0x21943f58b931015 0x228c71a8e7e8dcb 0x132447e802110e2 0x21842648021124e) (w 0xdbc31187168e13 0x34843d686d50e9a 0xc4c18f87f90bf2 0x110c04b83110642)))) (q (q (q (w 0x2ab45848dfd17f6 0x190c377856502c2 0x1aec35184c911fe 0xa7405f8a828627) (w 0x199c28587f90642 0x1734460858702b2 0xc4c47d85fd07de 0x39fc43886ad1116)) (q (w 0x132401089270b46 0x221c5248c828627 0x1ab417380db11c6 0x394c18985f98522) (w 0x1c2426488fd0042 0x262c48f431390c2 0x1b7c12881e68bfb 0x2a5c10d81ab031a))) (q (q (w 0x25445e7418d80d2 0x237c5a286090da6 0x36c5a541ab89fe 0x199e3708a1c83cf) (w 0x21ec43985ad10fd 0x1c365fe83d68e13 0x223a388c0d91a2d 0x13fc0f38b4b196e)) (q (w 0x19044b6475f9212 0x1cec3698ab91af6 0x1cb4578464189fe 0x1d8e27f86ad0dc2) (w 0x177e2ef8e2b0541 0x2fc153877d8642 0x202c6d68d090fd6 0x21fc3848df507fa)))))) (q (q (q (q (q (w 0x1aec43986a10ec6 0x21dc4158c8d10d6 0x190443484ff10f6 0xa9e18984c910e2) (w 0x3064036805d082d 0x355c757864187c2 0x343415383ef0fa6 0x132443884ff1056)) (q (w 0x222c2fc88a2854f 0x25a384ce0f05b2 0xf5c4458c2305f6 0x10cc2f685eb11a2) (w 0x3bc2d68b191542 0x23fc45c894d0c2e 0x843848b091206 0xc4c72a86bb0992))) (q (q (w 0x1f145fd47a7854e 0x1a8435681611d4a 0x1d2455a47dd91f6 0x1ea40dd8c010046) (w 0xf0c0ca890d07ca 0x2c6425c84a30322 0x17e406d89831146 0x159446687dd1116)) (q (w 0x1a84384816d1612 0x240c12c86bb1caa 0x1d043708713054e 0x132447d87a70752) (w 0x25a3a4c0210626 0x2ab41908bfb0886 0x4fc64b47dd82c2 0x6ec01187530012)))) (q (q (q (w 0x6441e181950f52 0x1f7444585f91146 0x9643a4850b0ff2 0x1a842b28b090f4e) (w 0x23fc4668e5511f6 0x8438483131206 0x31e23a4c4c9054e 0x2f432685251c3e)) (q (w 0x29205ec6170d76 0x1824305864908f6 0x3814188870f0bce 0x90412d82470fae) (w 0x23343778617017a 0x11c3fc856b11fe 0x19e406b40a58d46 0xa841d98e050c17))) (q (q (w 0x2944a682590642 0x1fe4023806d0d46 0x20fc44580bf0d26 0xc3c0878ccb04fe) (w 0x233435d86ad1a1a 0x3abc6ab84c911fe 0x11c405440a587de 0x1f5c03e8489082e)) (q (w 0x222c05e824104b6 0x1bbc45c894d06a2 0x132447f88cd0d5a 0x3ac01c8d1086a3) (w 0x1f5c04a807d0912 0x2cac09b813f1032 0x31ca01cc3a91116 0x64434d8697140a))))) (q (q (q (q (w 0x96401c820f15d2 0x1bfc38087f906a2 0xfbc052850b0552 0x1ab438487490ad6) (w 0x240c01082a71caa 0x291201cc4c90626 0x1cec31d40a58956 0x220a1a8c8c3041f)) (q (w 0x273461182fb012e 0x2a84219889b07ae 0x17ac58485ad105a 0x22ec30b80ef0bda) (w 0x18ec39d894d117e 0x395426486bb06a2 0x52c4d343519b3a 0x390231dc0bf121e))) (q (q (w 0x21b41fc87099832 0x268c0648e3f0b5a 0x13fc3568d0d03ce 0x1ab40a586671696) (w 0x13fc5a5863b017e 0x244c0e887fa8297 0x79c3b180d5111a 0x18ec12c814b1216)) (q (w 0x13fc72a86ad1696 0xd4407b85d31b3a 0x52e18982a70072 0x1f741f2827f1001) (w 0x2c244e68895155a 0x24ac3508e35115a 0x367427f8e55121e 0x306420541d186a2)))) (q (q (q (w 0x3abc20f841b090a 0x2ab40e083e500c2 0x17ac38641e782c2 0x16b455084330bda) (w 0x1aec44c8b631976 0x209a31dc19d04b2 0xf5a386c8631a12 0x16b41b28aa10866)) (q (w 0xecc5b2870d0c2e 0x17b42f5870f0622 0x1a4c1f28c010bce 0x17e406d89831926) (w 0x1cb46ce84ff0d5a 0x6740f3863b04b2 0xc4c72a86bb0d42 0x96401c872d1b3a))) (q (q (w 0x2a4c45241e7854e 0x2f43fd8e3504fe 0x3434485884b04b2 0x39042028b1e87af) (w 0x324c2558c1907d2 0x223406d89831092 0x212c4898d0d07ae 0x52c39681d103ce)) (q (w 0x395437780f706a2 0xe46ce84ff054e 0x19320a5c3130ba6 0x74630b821b1a76) (w 0x79e20f80530829 0x230c39d898b0fcd 0x6ae2fe81aa8437 0x7421a8c6d317a5))))))) (q (q (q (q (q (q (w 0xa74150867903ae 0xba0ebc6170d46 0x26ac111843f0872 0x19cc36f80b118f2) (w 0x64c0db81b90cee 0x158c0348a97031a 0x11ec2ab850f02f2 0x3dc35d84330c92)) (q (w 0x74412382510c2e 0x6ac1a881d7018a 0x1c1c18885e70c12 0x395435d86ad0852) (w 0x1a4c1f78eaf1b3a 0x13fc08780bf0fa6 0x2a43e7402f8436 0x105c120825b00b2))) (q (q (w 0x1fc40368c19017a 0xc3c13f87ab1106 0x1cec4a688bf1a1a 0x1bbc07b821b005e) (w 0x15ac6ce8e550992 0x1f4c25683ef1d5e 0x1b4c62b402f89fe 0x13fc3568a1c80b3)) (q (w 0x16427f87d30d26 0xbc1f78eaf1caa 0x1c1c3048313054e 0x13fc3e986930d5a) (w 0x19c202cc14b0072 0x3c41508d67075e 0x306419085590a1e 0x1a8c3df8801008e)))) (q (q (q (w 0x269c4958d0d04fe 0x12b41f78d9d123a 0x3dc08780bf0fa6 0xa8430588e880d3) (w 0x1ef419080470766 0x224c07b8d0d056e 0x1c3c10a87ba8163 0x2c465d85e70b1e)) (q (w 0x1ab414d86a3033a 0x96405f83ef1caa 0x3a2c705870e8163 0x105c20280170c12) (w 0xc3c436806d1832 0xfbc75786ad1a1a 0x1f4c25686970d26 0x1a405880bd89fe))) (q (q (w 0x3abc0878d9d0d76 0x12b434b869307de 0x1cb401784ff0fa6 0xa9c01c814b00b2) (w 0x1cec3af402f8626 0x36741898e1d10ea 0xe6264802f11fa 0x3064720840519fd)) (q (w 0x324c46e84ab07d2 0x223a02cc84f1a4e 0x3543fe85d501b6 0xe445e8059017e) (w 0xc4c43a85d31212 0x132401788fd1b3a 0x213c68686408073 0x1f4c25683ef1d5e))))) (q (q (q (q (w 0xbc47e803909fe 0x1504016402f8992 0xb626488b9124e 0x228c1fd80ed1d3d) (w 0xe8411e8819169e 0x22e45da888b108e 0x228a01cc4c9005a 0x206202ccb4f01da)) (q (w 0x3ec74f805901d2 0x222c17a8039129a 0x343426488b9176a 0x5943c140398102) (w 0xddc1fe822918da 0x16b4550843313aa 0x1aec30b8529169e 0x241a02cc5650d42))) (q (q (w 0x23fc0da80591aee 0x116448188fb108e 0xbd4423823d1032 0x13241548bb51116) (w 0x29d40748e9e80d3 0x16445c82f51032 0xaa422c8069129a 0x222c01689030072)) (q (w 0x263447d88b9176a 0xbc0da84c911fe 0xe6430802d81ee 0x164034cdf71021) (w 0x34340da86bb02da 0x22ec46188bf09fe 0x274202cc20f118e 0x260c053869b07ca)))) (q (q (q (w 0x159402c89a11106 0x83c45d87630d42 0x13fc07b802f036a 0xb601c8b7d005a) (w 0x19245fa85eb0331 0xaa40b988488073 0x20471d819f1b96 0x36c62982630ba2)) (q (w 0x3a7a02cc84705e6 0x211c68683fb0c7a 0x1fcc20f40a78ba2 0x29c058c2a9090e) (w 0x2044458e331146 0xea408680590ba2 0x372a02cc4c9108e 0x221c62983e51756))) (q (q (w 0x38cc44580db05e6 0x39fc2b286a1108e 0x2c2062c0810992 0xd5405340b1908e) (w 0x31445180b11a1a 0x211c02c85d10102 0xafa02cc4c911f6 0x279406080091986)) (q (w 0x1f443fc83210186 0x23fc7508287137a 0xc846cb40a785ae 0x31607187f88163) (w 0x15dc0ac83a511c5 0x29a078c88707ca 0xb5c264828718ee 0x341c44540a78d76)))))) (q (q (q (q (q (w 0x132447d8059014e 0x330c63b800880b3 0x279406082bf014f 0x36b43fc83210186) (w 0xa1c3e888311032 0xb5c264884711fe 0xbcc07840c38d76 0x164061888b01b6)) (q (w 0x132447d85650d42 0x3b474f8a7480b3 0x263402c88a305da 0x3dc016802f0992) (w 0x2fc6a5880480b3 0x209c431870d1b5a 0x3c668388988187 0x13fc1b480c306d6))) (q (q (w 0x30c51680f08187 0x13144ea40c385ae 0xd2c41140f18b5a 0xdac16b8da101e2) (w 0x434683888c821b 0x21843b180c31c66 0x16427f802d005e 0x164419802e821b)) (q (w 0x343419d88dc8297 0x1d8c43188b101da 0x43402c817989fe 0x7fc65d418d8296) (w 0xff4217878318da 0x16b40b68aa10866 0x1aec45688a90c2e 0xfea0ccc5650d42)))) (q (q (q (w 0x3ac40488150192 0xdc4686819901da 0x6660da836506de 0xff42878d030071) (w 0x27540b68aa10866 0x22b445486170b5a 0x13fc0cc40398d76 0x113c16e80b08333)) (q (w 0x67e27f80f106ba 0x3c401c80eb1045 0x13fc0cc819f036a 0xbb404083048073) (w 0x63427f8039114a 0xb4017810d0296 0x2df2016c05901ee 0xb602c802d10c2))) (q (q (w 0xe624384930021 0xb402cc5cf0c1d 0x3644f5402d805e 0x22c4176807b01f6) (w 0x43629a8e6681e3 0x95418f8dbf1975 0x218402c820e8297 0x132447e802f117a)) (q (w 0x20cc3b1418d805a 0x23f4017891b0333 0x20ea0cfc02d0992 0x1ff40768e7519be) (w 0x38cc0c641ab85da 0x7461b880b08373 0x229c07581ab103a 0x67c0c682dd0372))))) (q (q (q (q (w 0x223a0c6c02d005e 0xb4017818d1a0e 0x20fa016c02f00b2 0x3b4017ce9f19e2) (w 0x34347528ec91146 0x23343568e0f02c2 0x1fe443888fb11fe 0x132401087390062)) (q (w 0x154c34d898280b3 0x1ab402c888b068e 0x1dc41f40598992 0x3b474f80fb01ce) (w 0x3b245cc418d85d6 0x5840c688a3050e 0x21c447f88cd1c1e 0x24c445418d8992))) (q (q (w 0x1fe402c8701031a 0x1ce426488fb0062 0x22e4010894d0042 0x3a7c66b40318992) (w 0xb417a8bb5108a 0xc601884c91172 0xa7c18883210189 0x1a840b082871d42)) (q (w 0xcd202cc4c911f6 0xedc1d98205026e 0xda433c828d0316 0x1fe2062c83114a6) (w 0x1c04684405180a2 0xf9461082b4831b 0x260c25c85e70d36 0x67e06d86ad0e1e)))) (q (q (q (w 0x2c3c1af8d4d0fad 0x18dc201853d0e52 0x1440c6819f0552 0x222c06d80c51032) (w 0x211c47f86ef00b2 0x39fc47d86a10b46 0x96401686cb0dc2 0xc401089071246)) (q (w 0x2d5a028c4c910e2 0xc4454483b30bda 0x4dc3fc80d501c6 0x70402488ff11b2) (w 0x23ec523825902c2 0x16645186e10bc6 0x1fe415881371741 0x36c3a3829105ce))) (q (q (w 0x228c02c888b0eba 0x168c2c986ad00a2 0xb473f88fb0d42 0x84483892304b2) (w 0x14626488710062 0x2e646d68ea70ff1 0xa1c3a2897b17a2 0x233435d888b02c2)) (q (w 0x166264884711fe 0xaa403e849d19f9 0x211c09f8d090fae 0x25415440c58b8e) (w 0x1f424e80a91a12 0xedc12082570fae 0x36b43fc40c5818a 0x36c0628819108e)))))))) (q (q (q (q (q (q (q (w 0xdac6d0881900b2 0x168c4388847005a 0x1c4c3a084c911f6 0xc41d4802100a2) (w 0xf942438d5a80b3 0x23ec75288d70552 0x5a062c5c710e2 0x12ac1f083e919d6)) (q (w 0x39d413f8d0d0d2e 0xc843fc850b14d6 0x168c423888b018a 0x8402887130e82) (w 0x228c36780310752 0x31601684c900b2 0x20643fc81371939 0x228c06280eb0e8e))) (q (q (w 0x168c26486ad00b2 0xaa2028c0510062 0x4fc68487d70c0a 0x378c0ee4059908e) (w 0x20402c8b2b0482 0xb475080510b96 0xa7c0ac89311032 0xc419086bb050e)) (q (w 0x132444588fb0d42 0xa1403a81c680b3 0x3b46b88241107e 0x2c409b835f1656) (w 0x69407380eb1032 0xc8402c88a305da 0x23ec35080510062 0x166264888b005a)))) (q (q (q (w 0xa1c4188dad1031 0x1fe44458031108e 0x20fa058c4c900b2 0x228c07380ed1a1a) (w 0x1643fc850b0162 0x1660288d070992 0xb7445189651115 0xc4028805905ae)) (q (w 0x194c73640318992 0x10742a18c750cae 0xbc20381a71382 0xe6404082a91a1a) (w 0x385467d85ab0d5a 0xbe01684c90062 0x25345a78ec908ad 0x25ec5cc80bf1696))) (q (q (w 0x22fc07b84c9050e 0x83c45d888302c2 0x343445a4031805e 0x83c43480311136) (w 0xbc6ce84ff10c2 0x1b943338e7c8063 0x2d2c4e980bf01aa 0x1cb42f388611c5a)) (q (w 0x13fc35686e111be 0x2fc38640519b3a 0x584143897b1062 0x367443f89131132) (w 0x324074886c80b3 0x38cc417880d1a12 0x1646d08d0d0163 0xbc6ce84ff00a2))))) (q (q (q (q (w 0x218401740518062 0x235c3e2883480b3 0x349c649869307ca 0x219a062c4ff0d5a) (w 0x2292071c7a101da 0x38c06287a501da 0x34346ce8d27095a 0x11c3be40c589fe)) (q (w 0x21cc43d8b590fd6 0x35405f80f710ee 0x7407687ee81c7 0xdbc1d9418d8baa) (w 0x96402383211c0a 0x63448787a51d0a 0x32406a80e3033a 0x5e407b80c5017e))) (q (q (w 0xc4686805100b2 0x13fc5c486bb1b3a 0x2202018c02d005e 0x14468680311722) (w 0x1a2018c02f09fe 0x220c68688c7169e 0x172c5b7405189fe 0x14444d40698102)) (q (w 0x20dc3b18d0d00d2 0xb427f8861041e 0xba028c031005e 0x368405840c58332) (w 0xb5c68680c50186 0x144018802f09fe 0x218c03488b08163 0x1a342e582a48187)))) (q (q (q (w 0x2cfc3fa40e38d2e 0x349c25680e311ba 0x11c2ef41798b96 0x22a445287f51d82) (w 0x1a20c6c3a9115a 0x632034c5cb167e 0x35403488810b8a 0x30c0bc80bf0192)) (q (w 0x2c468680c510c2 0x2e2407b803100a2 0xbc27f802d0d76 0x14620387088063) (w 0x212411d84031d79 0x1a5c349868d00a2 0x14668689830956 0x2c63878bad0569))) (q (q (w 0x30e46e848f1425 0x3af42d484730ab1 0x104c05880c302a6 0xfa44308051081e) (w 0x1a4c34d86970956 0x260c4e68c930d1a 0x13fc01686ad01b6 0x2e52028c02f0062)) (q (w 0x2c60d282e50d9e 0x38c46e82f31b4d 0x30e06d86ad1a4e 0x23740a98dfb1d79) (w 0x1a4c34b80e307d2 0x1ab46938c930d1a 0x30c02840c58b96 0xc6017802d0062)))))) (q (q (q (q (q (w 0x14627f85e1194d 0x2de41438d0f1cc1 0x1d8c312806905ba 0x35402c8b75041e) (w 0x343402880c5017e 0xc427f802d1712 0x30c0284059805e 0xb4017803100b2)) (q (w 0xc609b8c62805f 0x1460bf83f70b1d 0x8610986ff0041 0x1ab41f785871cde) (w 0xb42e181770ace 0x2f40104059805e 0x159c35683ef0b0e 0xbc01685c302ee))) (q (q (w 0x2e62010c0590536 0x2bba016ccb31d4e 0xdac433402f939e 0x181c0fd405990fe) (w 0x1b9c3748c370b3e 0x18ac5e283bb0d22 0x22fa034c38f0e66 0x29da05ec891158a)) (q (w 0x176418640c3828a 0xdc433640c58bb6 0x5e60c58c4881c7 0x63629984f30ab1) (w 0x66625c8711096d 0x24420cec5371ce1 0x192a0cfc905136a 0x32d20d5c5e90b76)))) (q (q (q (w 0xcdc5dd41b98d86 0x71e5558abb162e 0x156a0ebc2371595 0x8445b420f89ea) (w 0x23d46e688ec8427 0x88e09f83da8437 0x8de413892f1161 0x210a11dc5311419)) (q (w 0x16f410d423d8042 0x170c525421b8b7e 0x185c21788ef11da 0x1934327861f0c3a) (w 0x143c40b847b06ee 0x132c2ad8e590ac2 0x8ec47c88c909ea 0x2fbc47a825b0dc6))) (q (q (w 0x1f5439d8b9b10de 0x1adc10d884304de 0x1b8c11d88f909ea 0xbac39d8b9b10de) (w 0x217210dc0211086 0x10d400d801107ba 0x3b455c84ff0da6 0x25ca10dc21b0e76)) (q (w 0x1bd212ac61704b6 0x19a437e426f8cd6 0x13ec05242a58df6 0xfbc2e7858a814b) (w 0xc9c18b8c28854f 0x12f426a850c8553 0x1f2a15bc6b50972 0x3943e3430580fa))))) (q (q (q (q (w 0x305c03e80770f86 0xcb4717430d81f6 0x1a1c34d844c8627 0x484183835a866b) (w 0xc1e27384208243 0x17ea19dc3691ac1 0xac21a5c7730f62 0xa6c18883291322)) (q (w 0xd5614b8bba86a3 0xd7636d86d908fd 0xe6634f82dd19b9 0x2fc34b879f0539) (w 0x13942f3810f1996 0xfbc35886f90dee 0x54c0ab85a48743 0xebe0108888874b))) (q (q (w 0x5745fd82030375 0x216c30b883a87af 0x640f582431b22 0xf6e0fb8015001e) (w 0x255a1fdc3230765 0x1ad415a43fd96fe 0xc8c194882f1322 0x104e0a881550622)) (q (w 0xb3416e88e3105d 0x44a214c15102aa 0x259c296442f888a 0x113e1b58c1e887f) (w 0x6aa22bcdcf1011 0x216c3d0848f84b2 0x170c2e385cb0f4a 0x131600a800f0032)))) (q (q (q (w 0x96423d88b31055 0x304c325864907ca 0x11146ea44d58bd2 0x38c41b2836f0dee) (w 0x2bcc4c786d712ae 0x3a1c3d284d50f7e 0x6426288430826 0x20f40a88015001e)) (q (w 0x1fd21b2c69f10aa 0x7741768241140e 0x20ac262c0811396 0x1e9473185bd15e6) (w 0x3c00c84131d0e 0x16ac0a98151002a 0xdac3fa44d586ca 0x2bcc4e582ed131e))) (q (q (w 0x15ac2de8e631056 0x16ac00a800f0032 0x1fd407588088a5b 0x3c00c836b06e2) (w 0x272c2d14541802a 0xfec4364553859a 0x272c0ee82f30482 0x644c789db0102)) (q (w 0x54c0a88015001e 0xd942d585530a5a 0x13543d54365909e 0x213c00a800f0032) (w 0x13561b4895887f7 0x217c296c0210f81 0x3c00c861507f6 0x17cc50043fb802a))))))) (q (q (w 0xecc37b8ac319c2 0x149428f8e870f4a 0x20f40a88ad70826 0x15041b2869f10aa) (w 0x8442f86d7109e 0xd960078019002a 0xd922a0c84305ae 0xd9642785cb0b46)) (w 0x168436785410fe9 0x54007801906ca 0x213c421815702a6 0x6cb)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,144294180105450492389471091393669242175492),(2,101167217844357),(3,1148550409084133545),(4,1823994134176776196),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,2072663),(21,342311506240749574),(22,17614319630945116237413140402324873222),(23,1416257952659979366083489745467263343189590047),(24,2398328961401165701149),(28,132505782591621),(38,1468220762757849127),(40,9003074083391570092165),(43,113260906135695),(44,9371765736939972976680),(45,311994441502579288907440308268),(47,311994743918519647700338982956),(50,79792683055667943508590596),(52,631423777865825845540898136226),(55,1040432680335081607),(57,262460819450183658961102848004),(60,8523224517305122979973),(71,44863027004546143139845368848773611526),(73,12953551029),(75,257522056352479712537055928326),(76,5963285945831437142467741565132836),(79,9408947493956987895931),(80,6494042135699504857224),(82,140202430685341),(83,1315888263552030488974996477845728690375376900),(88,1040435979809628329),(90,1491011),(94,7084360440965059412075),(97,3578961117264539361297),(98,531483586814353446),(104,101165606961285),(105,6789217066326187851933),(107,4353900032388126728239),(113,572017632124346399),(119,4685981960860659916841),(120,1144007223816470582),(123,67),(127,1134987379305578550),(129,19608465858292478390265315173784240169),(134,9408920465212465315952),(135,15369732244),(136,114362498449541),(137,262472305979671133941301526556),(142,418865005472260125),(144,9298154414233064145051),(145,126458804101254),(152,3578961118364050989073),(163,106114214690949),(164,56631627399206),(165,2576153255908831078222301525065773),(166,9408884439714383716527),(167,1148557009173881015),(180,10773132750418941878276),(181,1008928926910234782),(182,35667481111223211886567503),(187,127558852845737),(188,2150098843603716459575852614696964),(192,810742502202318980),(193,1026915284316102788),(194,1026919682362613892),(195,1026919682631049348),(198,123709756670111),(202,4169432591651031146543),(203,17614360195764928077432756408097587204),(204,73753035317187854990737576),(205,262474118076930293647676858374),(206,1013430876330254481),(207,9298244455434923311200),(213,4612194985665198686249),(215,819750800968704134),(216,1035923583082487942),(217,1035927981128999046),(220,38387453524891685272084527),(226,72544293960510362747117716),(227,77380144655275690485366943),(228,279808000370424893023302664236),(229,572025879938302012),(231,4686036006804967137335),(232,4685765759487887794205),(235,1153027619828392103),(242,66494757456468487667359785),(243,127557309071495),(247,64874877460518),(250,35737819324447),(252,17614319690372888063741565640026431525),(253,102266259734690),(256,563017030409003053),(258,4280113054993776877613),(260,531460494318821429),(263,1153060607929073883),(265,16980115520),(269,139103321989303),(273,292763115588919313),(274,35665377961693286708404262),(283,628928551911504261859626123296),(285,77380661420837475651690679),(286,2072739),(289,132504104542371),(298,4685981958110336851985),(303,277330607695589446404865884176),(306,7423676388583081296061343298338879),(311,68726725247027),(319,14765555869),(320,8117454704923425013893),(321,508963938873499696),(334,270246767524872212),(338,68726725247036),(339,129757741392036),(340,21104029996757999467943174895263260718),(341,127557309071505),(342,846777897163456660),(343,8449455565305607004329),(347,76170591695908748156698772),(349,34088619008038),(353,531455546046717990),(369,8892344059559316725922),(375,9408924951217289207970),(380,810729856341950516),(383,131951395651696),(385,9445881507353221144751),(386,98965240840208),(387,1010196854899879905402200621122),(389,1148557009375502556),(390,101165002113040),(391,15369732277),(393,37783211759812981872238633),(409,262462633392378466706752110620),(410,13758783636),(412,869298643609600157),(413,3578961117264539475999),(415,8892168410377017901201),(416,77078356138405333248000157),(421,307042076882518952194490089516),(424,73751264213560902250143805),(426,8892199938873414262946),(430,37783470270965980770877486),(434,1071946330035503169),(443,572022030170808351),(448,4169450606598088368145),(449,118479379190005248588890142),(450,869299743725289634),(451,869299742987010207),(454,1026921332502495364),(456,4353927054535982620742),(460,562985691106394148),(461,1153054010859307153),(463,563013732343963701),(464,69215615408458877880434741),(465,864796144030818462),(466,1108013067185733795),(471,16980017204),(477,9445881521099197178046),(478,1148557008301383839),(479,4169450606599229218833),(480,1153045214564843677),(481,463901001410486280),(489,80273342496835),(490,108314177609890),(491,287233524986002377671017046054),(493,869287647754838127),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(505,1044961022799421573),(509,131404525756518),(510,54407417838835190180053057),(511,1468220762757849094),(512,1468229558850871302),(517,126457663250566),(520,4612235521360380043309),(521,89618586804285),(528,15053020595190753755202),(530,923326993851793540),(532,10939277369),(533,932334193106534532),(535,269902968640626434001976442908),(536,986377388634980484),(537,69826371084375),(538,119860593524899),(539,507587455961990950708201242668),(541,37783433390990833404936269),(543,2150173131189928875084353894891550),(550,134154513129620),(551,572017630178115639),(554,572008833481105439),(555,89619056476190),(557,1468229559052197894),(558,563013732343971899),(574,131948576833616),(575,309519165997544756919495245870),(583,4612194985665198825513),(586,1153054010859290829),(595,4612194982366663966756),(596,262470492332655769768214151186),(601,995409880147230856),(604,14765555860),(607,100066162598022),(608,138005085651092),(610,315810119811327938250003825846828365520956),(618,594522434175492151),(619,1144052860663341242),(622,123709958095053),(623,12953493637),(624,4612235521361185349677),(632,38387896309805347112812623),(651,139648580722783),(652,17047142519),(653,109408320004134),(662,139098019905668),(663,144295676237479092629783422816950273032236),(673,1071984270166769830),(692,15436906723),(694,302093037177446991626880040997),(700,1135039063399309484),(702,70124486754712069675851909),(705,4169450606598088564753),(706,15369633961),(712,21103888019882008050265285892384268306),(721,11274821689),(723,495452590638030889),(730,34155954685620428516671524),(746,30527775274229687845625876),(754,1085494518890414276),(763,13429734148748914294828),(768,623994324093648022934819766405),(770,1044962121035686024),(776,1135039063399170220),(777,1135037413527748780),(780,932341890560434312),(787,13503584177088541343790),(788,13503584176538181550126),(791,74357830281905344559308966),(794,1035953271506542656),(799,1144046262788087982),(802,4686036006805369921598),(810,77078097884012491241300130),(813,9932873797),(814,65894242622850079749456006),(822,69826371108926),(823,69825297276990),(824,69825297104947),(826,1148541614803255489),(836,1080989267780247616),(873,140752589652175),(886,77078319244940828349309135),(897,1134987379641188476),(909,572008834085093431),(910,9445881522749001294014),(914,1153061708313116862),(915,1148557009375518910),(930,38387748456597691010768937),(933,42540285907390561996526975170991505576),(934,1751958533056086060),(935,1842008532686258180),(936,75566866777478066511241399),(938,1148557008569901229),(939,3350793),(940,3318031),(941,4169401045559898611741),(942,123151745204254),(945,1148557009308385505),(946,2576128490155799620174094575067180),(947,3252519),(948,1769972931565568044),(949,14352044320389790793794),(950,1783483730447679532),(951,8117513257767505510534),(952,1819512527466643500),(953,1842030525603495980),(954,35062833733974056664997893),(955,171521921191184706449604140852567163109406),(956,108313439338637),(957,563013732344012859),(959,62129588150313),(962,1148550411231920335),(963,3318085),(966,3318087),(968,4058770141607484596265),(969,14942340130748496445506),(970,12148088989),(971,3318097),(972,9408924972110828724393),(973,80273342496875),(976,756685010740740136),(978,1026900988382969956),(980,391843957598109715),(981,864771401797632064),(983,2271899778577775274351287710793772),(986,74357498236005667501957255),(987,1134987379439861884),(990,1143994578694602878),(991,1080944183911415920),(992,80273342496854),(995,657604719426961424),(1000,3726535067654991265837),(1001,15369732306),(1018,819735405523927094),(1023,1135008823070654518),(1033,571992890360979485),(1034,711649014467035166),(1040,1148550411634393254),(1048,3210026233591258038303),(1050,3984965149812410720297),(1052,101167217836179),(1053,1035908187637710950),(1055,1008886589873487968),(1056,572025878662783005),(1060,990891434696556676),(1064,6789217068525882196125),(1067,4612208468423514431524),(1072,16980517089),(1078,810728206269186100),(1084,1134976932871233628),(1102,572022028224618549),(1103,32644834507256671550906388),(1109,572022030170824763),(1114,105565398270016),(1125,69218235035286125534937148),(1127,139103322128580),(1131,31435797858561011640344617),(1133,132506655137927),(1134,1139534411655708806),(1135,140204713017569),(1136,1134992872366907445),(1137,101167217918116),(1138,157908631861047200754963323571790759903236),(1139,563012082607079492),(1140,157908631861047200754963323571792169304070),(1145,309520677413159271627007434802),(1152,2398328955903137808413),(1158,292188911736049735178127859750),(1162,869298094323564692),(1175,2398346976349900767263),(1176,2398346976349900759069),(1177,15033876534),(1178,828761848849604741),(1179,572025880072405054),(1180,572025878461472799),(1181,1148524020670759074),(1182,108313439240333),(1183,1031430429688086685),(1184,35667149065308140525248550),(1185,572025878662799391),(1186,1071984270166614182),(1187,98967322140813),(1188,1153061708313116883),(1189,66498963570875804693971084),(1191,8302039248048467902494),(1193,1107989974287311011),(1194,1153061709319864540),(1195,572025879938170940),(1196,8859074590),(1197,134154512662661),(1198,14094344325),(1199,8892344050210917433480),(1200,101716972797992),(1201,9408979022452780179644),(1204,1153054010859307228),(1205,9408979022454189686972),(1207,1148541614937571521),(1208,9408979012007419617453),(1209,508967237945262128),(1210,1049444273005002792),(1211,9003074083391570215081),(1212,101709120978984),(1213,30240126828564),(1214,572025880072536158),(1217,14765670581),(1218,15436726471),(1219,572024229194113079),(1220,833201669352587296),(1222,1035953273654026336),(1223,69827377872958),(1224,9999646748),(1225,869296994543542434),(1226,833252796777431070),(1227,14765629588),(1229,140753663434972),(1230,15099961385),(1232,101709120962600),(1233,139647976980532),(1234,69827176415294),(1235,131951395471412),(1236,572019281995890736),(1237,262470492037476332793191841836),(1238,1139511872942481555),(1239,1098981675520925843),(1240,631407152995754114171500994708),(1241,9445881489759491457183),(1242,132506520920200),(1243,140754468380829),(1245,101710597357608),(1247,101708449873960),(1249,105015844151461),(1250,2066274051777483743252),(1251,1148522920622260386),(1252,4280113056093489889316),(1253,127555698237603),(1257,1153061707440586911),(1259,9371806280889343991966),(1260,572025879736934462),(1262,1153045213625245893),(1263,38387748713329811161628742),(1264,563007134804615245),(1265,631425591586592153365460287678),(1266,32989040254996),(1267,1085494518889906311),(1269,139646836129846),(1271,4612235521359775965213),(1272,126459138875433),(1273,74357940935342691024781490),(1274,13758603412),(1275,4353710857011702718502),(1276,3579091739247529664529),(1277,995364245313847356),(1278,4685765759488022167590),(1279,127558718603428),(1280,13540387581146570522690),(1281,2271904730338006202848682145497134),(1283,571992890830938160),(1284,4685909879623967440927),(1285,9445881522749001547998),(1286,9445881521098123124919),(1287,623995533130310267332200071364),(1288,4058752127206894788649),(1289,1139514621721690274),(1290,4612235521360111607837),(1291,4279914871868275204132),(1292,309520072839564499570345345060),(1293,9335151507164830122189),(1295,4353724369459785146406),(1296,31435797804513967284232230),(1298,69827377856604),(1299,6088096644444063178802),(1300,8855464076159572877366),(1301,633901471333153050184327495884),(1302,391847256200241205),(1303,1148555905367113890),(1304,1135032458007085123),(1305,633901471333153050184327233708),(1306,4612235521359776161861),(1308,572024228724351007),(1309,633898146381262180341043962025),(1310,4538421492678432038932),(1311,309520072839564499570345607236),(1312,77378373754333815486300305),(1313,851279847053607069),(1315,4169419059958408093734),(1316,9002839869819446468756),(1319,77078245480485829578571935),(1320,9408947493956786569375),(1321,3210026233591257939999),(1322,9445881522749001547966),(1324,1044961022799282309),(1325,1022418282630906004),(1326,1026894391178723358),(1327,563017031214735452),(1328,990895282786115731),(1329,563013731270230067),(1330,37783211921946417150992404),(1331,140200685887542),(1332,936835043887792261),(1333,16980263069),(1334,8117553784115361456276),(1335,4353724365611360108575),(1336,563017031214342189),(1337,9298023808193998979227),(1338,12349415572),(1340,7084252354570109820981),(1341,869298644079460514),(1342,9002961468658854166676),(1343,5111771392894879038909064716451988),(1344,9003056068993060806820),(1346,65894242622850078675615876),(1347,572025877991792671),(1349,132506520920197),(1350,9445818464106941358256),(1351,125355601207437),(1352,77380661164111953577394321),(1353,108314177585284),(1354,1148531716178305178),(1355,572024230469492830),(1356,631419243840446821342454792354),(1357,633897844481704544926036197520),(1358,631417429234200764237563052180),(1361,1153054010859184287),(1362,120956212289669),(1363,8117414164280978415764),(1364,314470321470415540720478142508),(1366,463926291520200745),(1367,463901551636160553),(1368,1098979476296319109),(1369,572025877991710751),(1371,140752589652173),(1372,140754468741325),(1374,1153054010859307215),(1375,609136019573626447386241278120),(1376,12349317253),(1377,563017031214735420),(1378,563017030878896181),(1379,13154549853),(1380,1139511872942538909),(1382,77380144655277889710121122),(1383,3726494533608875991045),(1384,69827377725500),(1385,121504558719036),(1387,69827377741886),(1388,572025877991768095),(1389,9408708773487305965734),(1390,9298023808193663434908),(1391,277331515939669825596911108140),(1392,12215107717),(1394,12349145221),(1395,131956697014313),(1396,14094467253),(1397,572025879736934494),(1398,64875347238965),(1400,633901773896676373164203974876),(1401,1085495069048594558),(1402,9408911461862038347942),(1403,9297825614070897098804),(1405,9003096605238333579460),(1406,990886487297138836),(1407,8523251547150365376687),(1408,77077322904563873509294228),(1409,626467786025566774630070681732),(1410,1080943079768596521),(1411,105565330546729),(1412,463926292795170823),(1413,8117414159882394960005),(1414,4353895502947090317353),(1415,8781650092015765151889),(1416,8892402622299001897102),(1418,1085494518890414216),(1421,609136019573626447386241253544),(1422,12349513891),(1423,1026940575633997924),(1424,9003096603039176081613),(1425,140752589652063),(1426,1139516821281816738),(1427,12349243525),(1428,1507461),(1429,292763116058705949),(1430,1098993767732551813),(1431,8855301925678172479529),(1433,9297978754048064987190),(1434,99517816094854),(1435,77078356151936474907369655),(1436,37783101282014371540017193),(1437,4353724366161250238495),(1438,8560329705973257527462),(1440,77380144857964065217847501),(1441,1148541615004549255),(1442,1153061709319733421),(1444,125908712800453),(1446,132506252222621),(1447,572004985123282975),(1449,4169450606598088564777),(1450,4685765761687112384543),(1452,92368977051688),(1453,132506252263593),(1454,100067638255673),(1455,1144039660952993897),(1456,122407650373614628820762655),(1457,8855473082259450224692),(1459,4353724366161250263071),(1460,594266229335711037870634868767),(1461,4169256928722756567057),(1462,292766964819157021),(1463,1044935729736646788),(1464,73751264213560905203613829),(1465,13503584176538181550119),(1466,1080989266974941236),(1467,1144046262049292393),(1468,1080989267109158966),(1469,1135039062794535017),(1470,131956832239721),(1471,810733703222796349),(1472,16913301621),(1473,14315123789751604518916),(1474,950367834143244420),(1475,101167217647749),(1478,391848905400557599),(1479,100616589312040),(1480,100617394618420),(1481,2398328961401501245469),(1483,8412544059460740776068),(1484,3726512549656854413353),(1487,1491063),(1489,9002857885867424759941),(1490,213310356627460),(1491,564567155771016743521914953876),(1492,4612172464368527310884),(1495,4612208498113482891300),(1496,9445881522749001416894),(1497,123154161467422),(1498,12953493673),(1499,463926292258414633),(1500,4169256927623245013024),(1501,1085473625552068770),(1502,16912449633),(1503,15301640289),(1506,9408924972108614082722),(1507,3837386691973973729321),(1508,35667149065325183895003177),(1509,936862535100989575),(1510,1098999269451800733),(1511,981897982156210240),(1512,4353683833214512472071),(1513,1144034165945630846),(1514,4706083596713820645676997105918097),(1515,62129588469840),(1516,7268845916443374665860),(1518,4169459613797343305769),(1519,138546250604604),(1520,572025879736918076),(1521,68727262240860),(1522,563013731270230075),(1523,35667481111223211684913193),(1524,572024230804594735),(1525,9408979022453853921468),(1526,4686004451917607395366),(1529,522476387627212836),(1530,508963937866604583),(1531,563013731270271035),(1532,463901551636135974),(1533,4280131070491999150116),(1534,572022031244599355),(1535,77380661380308928101482672),(1536,4280131071041889673284),(1537,828755244195700789),(1538,4280113054993441464356),(1540,69826908086366),(1541,572022031244877918),(1542,69825297129531),(1544,4686035980413735206944),(1545,4612172464368527114300),(1547,12349243527),(1548,123709689569415),(1549,114362498031749),(1550,77078245444448234050519202),(1554,76171329655755785660235924),(1555,77380661380295180246335647),(1556,2576128491667288936085707345477676),(1558,277332120402588641210264829996),(1559,138549136490620),(1560,9408947495606859612326),(1561,14905446628855839596585),(1562,4685765759487485222944),(1565,1148557009375109293),(1566,119860593524822),(1567,4161200181),(1568,9408947493957323702462),(1569,563013732343971891),(1570,9297987762902157787260),(1571,4169459613798484017169),(1573,122408425186410819356295234),(1574,572024230267830327),(1575,4612194982366664065072),(1576,77077323039681759478710324),(1578,9261364504478491115668),(1579,1080983771162443888),(1580,1026913079789002789),(1581,563013732344234075),(1582,1044949476047986823),(1583,4169256928723025199145),(1584,127557309087877),(1586,1098993770954137747),(1587,31435871591491361634066468),(1588,8818075149170713075750),(1589,1153061709319905485),(1594,1008926177124515936),(1595,4353895502947090317319),(1597,936845489248256133),(1598,9408947495606859612358),(1599,563009333223759925),(1600,119859250970779),(1601,108313439436965),(1602,140752589668559),(1603,140752589545631),(1604,262474421489161483201370275844),(1605,12349513861),(1606,11274756136),(1607,85765531090972),(1608,92369648123944),(1609,139103322013844),(1612,37783101295547711215902773),(1613,4612194982366663966780),(1616,11275083816),(1617,15033761832),(1618,8744279165676485886020),(1619,131956697530473),(1620,9408979015304142626978),(1622,4685936896273862271023),(1623,4169450606599229276177),(1624,950348591616041092),(1625,3726494533608876089364),(1628,981897982156128310),(1629,572019282331623472),(1630,846777897163571348),(1631,604187585659801015770146046120),(1632,572025878461734974),(1633,14905446628856175190060),(1634,140204712665245),(1635,1135026966690889852),(1636,6087988553658181394524),(1637,134155788320978),(1638,2150190453584401461496005454520324),(1639,1153060608667295932),(1640,9445818463006959730857),(1641,4280153591239049781284),(1642,140753663434974),(1643,12953395348),(1644,4612194980714980483113),(1645,292764215905869853),(1646,37783211800347027987382308),(1649,4612194960923569881133),(1650,9445881516150320775343),(1651,1135030815786934396),(1652,4611978786491785977888),(1653,1108018014988288207),(1654,1148545463832297679),(1655,77078097838972647616594086),(1656,134155183751315),(1657,14765236357),(1658,62129655554115),(1659,123709958094993),(1660,125906363785349),(1664,77380661420846272550281435),(1665,123709958094929),(1666,4685765759487552249873),(1667,1482921),(1668,120957151994004),(1669,9445881516150522241214),(1670,1802373),(1671,35061247097784547854753812),(1674,15369650324),(1675,70126147096801536703266948),(1676,8449347457470113415228),(1677,3578961118364319547421),(1681,120960239321221),(1682,594544975573147703),(1683,139103322128532),(1684,2398355983548215984145),(1685,572025878461554743),(1686,2398346976349430980625),(1687,1040445876421034153),(1688,123708817047700),(1689,1080994217999245484),(1690,3578961115065449054239),(1691,309522188570411273565680205885),(1692,100617462030469),(1694,1099008066954502370),(1695,4611978785392207241236),(1696,567035779970073751706629742642),(1697,990907379897245829),(1698,1157565304919687264),(1699,1085495067438252168),(1700,1139534415682830529),(1703,1044962120297414791),(1705,9408924972108949561510),(1706,123709823770783),(1707,1876115),(1708,1153061706366836926),(1710,1153061707440586959),(1711,4612100380382988746797),(1714,1085495068646211720),(1716,9408708777335999340706),(1717,15101173908),(1718,15101173893),(1719,132506252247209),(1720,8523251547150365376678),(1722,981897982156111924),(1723,9408978994412817555618),(1724,81917643251765),(1725,981897982156013608),(1726,7047093121059058548765),(1727,631425893485965129097560735903),(1728,563017029805056045),(1729,56628540252201),(1730,4685936901221731721257),(1731,1031425481885761669),(1733,59243416400319521383055493),(1734,463904850171043881),(1735,990892534409740436),(1736,1040437629278322857),(1737,12349235336),(1738,4538421492678432038948),(1740,4611978786491785797661),(1741,5192928284126082183797983338430668),(1742,15100870713),(1743,6198808639032118452264),(1744,4685864843627693793311),(1745,37783211921946417150992420),(1746,1099008066820260004),(1750,139099093852317),(1753,4612109407376003186714),(1755,1157565307067269232),(1757,4686022498755535159343),(1758,8302039248048468779060),(1760,498194489141433155398324351000794326597688),(1761,38387896309778955612127279),(1762,4685981960860726591535),(1763,5152341178370962201361576002699430),(1764,1013422629388877957),(1767,10671390774),(1768,38387896309805347112812591),(1769,98966717890612),(1774,1044961570541600902),(1775,139648648118398),(1776,109412279795844),(1778,2576145827664243249198766473297964),(1779,936862535101046920),(1780,140753663434921),(1782,1153061707440685215),(1783,8117553768172308562060),(1787,105563787657280),(1794,157908631861047200754963323570142096556038),(1795,132506654990502),(1797,851279296895164548),(1799,11274756149),(1800,68727664771132),(1801,1144046258022760553),(1802,1080989269927731296),(1803,631419546256306113692793381026),(1804,1080962877890568244),(1805,127556302217379),(1806,1080990365681262694),(1812,77380144848956864553672879),(1814,633901773896676373164203933905),(1816,69827377872990),(1817,69823350890549),(1818,572013781887410217),(1819,127557308047429),(1824,127557309087879),(1825,9408879922918536241297),(1827,1139543209829392546),(1828,1148541615004590215),(1829,38387564205356125449019433),(1830,62568626536596447358476422),(1831,9408852910117267865652),(1832,66498188942740944655122576),(1834,131952670482535),(1835,1080987067146379360),(1838,1144040764491153513),(1839,126459139350633),(1840,1080989265364328476),(1841,131956697489513),(1842,1080990366486569012),(1845,633901773675297423283573186764),(1849,981897981686448192),(1851,9445881522746383933623),(1853,120959433744517),(1856,3984951614273510252564),(1857,544759511011577728340604371077),(1859,15504023716),(1860,8228180198764080906376),(1863,14905446626656480772125),(1864,4279914873517609754644),(1865,1044961022732017800),(1866,125908243038405),(1867,123160269267102),(1869,936857034120347781),(1870,122406174444905658178387972),(1871,123155302629472),(1873,4686004451917607395378),(1875,262463237855265752723526688774),(1876,3726512549656988655657),(1881,4353895502947090341929),(1882,531481384569970729),(1884,9445818439365111021737),(1886,9224480056517353636003),(1887,92362802389045),(1891,7268503610982702424105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150625c84e50549 0x33642f4882f01b6 0x1e9442d87a10826 0x170c2e385cb081e) (w 0x1ef436585a10b52 0x210c010885f06ca 0x55c0a9884f07f6 0x5400780190f56)) (q (w 0x20ac2e887be86cb 0xe843d281611586 0x21b4150829d0cee 0x3c00c80bf01b6) (w 0x139c42343fb802a 0x166c3d487851912 0x1a3434981911d7a 0x1ad41c689830fea))) (q (q (w 0x1e840b18161105e 0x2b0c2bb87bf0ba2 0x1e941f283e90aca 0x1114272810f0972) (w 0x3c00c86f70df2 0x154e2d58855002a 0xb9c3d08b0d0fe9 0x5440aa88e305e6)) (q (w 0x6400a83650d72 0x196c1524563801e 0x174442d85e91932 0x34643d28b991056) (w 0x154c33b856310da 0x5442d5841307f6 0x217c34f83650d72 0x3c00c87ab0042)))) (q (q (q (w 0x2e644364553802a 0x1e8437c86770ac6 0x377425c808109ca 0x5444ff87a50826) (w 0xd943d5859302ae 0x54010885f0d3e 0x4aa2c5c00f0032 0x1fa4423859b8a02)) (q (w 0x1f1c49e813f028a 0x77412082790772 0xd645cc882b0102 0x54c0f5856310da) (w 0x17a43df841303ee 0x1eac2c583e51802 0xd942c98e5f0d3e 0x27fc3d2802110be))) (q (q (w 0x3c00c815702a2 0xbb44e54359802a 0x584143882b0fea 0x158e00a800f0032) (w 0x1e143a78307108d 0x2c240b18bb7051e 0x1a4c3d087f51d7a 0x260c17982e70d1a)) (q (w 0x158c41788e30d6a 0xd6433b86f909ca 0x15dc2f485f30f7e 0x162c1f283e91802) (w 0x104c3d28e5f0aca 0x55c0a8815513fe 0xd942c98855107a 0x1eac010885f0d3e))))) (q (q (q (q (w 0x154c00a800f0032 0xa842b1829c851f 0x36c4ff886d0f4a 0x154c14780bf0826) (w 0x217c34f815702a2 0x3c00c87ab0042 0xe34417428f802a 0x38d455687f5060f)) (q (w 0x2b0c3df85d10f42 0x346425c87a507ca 0x104c4ab83fb09ca 0x1b5c214869f02a2) (w 0x6400a802110be 0x25c1834359801e 0x1e8471a8b090fea 0x1bdc4ab84450f4a))) (q (q (w 0x1b5c34f85931cbe 0x54010885f0826 0x104c262800f0032 0x55c0a9815113fe) (w 0x6400a802110be 0x218c1ac8429001e 0xd943d58429051e 0xa3e0078019002a)) (q (w 0xc1e1f285710a81 0x55c0a885ab13fd 0x3c14787c086b3 0x10fa147c0150032) (w 0x11844d543fb8c42 0x10a626a83b28827 0xd662c983591cbd 0x55c0a885cd13fd)))) (q (q (q (w 0x1356197801c898b 0x263c1ed8d8d0f41 0xa3c00a800f0032 0x13f4242843487b7) (w 0x15062ad855f09e6 0x10d42a9c4fd156d 0x1cd42a085350a62 0x13f439e899a8ac7)) (q (w 0x2bac21a87bf0ae3 0x6428785330a6e 0x162e1478015001e 0x29c421d84330a5d) (w 0x1cf442d861715d6 0x2024656858b0a82 0x218c55986d707b6 0x132442383590ac6))) (q (q (w 0xb4c11e885f1086 0xa3c42a883d0d46 0xd7c56c881487b7 0x299c43189531b9e) (w 0xbac421802110be 0x6400a87f5051e 0x35426a452f801e 0xf9422184bd012e)) (q (w 0x58455685751612 0x217c35187a11c1e 0x6400783590042 0x115a04bc565002a) (w 0x90c42d8aeb0a52 0x19fc010885f012e 0x3c421852f0d1a 0x25e1478a6710c6)))))) (q (q (q (q (q (w 0xfbc66585790b1d 0x1a3404b884b098a 0x5440f5852f0cfe 0x25e421802102ae) (w 0xc4456943db87b6 0x115e1788b1c8887 0x14be41784d5851e 0x20bc14782f111c5)) (q (w 0x5560aa815107b6 0x302a1edc4c91085 0x644508859908c2 0xafa230c6210d72) (w 0x216c3d2816d1a4a 0x20ac70d82430b9e 0x25c14382d308c2 0x1ae414781550a5e))) (q (q (w 0x5400c800f06b2 0x25c2b187bc812f 0x3c14783db108e 0x2a0204bc0150032) (w 0x1624308815702a2 0x5560ab815103d6 0x1362cc804d0b2d 0x2ea41f284e504fd)) (q (w 0x1e842df8161106a 0xa3c04b884f1b22 0x5400781f703d6 0x2ce20b6c5e90032) (w 0x139c62d41f79c1e 0xd6628084b88487 0x5562d581551cc5 0x20ea230c4f30ab5)))) (q (q (q (w 0x5400c800f012e 0x19fc6e383a48a5f 0x16ac2d98155109e 0x7c40ab81530c86) (w 0x179c3588da482ab 0x54456186f71096 0x135443686a302ae 0x8442f88630dae)) (q (w 0x7c600a8019001e 0x213c0b68e871095 0x7c419787e902a2 0x8442f84d510da) (w 0x5b60078019002a 0x30a45f48d0312e5 0x185c575843b0a1e 0xc6c3f4850102da))) (q (q (w 0x5540f8832d065e 0x215441e88630dae 0x21b435183db108e 0x8442f86bb09aa) (w 0x55600a8019001e 0x5b627e84f30869 0x7c61ed8563108d 0x3c3e08155051e)) (q (w 0x1c6a0aac0150032 0x1b5c52f43a585ae 0xcbc51e83a087b7 0x345405f80d5003a) (w 0x2fc56343a18d4e 0x5847408ba909ab 0x16fc1d087a50bd2 0x26740aa83e107ba))))) (q (q (q (q (w 0xe8401087b68743 0x10c4212842b187a 0x132463a43a182aa 0x10ac2188c3d0742) (w 0x283a1d0c155084a 0xf8c35885cf0042 0xcb40b28d948a83 0x7222b1c6a914e2)) (q (w 0x19240b286d909de 0x334c1cf8ac3054a 0x15e619785e90d52 0x7423d85cb1076) (w 0x20413f84170836 0x12dc35687b70b72 0xf4c32185410f4a 0x30f41f083df07ba))) (q (q (w 0x554212842b0862 0x2f3a2a0c3a10f42 0x1edc2f48c7f19ae 0x1ac435684b50f4a) (w 0x554212842b0862 0x150427283a10f42 0x8406a850c896b 0x10942158431187a)) (q (w 0x1e922c5c54102aa 0x11ec2d585cf0af2 0x7404084170836 0x162c46785010f6e) (w 0xf7c1ee83d3097a 0x15041d087a107c2 0x106a1e9c155096a 0xf4c41d85cb0102)))) (q (q (q (w 0x1e840aa83df07ba 0xf7457443a18742 0xe84436815507c2 0xf4e308858e8743) (w 0x30a225ac215154d 0x16744ec843b0452 0xcc46e889aa8a83 0x15e627784eb063a)) (q (w 0x1062107c72d041d 0x8642258181006a 0x38c220cca0f0b0e 0xeda141c2830c3a) (w 0x36425e458b9986 0x13c42bc8ac28b3b 0x15e62f486d7144a 0x16b607680e70f81))) (q (q (w 0x16b22e2c0db1979 0xb7444485a302e6 0xb3447182d71142 0x228416e88890522) (w 0x14046f645db85ae 0x298c5cc45df8e62 0x95c09c83b88bc3 0x123424b8bd28bc7)) (q (w 0x10e0218e7a8bf3 0x17ee68a83ef1a2d 0x33722dac2590b69 0xd407d45fd8d4e) (w 0x2eba303cddf01b2 0xa1c2fe46098d4e 0x13946d145fd9162 0x182e35181590086))))))) (q (q (q (q (q (q (w 0x42307ca171131 0x24b2284c50909f6 0x3192312c92b094e 0x13f424a463b8d6a) (w 0x2e605c87bc892b 0x18f605980b70249 0x18ea08ac4d90229 0x17c415244d9895a)) (q (w 0xa1c1cc463b8662 0x192e2808afc8c83 0x97449583d51add 0x1f8c45888630772) (w 0xa744d143d581e2 0x8da32bc159017e 0xae4010892d0652 0x181c179860e846f))) (q (q (w 0x132448383d5046e 0x24b4194869f02b2 0x24aa11bc8f90042 0x1ef21eac87f1772) (w 0x2a2c4da860f80da 0x1f405546679aae 0xee412082570fc6 0x21fc24c8667151e)) (q (w 0x132448343d587aa 0x24b419483d50ccf 0x85c3bc43d58042 0x190632088988cd7) (w 0x8de47c823707a9 0x212425d86b10309 0xf562808666830b 0x218c0c2869191f2)))) (q (q (q (w 0x19c3de84ad01aa 0x183a0c2c07b006a 0x95c0e08b5f1aae 0x1f8c040806110fe) (w 0x6160ac8035030a 0x1e5454985fd1131 0x84496886304fe 0x183e17986408bfb)) (q (w 0x23e40ac86910bf9 0x924039829c8bfb 0xee4144828b04a6 0x5cc44c83230732) (w 0x56449285fd003e 0x201447c8021125a 0x3a4c5ea4073846e 0x7540e181cd05e6))) (q (q (w 0x1f8c26480fb120e 0x61406a88f900e6 0x192a039c237100a 0x13244838501096a) (w 0x2014039818581aa 0x23e2039c8f9046e 0xec0464185830a 0x25405480a3041a)) (q (w 0x13f42798bd30bf2 0x8dc0218dde846f 0x1f8c413890700fa 0x201409f81370286) (w 0x181a0c2c073030a 0x1f8c41380f10c1e 0x564402813f026e 0x1f8a078c021125a))))) (q (q (q (q (w 0x43c5ea88270272 0x70c0e682f31bbe 0x132407d890703aa 0x4aa0e1c0f101aa) (w 0x5c40e6c12714e6 0x840e1803b02e6 0xf5407880d50752 0x181c413403b81e2)) (q (w 0x74c03d87e30272 0x23e403981850076 0x22640b989ea8077 0xec2d182dd05ae) (w 0x1ce01f81468077 0x335c05f897b1345 0x231c0ac807313d6 0x1ddc15f40738076))) (q (q (w 0x61633388f881e3 0xd43de8d570305 0x24c07d8c17042a 0x1cc44c89a305e2) (w 0xe9a0e1c03b118e 0xf1c6ef89eb0572 0xcbc2cd880483a7 0x74c17588b1142e)) (q (w 0x7a40f6820d042a 0x24b434f81590302 0xa6c4a38d9d0042 0x2014197860a83a7) (w 0x24b40e980430a02 0x10e6ce88f90042 0x354402832f0cad 0x6146ce81c30086)))) (q (q (q (w 0x24b401d88c700e6 0x27aa01dc8f90042 0x2014197804393ca 0x24b405f89a301aa) (w 0x346448940738042 0xec4f582871732 0x24b434f8d9d10fe 0x244c0b086248387)) (q (w 0x12e40878e1307ca 0x8443f8501169a 0x201419781c283a7 0x1cc010892d03a6) (w 0x238c60b80b88387 0x1cc0e1889905e2 0x24c440240738076 0x212415a85010622))) (q (q (w 0x1ad401d8863166a 0x2e66ef882713d6 0x2a436982690e7d 0x11440448bd3091a) (w 0x260c25c84ab1296 0x2014280834f1486 0x231c431831116da 0xa1441841c3904e)) (q (w 0x13c02a81c3056a 0x27ac41380b90026 0x231c6ce803b1bbe 0x2e635a802100e6) (w 0x34620e1c3291a59 0x24b4191869f0076 0x231c05c88990042 0x196c46b41d380e6)))))) (q (q (q (q (q (w 0x74c4898b5f0bc2 0x21fc05c88990646 0x231c496869f1b3a 0x10a05cc02100e6) (w 0x2e405f89a30646 0x844968073118e 0xfc42ce404391f2 0x2e606a880480e7)) (q (w 0x34da0e9c4fb0975 0xfdc6c541d58ce6 0x92606a8358846f 0x12ea134c5010ab1) (w 0xa2635a84ad019e 0x3ec25d80371709 0xa2e2808249182e 0x2ffa1acc1391a51))) (q (q (w 0x10b428643998e62 0xfd469843a78846 0x125c2468d7487ab 0x114654d872087eb) (w 0x1dc2448de714d1 0x12d612b81be892f 0x1572077c5e901dd 0x35642af459b95a6)) (q (w 0xf261aa83c88b3b 0x13f42fcc5351ae9 0x35472845fd89a6 0x181e19c82490a02) (w 0x1fb2305c3ef0491 0x1324445460f8386 0x17fe2ff8afa8c4b 0x283a320c4851ae9)))) (q (q (q (w 0x2dd41f786b10ace 0x1214312464b8b56 0x195e44484491aea 0x222432b84f30c49) (w 0x195e5bf8b6c8c4b 0x313232dc4c91111 0x160c3e5466786d6 0x159447345838936)) (q (w 0x1aa612e8d048d23 0x27e236fc3af112d 0x194438546e58902 0x147407146518e1e) (w 0x1ba603b8cb081c7 0x2032132c2650e31 0x39244b746f59566 0x189425946fb8cea))) (q (q (w 0x225c55988990df6 0x203402e8889075e 0x222c5c888811ba6 0x2c17a806b0cb6) (w 0x157c312855a8df7 0x133c05784a88dfb 0x12a606c8b2c815f 0x1fb207ac0f51549)) (q (w 0x1cd437e46578cae 0x1c1e27e8d748dff 0x72a384c4fb1bdd 0x1cac63541cb8d3e) (w 0x1c1e27987068e17 0x30c2386c36b0261 0xc4a388c6830cfe 0x1c6635384e10cee))))) (q (q (q (q (w 0xf9a121c6a50485 0x67c4944025804a 0x24143058802833f 0x331a305c0211222) (w 0x22ba38dcd550a66 0x5844188897071a 0xfe45ad887d0b46 0x19bc3398577098e)) (q (w 0x15ac35d8a390ce2 0x15642878d0d0d42 0x8441283710932 0xfa46db892d0e36) (w 0x9fc4cd855907ca 0x241440184990a02 0x15de30580211252 0x2bdc457856b0719))) (q (q (w 0xe3606d829b06d2 0x22bc3ff82911745 0xedc1888369071a 0x9642d186b51772) (w 0xe36010892910fa 0x182e36784070f69 0xac2257c4af13e5 0x6a163c291058e)) (q (w 0x1684237863f1642 0x1a7451786eb167a 0x1b3c2b382910176 0x7b40f980190d66) (w 0x7cc05982c683e7 0x1b3c05d869d0612 0x7ce35982910ace 0x162410e80cf0569)))) (q (q (q (w 0x159c0d481fb02f6 0x7cc00c86b30522 0x162410e82b4819f 0x6a0d4c6b302f6) (w 0x1dba163ca1b0dc6 0x2ec34e82c709ae 0x2cc0d481fb029a 0x33c59e85a108de)) (q (w 0x1b3c009801903e6 0x4e35982910ace 0x54c0d683f307bd 0x159c36785a10b3e) (w 0x131442d40b38026 0x29641ee40bb82aa 0xe843df40cf8b1a 0x1acc067817f029b))) (q (q (w 0x2ec00985670c16 0x161c3298414819f 0x182c1f983ef07be 0x159c05d80b3019e) (w 0x216a009c0130d66 0x141c38740b382aa 0x3b467c814c819f 0x4e07380130b82)) (q (w 0x32e06580dd0299 0xf1a0aacb05165d 0x33ba0d4c2eb071e 0x6b60d686cf0812) (w 0x191c23284cd1405 0xecc4d28717044e 0x11143778bdf0d6e 0xc8c4ab86d7158a)))))))) (q (q (q (q (q (q (q (w 0x36421541f38d3e 0x13f46bd42c78192 0x1324438430989e6 0x102612b81c287e7) (w 0x13161f48493083d 0x280226bc67713f9 0x2b4437b8dc1088a 0x133436b86b70d3e)) (q (w 0x119434f86d70df2 0xe822c4c98f15ae 0x1acc0bf82b1052a 0x7c449d458d855a) (w 0xecc10186f683e3 0x8b44be4203864e 0x2bcc059460b9982 0x194e72a8e1c8c7f))) (q (q (w 0xc0a337c72f1ced 0x1ad44d743038e6a 0x83e298820e8ce3 0x37a234ec6ab1435) (w 0x173c0bb46ab8e7a 0x146359805082ef 0xe7a11dc6e70475 0x1ab4067439f8d4e)) (q (w 0x1b3e1688744819f 0x1752371c6c917a1 0x1b3403445d585b6 0xd2e2eb834a80d3) (w 0x8da189c6a70625 0x19a40ea423781be 0xb6e16d871883ab 0x312375c5d91859)))) (q (q (q (w 0x1cf40e340c58d72 0xf5e2d883d6838f 0x3aa20fbc1b503ed 0x1a9c6d1471985a2) (w 0x1c3616a870c8e37 0x17820ccc6b10331 0x1b1c63b45e18d4a 0x7ce16e81f28e73)) (q (w 0x15e2020c0411d05 0xb4400145798b72 0x82636482088007 0x29a017cbf3005d) (w 0x1b0c2c840a78d8a 0x228450388b68b23 0x16fc49446c591f2 0x1cf466a474590fa))) (q (q (w 0x2f62eb80bc8e8f 0x34021f5c3eb0bfd 0x271a2ffc7310dce 0x21f23a4c1f1051e) (w 0xe623a7c9110b7a 0x122c23c4399978a 0x1d7e008814c8ea7 0x28940e583310225)) (q (w 0x1de60f48adc8eef 0x23123bec73113a5 0x2ab447e45778aee 0x133437c478391f6) (w 0xd4c09547958db2 0x8940dd479f8a0a 0xbf417d82be844b 0xbf639b8cce85f7))))) (q (q (q (q (w 0x1b4c2ac848b0e7d 0x3360668cf08e6f 0x23ba3d3c13f1a51 0x8443e47b18042) (w 0x118629984608f6b 0x33ca3ddc9dd1ac9 0xb945b847bf8a02 0x6444a047c58522)) (q (w 0x41c27b84e28f9f 0x12ac27987d2820f 0x9dc17a83ce89c7 0x1c0e03b870289ef) (w 0x1f1407fc0e701fd 0xa142e247dd915e 0xb5c5b688310622 0x30bc41282f30fcf))) (q (q (w 0x2ed446287dd000a 0x1640182f30d6a 0x102a3eec4c91209 0x1a6c55847e98b8e) (w 0x3fc45744a98952 0x322c60b87b681ff 0x25ea3f9c0051072 0xb4c3518a171d4e)) (q (w 0x20263998bfe900f 0x1edc255803f1a29 0x106c2438407198e 0x3a1c6ab8703083e) (w 0x246435883eb07de 0x1d143a7887d0b6e 0xfbc20c403f8b56 0xfae35885671d0e)))) (q (q (q (w 0x23dc61787e71049 0x19ac15a441981fe 0x1543db8b3509b2 0x90424f895f0156) (w 0x1e9c1db83110fc2 0x13241c689051262 0x21f416a841901f2 0x4dc47b80050d6a)) (q (w 0x3fc617882506d2 0x19644af4055822e 0x331c6b28471190e 0x343427e83f11836) (w 0x127c0c68c2f01f2 0x200c1b587a68157 0x34243be8501125a 0x2ac3f0885f0932))) (q (q (w 0xbc446287ff059a 0x2ae06d82f310fa 0x174c0bf860100a1 0x339c20b841f0806) (w 0x13f42798697198e 0x217c68483f112ba 0x3e461780db05e6 0xda44c440ab8156)) (q (w 0x9643ff80ab104a 0x21f417888c51252 0x2d0c39f40f985e6 0x34342ac85611092) (w 0x3e409b88030a02 0xbc4462885f0846 0x260a07cc0ab104a 0x265a20cc4ab09e6)))))) (q (q (q (q (q (w 0x320a300c4fd01b6 0xa2c4718a49000a 0x36c25c86b510be 0x1647b89830d36) (w 0xbc446280db00a9 0x190c2bb466b800a 0xd643f0848d01f2 0x10643008cc70cd6)) (q (w 0xfc43e82cd11ee 0x2ac412836905e6 0x1417888c50ffe 0xb9c0558ae1120a) (w 0x24b2002c905000a 0x8c413e403f9b42 0x12f41fb86130cc6 0xe6c39289490746))) (q (q (w 0xfc39885350c62 0x1542458825118a 0x331c35a80db071a 0xb9c16684190c02) (w 0x209409b82f30ffe 0x200c17888c50156 0xfe48280050a02 0x23da02ac1910575)) (q (w 0x1fcc47b403f807e 0x2414002850101b6 0x12a2002cbbd007e 0x1a0462a403f8d6a) (w 0x3e63428a7c8157 0x1072118c36906b1 0x16bc6004359880a 0x564669438d8d42)))) (q (q (q (w 0x23ba1cdc5e90566 0x12643be44a98026 0x19ae06a80fa8aef 0x8162fa82050395) (w 0x1cc424a8e4f0df9 0x222c37f88828d0b 0x193411683b28dff 0x1e746ce860f0906)) (q (w 0x22343b5824b0b0a 0x1b642f485ef06ba 0x221444886f9054a 0x1164125c88b0d3e) (w 0x45c27286250e0e 0x222c37e8731112a 0x183e398896886bb 0x1c0e5ae8d0d1721))) (q (q (w 0x1f2a392c25d0385 0x1c0e381872519ee 0x1d1636b86a509c1 0x36743a7c65b1115) (w 0x153452f477d836a 0x941db83b303aa 0x2dcc31481bf045a 0x1e4c3b587b90f02)) (q (w 0x1df444288910486 0x278422f82590bd2 0x2e920dfc5bb0dbe 0x58c36c81d50ed6) (w 0x16ec5d48a5f054a 0x7e42ba41d58bd2 0xecc33986d9045a 0x117c352845d1586))))) (q (q (q (q (w 0x2d4c4f082590356 0x15620fcc5bb0bd2 0x132c4c889f50bf2 0x11ec0ea84e50226) (w 0x6fc44589e108be 0x1c4c12c81ab16a6 0x17a40fc8b7f0652 0x2244442877d0b76)) (q (w 0x158444541bf8dbe 0x11ec4f089ab09ce 0xf6c5a98dc509ca 0x1d1435b877b09e2) (w 0x6fc44c873f0dae 0x16ec32188851122 0xea42f486a50dde 0x31720dfc2590dbe))) (q (q (w 0x22ac19944cb880e 0x9a2273cbe10af2 0x22442bc87ed0936 0x1aec287888b110a) (w 0x153612d87cb0dbe 0x156444c84e51449 0x7522fcc88b0dfe 0x224428785f90a92)) (q (w 0x278423d85e9110a 0x15262dd86df037e 0x7562dd89e103a9 0x9240ae83e5094d) (w 0x371445587ed0666 0x19d444c8be10af2 0x196c44581d509ca 0x193c22f847b0a92)))) (q (q (q (w 0x221444886bb0356 0x6fc44185e90b76 0x22020eac8890dbe 0x226418881a90582) (w 0x289413782a5036e 0x9042f485bb1752 0x220c44486bb03aa 0x6a63be86df037e)) (q (w 0x19d44b7853107e9 0x22642a684e687eb 0x139432d888b07ea 0x1f2c44486bb0352) (w 0x75412d824704a2 0x221444881bf1106 0xfd43a741a98dbe 0x6a4077889909ca))) (q (q (w 0x1e440d541bf8dbe 0x146c20d41d58bd2 0x27843278305036e 0x297c36c86db0392) (w 0x16ec442809d037e 0x15ac2c981b50ba6 0x5741c683e50c86 0x75435285e919a6)) (q (w 0x48a04ec6df0352 0x1bfc20a841f00a6 0x96c657864f08f6 0xf9444c809d0f96) (w 0xea42e9838d01de 0x16ec32181b50ad6 0x6a42c986df0bd2 0x90c124888a80a7))))))) (q (q (q (q (q (q (w 0x2d4c0ea89e10392 0xf945bf8317064e 0x2214448838d03f2 0x6a42f4877d0b76) (w 0x14e36f80531106 0x9cc19f409d911a 0x108c3188a2a81df 0x6a6352841082bb)) (q (w 0x203203cc17100f1 0x225c44c8a8701d6 0x2ca45c841b7875e 0x6dc44182eb037f) (w 0x1e45c841b79112 0x6dc41785cb1c2e 0xae40da89bf034a 0x196c342888a80f3))) (q (q (w 0x219402988950393 0x35d2029c1b700f2 0x18ac2ff87311682 0x7ec517875083ab) (w 0x161c2298a0e83f3 0xebc35883ef0332 0x90c0ea874e8487 0x1e40db85c319da)) (q (w 0x14e029888d0ace 0xff203cc6870e1d 0x143c134855909ca 0xebc44b869f1982) (w 0x2dfc12541b79112 0x1394383850108b2 0x2e4468686250a8e 0x399444a83af112e)))) (q (q (q (w 0x1a1444c405380a6 0x1efc2728b7f12ae 0x1a7c0298b911a1a 0x14e3a783af112e) (w 0x7566ba870709b9 0x6fc02982eb1105 0x6fe2948aea80a7 0xfaa121c3670e99)) (q (w 0x1ccc27b424b8b86 0xbe606482f884e7 0xdac3a78499036d 0x72444c80531102) (w 0x2acc4a741b79106 0x14c44085711112 0xebc44b873d0dfa 0x1d3c0db81c91132))) (q (q (w 0x367437d82f8836f 0x220416b88830e9e 0x51c6e941c980a6 0x220416b88831b3a) (w 0x72437a874f00a6 0x220444483af112e 0x111c25c42f980a6 0x35d40e487070ac2)) (q (w 0x1cd437f85310a6a 0xb5c44182f91132 0x1d3c2a380531102 0x25bc3698c508393) (w 0x1d3a17cc74f0e6a 0x17a42c143059c9e 0x12ec358888d16ea 0x22541d788970956))))) (q (q (q (q (w 0x1d3c312847b036e 0x111c17c88830c82 0xcfe312874f0972 0x220407486571019) (w 0x225c17c888300a6 0x21b406a8625075e 0x124419f80d90192 0x17f433a42f98e9e)) (q (w 0xcfe3a787350dfa 0x14c44082490cad 0xfa41d788970e9e 0x220c29c8305101a) (w 0xc163a782f9067e 0x38645ba807f1d25 0x1fe0db874f0b56 0x2dfc03f835d0e05))) (q (q (w 0x220c18282690fda 0x225c3a78547067e 0xbe40db8895075e 0xc1629c826880ff) (w 0xcfe1b4813916d5 0xcfc40685390ab1 0x220439287ed0a02 0x225c3a781c900a6)) (q (w 0xbe40db8895075e 0x19d203fc07f0f96 0x1d3c03f888305f2 0x1c1c29a86fe85f3) (w 0x1d3c2a3807f05f2 0x92c04e407f9132 0x12441f48d2f10ca 0x1bbc0db88950e9e)))) (q (q (q (w 0x1d3c6de809d8dbe 0x14c4408ab3101a 0xbe603f86df1112 0x1a3423c8e4d0b51) (w 0x12e425e86250e0e 0x3a406c814707ee 0x2acc40686151ba6 0x1fc029888105f2)) (q (w 0x1d3c44486b10dbe 0xbec19941478ace 0x156423d864f0402 0x17a452f857909ca) (w 0xbe40a3888d17c2 0x220435e88851122 0x1b7c36b81c900a6 0x225403f861f1106))) (q (q (w 0x192a0a3c74f036e 0x6dc0a3809d813a 0x2720a3c6df0dde 0x2760db86df0dde) (w 0x10cc29285f10eed 0x25f40e4c8891852 0x263c21d837506f6 0x22144488147013a)) (q (w 0x151c02988810d7a 0x1a7c0db88950e9e 0x27603f86df0dae 0x151c44288910391) (w 0xdd436b843b0e9e 0x39944be898f06f6 0x6dc5b188950d3e 0x14c44086bd00fe)))))) (q (q (q (q (q (w 0x27636f809d028f 0x1cfc56b850f0df9 0x1bbc04e83a906d6 0x1d3c02988810dbe) (w 0x2760db807f0e26 0x223425c85791321 0x7542ac84e3081a 0x221444884030e0e)) (q (w 0x1fc02988810d7a 0x1d3c04e81b7112a 0x6de03f8ad70a1e 0x100c3838d0d1ba5) (w 0xdf4406809d0e9e 0x1fc0298881036e 0x51c44b40538dbe 0x12a2029c053075e))) (q (q (w 0x30f203fcb9f0d72 0x25dc20d844b08ce 0xfbc35885850b9e 0x51e0c58224813b) (w 0xbba0dbc5351579 0x83c61e41c985e2 0x237c2b086d30896 0x72402941d589fe)) (q (w 0x80619789e48393 0xbac1e78355157d 0x896298896e841f 0x29ec02942f989e6) (w 0x12642e3839885f7 0xcfe24c8a3a8667 0xd5627a85031879 0x14a1aec5db0769)))) (q (q (q (w 0x110451a4347868e 0x64426b8c4c86eb 0x3a452e439986d6 0x29b21d7c085025a) (w 0x36ec3d743eb89f6 0x24dc38b84651356 0xa4417388e287eb 0x12e42558e7287fb)) (q (w 0x3940a644118976 0x321462b443381d2 0x37c4ad4441821a 0x111e100880081bf) (w 0x1782083c533020d 0x132447a445389ca 0x1bcc76384b888bf 0x8a40cb44a989ca))) (q (q (w 0xb4c35e8aed0582 0x63462b4197850e 0x9244fa8d55081a 0x12e2114c0d50a02) (w 0x63420682c19af2 0x8a4400832f09e6 0x12f64fd8d54881b 0x315c27e83e90581)) (q (w 0x2004197840d097a 0x1b5c55988230452 0x8449486a31256 0x1104279896e8453) (w 0x8a46a28553021a 0x111a086c90311ea 0x532114c0bf01aa 0x8a468442c181d2))))) (q (q (q (q (w 0x2acc47a42298166 0x24a4114840d9046 0x13cc112892b1a92 0x111e55989288453) (w 0x14cc41188f50042 0x13cc112892b0452 0x35142a984408453 0x13fc22344419206)) (q (w 0x321c36988f51046 0x14044f78800888f 0x24a43518d5509ca 0x1cec49486d7081a) (w 0x1b417f440d888e 0x13f41f484170972 0x24ac2068c570922 0x240c08682290882))) (q (q (w 0x305c0a6410d88be 0x322c4d38bb51072 0x1052114c05305e2 0x43411442ff880a) (w 0x8a62648902821b 0x532206c0211251 0xbac0768b2901ce 0x1d2a086c10d115a)) (q (w 0xcbc0e543c98792 0x1aec35c88ee8883 0x35943f48dc8888f 0xfb4211800b00ee) (w 0xcc2e38d6487db 0x13cc69184b90816 0xfc400584990022 0x137620185e48067)))) (q (q (q (w 0x137400581230e8d 0xfc408883f10066 0x134c2b040338932 0xfb401941118abe) (w 0xcfc1074033821a 0x5c00d833307ba 0xe3c11d8d0b086a 0xf2a199c73d0d9a)) (q (w 0xd7c37c831105d6 0x3fc36b869f15ae 0x266c2af84e50a1e 0x1cf410d82b90086) (w 0x10e19986ab0932 0x43207fc1e90c25 0x4342b880330086 0x10e103829c8067))) (q (q (w 0x3b426484df0f81 0x20fa103c05301ce 0x81c07680e709be 0x23aa103c0530066) (w 0x391c08643338042 0x23b462c8bfa867f 0x1a8c3d8802110de 0x137601088ec87db)) (q (w 0x32e211ec23d067d 0x19dc562433f9aaa 0x227c05f84a889cf 0xe82254c1611752) (w 0x1dca27accf3019a 0x139c15044f7864e 0x1fec66c87f089cf 0x114e22981e48a07))))))))) (q (q (q (q (q (q (q (q (w 0x2bfa1cec39d15fd 0x11cc2a1438b8716 0x39c03883a08a37 0xf9a2a4c0fb182e) (w 0x28622a6c4a706ea 0x4922c1c5e90d4a 0x12643dd4115822a 0x3fe07f86608b53)) (q (w 0x33cc34b8ceb0a11 0x1a9451f40df81be 0xb3c16145e18bd2 0xd9c02d42c38d92) (w 0xb5408142cf86d6 0xc8c3618103850e 0x1b8c01645e58d4e 0xa1c15c80b5028e))) (q (q (w 0x35a4520402d82c2 0x12ac0e945f99522 0x17f62018e4283a7 0x17a460983070b05) (w 0x17961b585e4860f 0x1fda312c0d50fd5 0x306432e46298a16 0x2a12320c491090a)) (q (w 0x367c43e464b8022 0xca43fb465790d2 0x844046465b916e 0x1d7a046c0a90146) (w 0x192a051c01b002e 0x141c0514211802e 0x13b43fb464b89f2 0x1a1624880a28cbb)))) (q (q (q (w 0x10e641a84390c9d 0x332355c36919d1 0x30641ac40cd8a02 0x6442da43598146) (w 0x90e1b082428b6b 0x12643e4872510f5 0x377236fcc8d0936 0x142c67946f387e2)) (q (w 0xd161a280528deb 0x11842b88aa31af5 0x109c73546fb9016 0x3544fa46fd89f2) (w 0x1c0e2848d0c8dff 0x157c2b085350611 0x21fc65088710e6a 0x12142718d7a8e0f))) (q (q (w 0x8923a2cca70922 0x12442428d7b0612 0x1c1c650887110fe 0x1ed455986fa844b) (w 0x219c39e822510de 0x124665186430066 0x22237dcb8f10cd 0x109c1f587090692)) (q (w 0x1c1e3da886e884f 0xea44bc8b29171d 0x41c3f547098572 0x17a4340880b0882) (w 0x14c43984bb1566 0x3434424810f0956 0x89441583091af6 0x1c24433849110f6))))) (q (q (q (q (w 0x21c45ac8d6b10de 0x12f440544919942 0x1a7c0298ab3065e 0x328443882250dae) (w 0x12f6437870910ce 0x258426f88390f41 0x14046aa47478752 0x12f455987eb1016)) (q (w 0x219c11284910e8e 0x3284438886f0e12 0x2acc074880a8923 0x1c2443382250922) (w 0xa240c0449190de 0xd430684fd0f42 0x159c20f8587141e 0x1d1435883ef1d0e))) (q (q (w 0x12f62d58ca70ca6 0x1562248c4910e0d 0x161e43883090932 0x15c443480eb00b1) (w 0x14cc43f8d7b15ae 0x21f42c3850f0a72 0x66202cc87110c2 0x159c69e419987de)) (q (w 0x179c2f488730d62 0x21a432b8b6c8b0f 0x384029460d8fd6 0x1bbc32b832301c3) (w 0xe6c029470790d2 0x1c263538a648737 0xbf214ac29500a5 0xbf618886570c06)))) (q (q (q (w 0x2db44338d6d171d 0xbf61d482fd0fd6 0x14a301c0211241 0xa0412442f185e2) (w 0x14c19787f70a02 0x1a7c37c83110126 0x24c029428181b2 0xd3e1a780528127)) (q (w 0x14a0b7c16f00a5 0x24d402942b38566 0xac615880528e8f 0x14a19bc33700a5) (w 0x36c02943438686 0xad615a805281b7 0x14a156c2ad00a5 0x31c02940dd81ba))) (q (q (w 0x1abe3578052818f 0x14a35ac6b500a5 0xbcc02946b38d66 0x5ce0b9805285e7) (w 0x14a172c2e500a5 0xa4402942e785ce 0xd5e14d83568523 0x14a149c29300a5)) (q (w 0x5d4029433d867a 0x5ee0bd805282eb 0xbda0bfc17f00a5 0xa6c0c042f78536) (w 0x61e14d81868303 0x14a1a9c35300a5 0x25c4029474b9306 0x1d4652180528e9f)))))) (q (q (q (q (q (w 0x14a3afcae900a5 0x29fc029476b9492 0x1dee50980528eef 0x14a3becab100a5) (w 0x2124029478194b6 0x1e4e59a80528f23 0x14a3cecc3b00a5 0x257402947a19072)) (q (w 0x1ee642880528f5f 0x14a3ddca9d00a5 0x322c02947cb974e 0xbbe17780528fcf) (w 0x14a187c30f00a5 0x238c029457d8afa 0x1fb614d8d168fd3 0x14a157c2af00a5))) (q (q (w 0x2ed4029476f8ede 0x1ffe5c380528fe7 0x14a406c9b700a5 0x341c0294829972e) (w 0x137e26f8052905b 0x14a417cd3900a5 0x33e402948339a86 0x20de5808052906b)) (q (w 0x14a41ccd7f00a5 0xb8c029483d927e 0x21164d8805285c7 0x14a069c0d300a5) (w 0xa6c58148499592 0x21364d680529097 0x14a428c29b197d 0x14402940b18162)))) (q (q (q (w 0xd461a8805280a3 0x14a0e3c1c700a5 0xadc029445788ae 0x214e48a8052856f) (w 0x14a2e2c5c500a5 0xa6c70542898512 0x136626c805290ab 0x251a338c67100a5)) (q (w 0xa6c05e48598536 0x32e0658052817b 0x14a2c6c58d00a5 0x4c029485b9b0e) (w 0x106620c80528027 0x14a3cfc79f00a5 0x2ac0294005800a 0x92e14d824a8157))) (q (q (w 0x14a07cc0f900a5 0xfc02947c58f8a 0xff61fe8052807f 0x73203fc07f00a5) (w 0xa6c2fd41cd8536 0x180630080528bf7 0x14a2fcc5f900a5 0xa6c0cc4053979a)) (q (w 0xa6e0ac82b48333 0x266a42ecac10b59 0x12ce24c873d0966 0x1c5c49b8465087d) (w 0x2b4447c443f8dae 0x21bc0ba88ec90bf 0x16720bac5bf0b72 0x167629a838f0e6a))))) (q (q (q (q (w 0x3ec07a84e50501 0x23dc36b85ad01b2 0x23ac17588f90436 0x218e07588168503) (w 0x8ec0518d6d0b59 0x190c14087350b3a 0x1f0211dc8eb0066 0x12143424281982e)) (q (w 0xab42728cc8890b 0xc442c1459d8f96 0xad22cec5e90b3a 0x13da19ec293067a) (w 0x21542c744f7862e 0x12dc25c869701b2 0x139e35384e6896f 0x1a1639e827719a1))) (q (q (w 0xfea3e5c10d1185 0x2b444c78ad709d6 0x2156272895687f7 0xca41fd84ef15a1) (w 0xaf433c8bc687f7 0xbc43f3843290cb 0xcbc16f871a8fcf 0x86e10d821290db)) (q (w 0x8441280eb115d 0x23ac10d88a090fb 0xdfc1bd887d11ee 0x13cc5e7421b86de) (w 0x1a3c159437b89fa 0x1b1c432487d8cfe 0xbc42fc46c78322 0x45608a812a8bf3)))) (q (q (q (w 0x23da1a4c1ed0692 0x18a619183210c52 0x1be456284450bed 0x34522fbc3230d4e) (w 0xbc4432c2b10d36 0xf541818c3c9103 0x2f62181c0db0832 0xd1c17882b707ee)) (q (w 0x210c17d8303068a 0x305c1f042b781b6 0xadc19a844d10b6 0x36c42186b105e2) (w 0x23bc33b8b0c856f 0x12bc16c86cb1c22 0x1fa45a488a10afe 0xa5426c85ad074e))) (q (q (w 0x1fcc437800d0512 0xc0c47584ed0622 0xd143fb884305f6 0x23dc17886b100fe) (w 0x1ac444082b7068e 0x1ac4432428981b6 0xade45b82f101b6 0x217c181c4e50e95)) (q (w 0xd1c47b83110512 0x12b442d82808513 0xbc406d82890d36 0x23ba144c8b7056e) (w 0x17ec2e182b79d6a 0x2744508b9f10de 0x1a5c25586e901da 0x210c6ab8d150f82))))))) (q (q (q (q (q (q (w 0xe420f409d8512 0x276593809c866b 0x1fda1eac3210fed 0x19745d4444d8286) (w 0x23dc257c5e90b3a 0x5d41e888ed0e5e 0x5640b789c302f6 0x1eec42988f511d6)) (q (w 0xe240f8884305de 0x5d41af8c3e82eb 0x5ee3aa8c5882eb 0x210c6bb820111ed) (w 0x23dc0bd82a28713 0x1fdc1c489e5065e 0x354351828705a6 0x5d405f81f101b6))) (q (q (w 0x5d457682fa82eb 0x1af4421835f0726 0xc4460182fa82eb 0x289c153417b9086) (w 0x179c2f488ed14ea 0x23d414382d3195e 0x23b20f8c8f70d3e 0x12040f882af189e)) (q (w 0x9d44c988eb0faa 0xf2c1e387350482 0x5d413988f502f6 0x23e44218d7711ee) (w 0xc4460187f282f7 0x5d40bd8261078e 0x5dc476417b91f2 0x5ec2d985b911de)))) (q (q (q (w 0x23e40ba827311ea 0x35410087f682ef 0x23b404e817b817e 0x1e1c2a6409d8752) (w 0x15d43ba87710ce6 0x32cc2f4814710ae 0x16fc189809d02c2 0x21bc16c86bd11e2)) (q (w 0x27614386a302ee 0x1ccc1e78bc5056d 0x21bc0ba86bd1086 0xf2c65482b683e3) (w 0x23d404e88f70e5e 0x5d435e884303e2 0x2760bb886f11f2 0x7c6055887d08a1))) (q (q (w 0x64447785c315e9 0x5642c181bb11da 0x75c120823503e2 0xb640ba83cf0bf2) (w 0x21bc17788f50b7e 0x23dc42182fb0622 0xa2447641d7868e 0x23ac27682a50bd2)) (q (w 0x1fdc47b81d70e6a 0x75e1888345068e 0x17415882931531 0x7c62c686b30ace) (w 0x23bc0f884af11d9 0x23dc0dd81890322 0x9040ac820d11d6 0xf1c42988370e5e))))) (q (q (q (q (w 0x16fc16c81750796 0x21bc42182ef11ea 0xbbc47a83a903ae 0x23e404e80db1086) (w 0x2db440b409d82ee 0x5fc038823682eb 0x51409e87d512b2 0x36c14588eb0512)) (q (w 0x4dc3fb88430d66 0x24bc45041778512 0x75e14485db07fa 0x75c0bf8d570501) (w 0x22820bbc17701b6 0xac414282911676 0x1acc03f81770622 0x1fe14485db01b6))) (q (q (w 0x19c40bf80e90f81 0x25620bbc0db055a 0x2a5428441d782fe 0x23dc1ad812110be) (w 0x87438284e503f6 0x25641fb80511066 0x1e0407c82b30526 0x210c0bb831103ae)) (q (w 0xa241d480db0d66 0x1c1430840f9902e 0x1fe03f80f88243 0x23207cc2950561) (w 0x1baa0bbc423091a 0x1a202ac36b00aa 0xf22034c8430b8e 0x83a0ebc2eb1d72)))) (q (q (q (w 0xe3c3668069000e 0x23d445b87331086 0x31642f38850800f 0x1b54188829f0dee) (w 0xeec1e688f70d02 0x23bc5e2862b0e4e 0x1a8c39988431d6a 0x1a643782d3050e)) (q (w 0xbd4034835f057d 0x72404e828705a6 0x2e7c45087131086 0x1e47a88b7000e) (w 0x392a034c0d51a29 0x1e3422c88ef07fe 0x564747864b1d0e 0xa8c4f288f7008e))) (q (q (w 0x1fdc05f817b0f82 0x1a468a87d300e6 0x1ac4351828711e2 0x30f20e4c6431aae) (w 0x106c20f84490806 0x3ad447785c30332 0x1b3c0e484ab0dd2 0xfbc75f886f1086)) (q (w 0xbdc07d41c99aae 0x83e570839503e3 0x5f42c7821f0089 0x1ca460e820e82fb) (w 0x8761c381f0841f 0x87e3a08c930e7d 0x843d887cf1141 0x1ff211ac2df173e)))))) (q (q (q (q (q (w 0x51c0c78191100e 0x22ba11bc28703de 0x21e411b87ef10da 0x56401d82350d46) (w 0x7ec082808b008a 0x4d41e2823f18f6 0x87c24882df01f6 0x16ac07b8ae1043a)) (q (w 0x2e7c20b83f9083e 0x215c6c08540808b 0x22bc26386170dae 0x23f2045c8a1114e) (w 0x6441e088ef0992 0x21e404581ef046e 0xec25180f70d46 0x1394308858f02b2))) (q (q (w 0x2e7c358869702fa 0x72447c408b85be 0x43404580211142 0x2e7c1fc85ab0922) (w 0x1a4c10781b3008a 0x1ac434b817d0d1a 0xb1c1ef810f09ca 0x11bc2368471080a)) (q (w 0x17342e18423082e 0x355c3748585083e 0xb1c0f880bb07de 0x16141f78417080a) (w 0x11605d8d570dd2 0x21fc3da832315a1 0x277a045c86f10d2 0xa7c0cf89190cf2)))) (q (q (q (w 0x18442c781590e36 0x1ac42b580210992 0x52c1a541058d46 0x19e465d836f087a) (w 0x317c5688bdd17fa 0x22dc30b859704b2 0x15ac08288ef11ea 0x22da082c4470d46)) (q (w 0x140448241358c52 0x1fc20a5c32311c2 0x22e4462824910da 0x18442c781590296) (w 0x41409a80210992 0xf4a082c4e50d62 0x41447c803b0042 0x13943588e0f0116))) (q (q (w 0x108c1fc85cd0b56 0x1a5c0be820f021e 0x11b416383df0d62 0x107c2e1846f080a) (w 0x1ba42c283ef082e 0x2ec34686931aae 0x41417580fa820b 0x105c20282c7008a)) (q (w 0xfbc6ab80bb0dd2 0x14409082b4808b 0x43c0be804502fe 0x108c20282c707be) (w 0x105c34b869b0d62 0x2ec374841f0b9a 0x22ba022c3ef1aae 0x2612028c7ef065e))))) (q (q (q (q (w 0x107c20b85c3008a 0x355c05d86e907de 0x416224850c808b 0x42090c3490e85) (w 0x1ca447c417f88ce 0x134410e85110a26 0x2fd4378847f15c2 0x6ec32782eb01fa)) (q (w 0x124412d80fb024a 0xc8c3e5831101ee 0x1c7c01d40fd8e36 0x1d0c0aa89730c2e) (w 0x67e3e58975117a 0x1f6c1758eb50f99 0x67c24880fd01f6 0x1a8c38d88570646))) (q (q (w 0x56422385ab1c1e 0x165447940fd90b2 0xcb4327864d199a 0x1f5c12d871b0376) (w 0x21c447e890311fe 0x383c35180f701fa 0x56400f84470b56 0x3f63ee88f6803f)) (q (w 0x5f4308858f003e 0x128c349868d0ad6 0x12c4272847b0dd2 0x116405d8641020a) (w 0x283c234848908d6 0x92c35883ef0d2e 0x1124108848708ce 0x7e0228d570956)))) (q (q (q (w 0x163c4d5815910ad 0x17c42f7861b0a2a 0x193c326854f0bce 0x23bc40b825b0276) (w 0x2f8c07b84c910de 0x30a09dc6a31c1e 0x4ec3e5887b0646 0x13243ea413b9c1e)) (q (w 0x48438f413b8276 0x163c01d88590302 0x193c32685e70c2e 0x23f448187d704b6) (w 0x3a407e813b10e2 0x92c2d5801f07c2 0x12242338469141e 0x84422c848708d6))) (q (q (w 0x13942588449020a 0x1a4c34683ef0d62 0x114320847b0d2e 0x7e6ab84ab0176) (w 0xa84474867917cd 0x1fe447f832f138a 0x1a8c43888fd1206 0x2f9c47241219c1e)) (q (w 0xa840ad815f0cf2 0x13243fb413b853a 0x56e351813b065e 0x5f619784ed0e11) (w 0x1ff43f5815b1001 0x11ec090847d02fa 0x11c07e84471c1e 0x2fc2d585cd0b86)))))))) (q (q (q (q (q (q (w 0x43c0cc827f07c2 0x3dc1f7801f1a1a 0x12ac05d80450c82 0x119c108401f9aae) (w 0x173c4bb841b0896 0x12ac34b83ef0d62 0x1146ab80bb0dd2 0x1fb434e817e81fb)) (q (w 0x33a0adc6970836 0x844325844b096e 0x5fe25586930d62 0x60635884b70e1d) (w 0x193439786170075 0x50412d8b2b116e 0x21bc47a87f70faa 0x163c01087b10666))) (q (q (w 0x60428586970d62 0x9543ea41418d26 0x843d8886f11ea 0x163c0a08a0b0076) (w 0x50634b868d0d62 0x21bc47a83810fa9 0x5042f381818042 0x5fc235848908d2)) (q (w 0x56c2d585cd0b86 0x11ec37483ef003e 0x12ac05d80450c82 0x26a200fc0fd1aae) (w 0x23f4481890702aa 0x41441e84c910e2 0x22820a0c47b0042 0x176c17386170732)))) (q (q (q (w 0x21bc47788f511f2 0x5060a0828900fe 0xccc43781310fa9 0xea42d187430042) (w 0x41441e87428263 0xd7c09882890042 0x170c0a0871f0e52 0x122423384690836)) (q (w 0x1124108848708d6 0x190407e801f061e 0x1a6c25586e9008a 0xfbc05d868d0d26) (w 0x185c47c401f9aae 0xc4409a864d17d6 0x1f542f3813b04b6 0x1ec40c0886f11ea))) (q (q (w 0x11f425083a70042 0x111c707847b0892 0x5f447b40458d46 0x241207ec8eb0fee) (w 0x192c07e84c90242 0x11420b840501fb 0x1162238e0f008e 0x13f460c8bcb0145)) (q (w 0x1b43e983ef09c6 0x7c0398d57029a 0x12245e541058d62 0x3dc223804501fa) (w 0x383c0368047017e 0x3f62e18d4e808b 0x106a022c6530089 0x1142e7812180ba))))) (q (q (q (q (w 0x1b407e8d150ebe 0x1cc6ab814d020a 0x7c03487d30d62 0x1b41ef404587de) (w 0x48207ec41f082a 0xfbc03680450b9a 0x1434040884a820b 0xf7c21883e30836)) (q (w 0x3f42248499020a 0x1f4c03980450b9a 0x355c00f875f00d2 0x7e1f786b10176) (w 0xbfa022c4ff0665 0x79a034c017090e 0x842034c0690926 0x310205dc4ad0956))) (q (q (w 0x1c8207ec53d0d16 0x38a43bd4105938e 0x126413441218e02 0x19c048808c8263) (w 0x20ac16380d501b2 0x157a033c48d0846 0x11b420185d30cb2 0x3a6c00f8c1b0556)) (q (w 0x23624681770152 0x24655982250c19 0x2e3c64888671016 0x2443da40a98f6a) (w 0x23403880a88123 0x2a2046c86f0042 0x1be209ac86f0042 0xbac190808b013e)))) (q (q (q (w 0xb241628979137e 0x219c09a807101f6 0x156440584e50122 0x23423a8477012a) (w 0x1ed434f80210fd6 0x19e033848d10de 0x21fc5348ab30df5 0x67429a84751016)) (q (w 0x1ed4033850104d2 0x342a033c48d10de 0x13ac3b2408b8e62 0x22c43f8ad109de) (w 0xed443d825306be 0x195c392813f0386 0x21ac646887710d2 0x8424887eb08b2))) (q (q (w 0x19c3e4886f0f6a 0x202c29b873680cf 0x21a438986d71472 0x1e142428558811b) (w 0x1244046887f0a6a 0x1ed401080670a02 0x79a033c42d10de 0x12f4653874507de)) (q (w 0x2362d5886f0042 0x2464378a870f69 0x202c033854700b1 0x16624888690122) (w 0x35ec6b580d505f9 0x183c29c85311016 0x1244434805910fe 0x1ad202cc0670612)))))) (q (q (q (q (q (w 0xf9443984bb1932 0x35ac25c810f0176 0x24624888690612 0xfa41248d0d0151) (w 0x842ac85310146 0x21bc03380590612 0x143c5758874813f 0x1cfc0e585570b0e)) (q (w 0xc24010809f10fe 0x21ec04680910e0e 0x1ed4248806700b2 0x1b7c312409f90de) (w 0x12444348091013e 0x164046887b00ce 0x66a02cc86f0f6a 0x1641f94067808e))) (q (q (w 0x23628e837680b3 0x21ba048c6a31a1d 0x14ac210405980b2 0x19dc6af409f8a46) (w 0x1ecc313804c8153 0x3294387404d8f16 0x28a09ac6d50ce6 0x7c36988610dfa)) (q (w 0x1ab439d8ab909fe 0x5061be8c3e8277 0x363a0aac2f500b1 0x28b20adc3fd01b6) (w 0xdbc614417d86e6 0x2764575843b17fa 0x5fe36b84e10c2e 0x7320c0c36b03e5)))) (q (q (q (w 0x19bc325419983fa 0x67e1d480070c86 0xb7c0cf8eb31141 0x67e4218ca90f62) (w 0x53a087c0bf021d 0x22840c985990c2a 0xa844f28e050cf2 0x88418888c911e2)) (q (w 0x1ec41a687f7164a 0xb7c4218ca9088e 0x1a8c1d480070b7e 0x179c08783ec829f) (w 0x111c0cf814f12aa 0x1cbc0da88431952 0x51c5e88806821f 0x2324478801f18b2))) (q (q (w 0xa1c66287f7036a 0x192c3378b9f1142 0x190c08786ad12c6 0xea400385bf05be) (w 0x1ca429e8c3c821f 0x274450414f949e 0x3ec01f89588327 0x20b4414419f81b6)) (q (w 0x305c01f812d0f26 0x1fc06d80fb033e 0xe420b407f85e2 0x67e0f180588073) (w 0x3e2055c0ab0e41 0x1a5415840c7818e 0x132403f40f98d02 0x228c55988188367))))) (q (q (q (w 0x3ec01a814c8387 0x70c48341c9982e 0x1e8407941c380fe 0x115c0e341cd85e2) (w 0x5320e3c2f1039a 0x305c26f81c70f42 0x28ca0e3c2f114ea 0xd0c17d8633003e)) (q (w 0x213a0e6c093068e 0x7320f1c0970c7e 0x24c19b81e31776 0x136c3a541cd8e26) (w 0x5ae6ac816b0a7e 0x184c2c0887d0155 0x339474b816b0cc6 0xd0c17d893b0c66))) (q (q (w 0x7340e38093068e 0xcdc5dd82f11366 0x23ea055c4570126 0x1324183816b803e) (w 0xc4411485bf039b 0x1fcc02c8347000a 0x1fc0e380930156 0x72c2f4816a8157)) (q (w 0x1418881b3120e 0x24c05581c7068e 0xf3c133822883c7 0x1fc22b82fb070e) (w 0x71c049834305e2 0x6cc0e141e383c6 0x78c0558347000a 0x55c093038e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17614035657403322253988199937570127876),(2,16912449588),(3,140195249438784),(4,1823994134176776196),(8,119860593524869),(9,127008962437172),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,229),(16,2072663),(18,178125984538633),(21,342311506240749574),(22,19608263130767552960686159758172168221),(23,172883050861813886856789872507386627129375),(24,2398328961401165701149),(25,123708011634800),(28,8892312537111576248453),(29,17047003262),(31,101164264759348),(32,66498963746530484416561285),(33,4021660454836207198228),(34,16980353120),(38,65134727669258640914445609775531671598),(40,9297978754047796494389),(41,1098999269451604020),(42,172882053839318332560263533537304519213097),(43,113260906135695),(44,1376296),(45,311994441502579288907440308268),(47,311994743918519647700338982956),(50,79792683055667943508590596),(51,334275850904669487002749829159),(52,1085495068176449671),(55,1040432680335081607),(57,16376283269),(60,9335178530961013309619),(63,12952715316),(69,1148550411231813822),(70,572022030372134943),(71,44863027004546143139845368848773611526),(72,2398328960301788274708),(73,12953550900),(75,1335399),(76,5963285945831437142467741565132836),(78,869295891608682551),(79,123315119551120690450546719),(80,6494042135699504857224),(81,131956026753228),(82,140202430685341),(83,1182079706313987707294388861906935219560267780),(84,4612240011762847883309),(85,1153027619693953076),(87,262472003489930288054682533909),(88,1040435979809529908),(89,1966243),(90,1491011),(92,139647976980508),(93,14161658060),(94,864759856120029237),(97,3578961117264539361297),(98,58830784634918),(99,1098981675520647220),(101,1080950232232017972),(102,134155519369363),(103,1139548160517578940),(104,101165606961285),(105,6789185535631103860788),(107,4353900032388126728239),(109,1220660),(110,86321663090740),(111,9076897095080832376965),(112,10537312308),(113,572017632325672991),(119,1085469776657268881),(120,20937734520408289287714448132100423710),(122,14765072517),(123,67),(124,1130506872912248884),(126,9408911459111648346271),(127,5111763979158803083382923770331311),(129,292188910518474554870438731817),(130,633902378359595186575514108066),(131,9224385467181551575197),(134,16107708528),(135,9408978994406239936553),(136,140752589643984),(137,262472305979671133941301526556),(138,56826376422338053885018252),(142,418865005472260125),(144,42041724011790268927789950927698673716),(145,126458804101254),(152,132506252460189),(154,5132053810960900491415657569361988),(157,16980385985),(160,69822679785503),(163,292185283408942786960655982628),(164,56631627399206),(165,9298154361448183603253),(166,131951194325124),(167,631424986976139907661324083286),(170,12953526312),(173,120958561304628),(174,633902378433359641576700772559),(180,10773132750418941878276),(181,15033204832),(182,123709890871459),(183,95119098552372),(185,92919806599220),(186,5829558472598327058461),(187,68009715008010672824975492),(188,2150098843603716459575852614696964),(189,671105069726752821),(190,3209999211993493839903),(191,172884213976882448225985323098099925139521),(192,38388006918186353922859061),(193,1026915284316102788),(194,17047486590),(195,1026915284114505781),(198,123709756670111),(201,869295895367106646),(202,4169432591651031146543),(203,2150190453584585946956089062998020),(204,623988277804167333972988567597),(205,262474118076930293647676858374),(206,1013430876330254481),(207,8560118009300698333224),(212,563017030409134125),(213,4612194985665198686249),(214,9408879933364500881543),(215,819750800968704134),(216,1035923583082487942),(217,12952805428),(219,1153061708514468047),(220,38387453524891685272084527),(223,4686036006804967317535),(225,628941246924134553336414994484),(226,72544293960510362747117716),(227,1013416031245467700),(228,1080965076712849554),(229,69827377856572),(230,67705306697677134619140156),(231,4686036006804967137335),(232,4685765759487887794205),(233,134155116716180),(234,1153061709319774294),(235,5192905997880423038980255173238946),(242,66494757456468487667359785),(243,127557309071495),(247,64874877460518),(249,38388006918186353922916405),(250,35737819324447),(251,4612194980714644938793),(252,5172618633494152180603390147264674),(253,102266259734690),(256,562980193548083220),(257,37783433390964441904250925),(258,38388006981257641843245101),(259,106115153920052),(260,391848905870336053),(265,16980115520),(269,572025328839942191),(273,292763115588919313),(280,2398328961400695939089),(285,106115153789014),(286,139101174423664),(289,14352044306644888641580),(292,15101100189),(303,277330607695589446404865884176),(306,906210496653208166023113195598),(308,123709957996701),(311,68726725247027),(319,14765555869),(321,4686036006805034360880),(325,9003024519052362227860),(327,1573027),(328,12282388532),(333,9002857882566674251813),(338,68726725247036),(340,21104029996757999467943174895263260718),(342,846777896022474804),(344,9002857885867223187508),(345,9002839868169239298100),(346,9002857882567748780084),(349,34088619008038),(352,131952066838660),(353,391848905400557606),(359,2251609940124150302693580440264748),(365,4612194960922965811241),(369,8892344059559316570164),(370,101717107875892),(371,12416639028),(376,12953526324),(377,12416524340),(379,864792845495894069),(380,140202833830081),(381,869298643609600052),(385,14093623348),(386,1148541613997547677),(387,5460799257900835708988),(389,1148557009375502556),(390,101165002113040),(393,4611938249146934599721),(409,16980377696),(410,8892375598501475713157),(412,869298643609600157),(413,3578961117264539475999),(414,9002853371271070253108),(415,68010194902612204447850550),(416,77078356138405333248000157),(419,139101174472756),(423,103915459944500),(424,73751264200020962283331636),(425,139100905775156),(426,1139534415615606870),(427,7084401006900166230069),(428,72544109479557728331432071),(430,387345306243006496),(434,12886237286),(442,563017031415865413),(443,572022030170808351),(445,1013431426019229760),(449,118479379190005248588890142),(450,869299743725289634),(453,8523265057949247488175),(454,59380540940356),(456,4353927054535982620742),(461,40545186275558394884053738889822380084),(462,9408879910273146044591),(463,68726724976693),(464,80273342496881),(465,864796144030818462),(466,69825297129527),(471,8412431456273702166628),(478,1148557008301383839),(479,4169450606599229218833),(481,463901001410486280),(490,702608825232367669),(491,35062649252997781944344614),(493,572025879736918108),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(501,986391683158745236),(506,11602063208966353458589012334156500009340927164460),(509,172884213733461341402471083840784918888477),(510,12282265652),(511,1468220762757849094),(512,1468229558850871302),(516,4611978783192244264977),(517,126457663250566),(518,131949717749847),(520,9003002013150866473024),(521,2150170653798176453410861072367660),(524,15101288500),(530,923326993851793540),(531,66195809783272061550067844),(532,39897725180030405694644272),(533,932334193106534532),(535,269902968640626434001976442908),(537,16107430020),(538,119860593524899),(539,507587455961990950708201242668),(540,279807093713003210343625130025),(541,37783433390990833404936269),(543,172884213976857684286674505240431135539230),(544,572025879400980509),(545,121508719485053),(547,1884279),(550,702614873955639329),(551,572017630178115639),(553,37782769240621044768088105),(554,572008833481105439),(555,12953346100),(557,1468229559052197894),(558,563013732343971899),(559,16107044961),(560,140752589643935),(575,309519165997544756919495245870),(578,131956496613585),(583,4612194985665198825513),(586,140753663434957),(587,932352885542494341),(595,4612194982366663966756),(596,309517654655852328145312456745),(601,8892344062308766908552),(602,31434469638934062455463944),(604,14765555860),(607,100066162598022),(608,138005085651092),(610,132506722082952),(613,1044962121102794887),(618,13154099221),(619,4686026973214279131174),(622,16980410468),(627,37782916652444047859163156),(632,38387896309805347112812623),(634,1098999265894645873),(635,15089999660526313381934),(641,564558692109422070631152033820),(644,121509860581509),(651,139648580722783),(652,17047142519),(653,8560329704324594188454),(662,139098019905668),(663,1884323),(673,1071984270166769830),(676,828762946683412593),(681,17181712589),(689,4612194980714376503341),(692,15436906723),(694,302093037177446991626880040997),(696,132506252320961),(699,140203907621023),(700,314474553264290113420328976413),(702,70124486700667223738982452),(708,21104030011616605038728964089338888248),(709,1000287590675136011192787894304),(712,2576128482901432951164335695372306),(717,77379554490082911488811068),(723,495452590638030889),(724,9445818460807936663688),(726,12282003542),(730,34155954726157224149065764),(738,103366442500148),(746,3726535066004918345748),(749,5771894841),(751,1148550411231420573),(752,4612194982366664163396),(753,2398346976348961234961),(754,4686035980413466746921),(763,901258132033129809411611992108),(766,1148544912465322129),(767,1148550411634614491),(768,15101173812),(769,8322375767),(770,1044962121035686024),(771,68009198580256246999523472),(772,4612194981816908029988),(773,4686036009553142407215),(775,1148550411231936732),(777,1135037413527748780),(780,932341890560434312),(791,74357830281905344559308966),(794,1035953271506542656),(797,563012082002665501),(798,103364630306956),(799,127558852305022),(802,4686036006805369921598),(805,139104328851662),(808,76473782561672966346342588),(810,77078097884012491241300130),(813,864776898751414333),(819,572024230267854903),(821,12349317256),(822,69826371108926),(826,1148541614803255489),(834,1085497267669442729),(836,1080989267780247616),(840,563012082741321796),(852,4685981937218005229585),(853,37781330191918563210821663),(855,16980549684),(858,2007092),(866,9371810780634237337648),(867,31435871654545605244936233),(871,4686004449718382747689),(881,3209985700644520271879),(882,4169401061505434361873),(884,116009349562505),(885,33854018585804027250196524),(886,77078319244940828349309135),(889,1044961566515052677),(890,16979828869),(895,1679517),(897,13825712261),(901,140204713058509),(902,4685909879623900274705),(904,1148552611329007782),(908,454896551404675113),(910,9445881522749001294014),(914,4612194960923167006737),(915,1148557009375518910),(924,463901551636135943),(931,828757449729155124),(932,140200551833772),(933,14765670452),(934,1751958533056086060),(935,9408979012007419551796),(936,851275997957562420),(937,72846562295392469364818062),(939,3350793),(940,3318031),(941,4169401045559898611741),(942,123151745204254),(943,14094467124),(945,1148557009308385505),(947,3252519),(948,1769972931565568044),(949,9002839868169843277876),(950,1783483730447679532),(951,8117513257766230212660),(952,1819512527466643500),(953,1842030525603495980),(955,5111771392894879038907413972549684),(956,1135012671898640540),(958,1098979476094623796),(959,62129588150313),(961,69521647351997886754103337),(962,1148550411231920335),(966,3318087),(968,990880987457028148),(970,563013731471810620),(971,3318097),(972,9408924972110828724393),(973,80273342496875),(974,1148557009375043636),(975,9335065897534787518516),(978,1026900988382969956),(979,2398355983548215959569),(980,391843957598109715),(981,864771401797632064),(983,14093951028),(984,16980426854),(987,1134987379439861884),(988,6789203555527171481652),(990,1143994578694602878),(991,15100780677),(992,80273342496854),(994,9002835359620735737908),(995,657604719426961424),(997,16107044928),(1000,3726535067654991265837),(1011,131954348646452),(1012,101167016476724),(1017,12953395252),(1018,819735405523927094),(1023,101164801630260),(1027,262463237633904823839481896966),(1028,77077913376038258994585776),(1030,140754468184116),(1033,571992890360979485),(1034,711649014467035166),(1040,1148550411634393254),(1047,100616656429108),(1048,3210026233591258038303),(1050,125906363392052),(1052,631425893485965129096285642804),(1053,1035908187637710950),(1055,1008886589873487968),(1056,572025878662783005),(1058,631407152995700067127346233396),(1060,1139511871801630772),(1062,1139511871331786804),(1066,995365345026801724),(1067,4612208468423514431524),(1070,101167351963734),(1072,16980517089),(1073,12281626654),(1102,572022028224618549),(1103,32644834507256671550906388),(1114,105565398270016),(1125,69218235035286125534937148),(1131,31435797858561011640344617),(1133,132506655137927),(1134,1139534411655708806),(1135,140204713017569),(1136,1134992872366907445),(1152,2398328955903137808413),(1158,292188911736049735178127859750),(1177,15033876534),(1180,572025878461472799),(1185,572025878662799391),(1186,1071984270166614182),(1188,1153061708313116883),(1195,572025879938170940),(1196,8859074590),(1199,8892344050210917433480),(1205,9408979022454189686972),(1212,101709120978984),(1214,572025880072536158),(1219,572024229194113079),(1222,1035953273654026336),(1223,69827377872958),(1224,9999646748),(1226,833252796777431070),(1230,15099961385),(1232,101709120962600),(1233,139647976980532),(1237,262470492037476332793191841836),(1245,101710597357608),(1250,2066274051777483743252),(1251,1148522920622260386),(1252,4280113056093489889316),(1259,9371806280889343991966),(1262,1153045213625245893),(1264,563007134804615245),(1265,631425591586592153365460287678),(1266,32989040254996),(1267,1085494518889906311),(1272,126459138875433),(1274,13758603412),(1275,4353710857011702718502),(1278,4685765759488022167590),(1281,2271904730338006202848682145497134),(1284,4685909879623967440927),(1286,9445881521098123124919),(1290,4612235521360111607837),(1291,4279914871868275204132),(1295,4353724369459785146406),(1296,31435797804513967284232230),(1298,69827377856604),(1300,8855464076159572877366),(1301,633901471333153050184327495884),(1302,391847256200241205),(1304,1135032458007085123),(1308,572024228724351007),(1310,4538421492678432038932),(1315,4169419059958408093734),(1320,9408947493956786569375),(1321,3210026233591257939999),(1322,9445881522749001547966),(1328,990895282786115731),(1333,16980263069),(1335,4353724365611360108575),(1336,563017031214342189),(1340,7084252354570109820981),(1347,572025877991792671),(1350,9445818464106941358256),(1351,125355601207437),(1353,108314177585284),(1355,572024230469492830),(1364,314470321470415540720478142508),(1366,463926291520200745),(1367,463901551636160553),(1369,572025877991710751),(1375,609136019573626447386241278120),(1376,12349317253),(1377,563017031214735420),(1378,563017030878896181),(1382,77380144655277889710121122),(1383,3726494533608875991045),(1384,69827377725500),(1385,121504558719036),(1387,69827377741886),(1388,572025877991768095),(1389,9408708773487305965734),(1391,277331515939669825596911108140),(1394,12349145221),(1395,131956697014313),(1397,572025879736934494),(1398,64875347238965),(1400,633901773896676373164203974876),(1411,105565330546729),(1412,463926292795170823),(1413,8117414159882394960005),(1415,8781650092015765151889),(1416,8892402622299001897102),(1418,1085494518890414216),(1421,609136019573626447386241253544),(1423,1026940575633997924),(1425,140752589652063),(1428,1507461),(1429,292763116058705949),(1433,9297978754048064987190),(1435,77078356151936474907369655),(1436,37783101282014371540017193),(1441,1148541615004549255),(1442,1153061709319733421),(1446,132506252222621),(1447,572004985123282975),(1449,4169450606598088564777),(1450,4685765761687112384543),(1456,122407650373614628820762655),(1459,4353724366161250263071),(1460,594266229335711037870634868767),(1461,4169256928722756567057),(1462,292766964819157021),(1463,1044935729736646788),(1467,1144046262049292393),(1468,1080989267109158966),(1469,1135039062794535017),(1470,131956832239721),(1472,16913301621),(1473,14315123789751604518916),(1478,391848905400557599),(1481,2398328961401501245469),(1487,1491063),(1492,4612172464368527310884),(1496,9445881522749001416894),(1497,123154161467422),(1499,463926292258414633),(1500,4169256927623245013024),(1503,15301640289),(1506,9408924972108614082722),(1507,3837386691973973729321),(1508,35667149065325183895003177),(1515,62129588469840),(1518,4169459613797343305769),(1520,572025879736918076),(1521,68727262240860),(1522,563013731270230075),(1526,4686004451917607395366),(1529,522476387627212836),(1531,563013731270271035),(1532,463901551636135974),(1538,4280113054993441464356),(1540,69826908086366),(1542,69825297129531),(1544,4686035980413735206944),(1545,4612172464368527114300),(1547,12349243527),(1554,76171329655755785660235924),(1555,77380661380295180246335647),(1556,2576128491667288936085707345477676),(1561,14905446628855839596585),(1562,4685765759487485222944),(1566,119860593524822),(1567,4161200181),(1569,563013732343971891),(1570,9297987762902157787260),(1571,4169459613798484017169),(1573,122408425186410819356295234),(1583,4169256928723025199145),(1584,127557309087877),(1587,31435871591491361634066468),(1588,8818075149170713075750),(1594,1008926177124515936),(1598,9408947495606859612358),(1600,119859250970779),(1603,140752589545631),(1607,85765531090972),(1609,139103322013844),(1613,4612194982366663966780),(1625,3726494533608876089364),(1632,572025878461734974),(1633,14905446628856175190060),(1642,140753663434974),(1645,292764215905869853),(1649,4612194960923569881133),(1653,1108018014988288207),(1654,1148545463832297679),(1658,62129655554115),(1659,123709958094993),(1665,123709958094929),(1668,120957151994004),(1670,1802373),(1677,3578961118364319547421),(1683,139103322128532),(1685,572025878461554743),(1689,1080994217999245484),(1690,3578961115065449054239),(1695,4611978785392207241236),(1696,567035779970073751706629742642),(1698,1157565304919687264),(1699,1085495067438252168),(1705,9408924972108949561510),(1706,123709823770783),(1708,1153061706366836926),(1710,1153061707440586959),(1714,1085495068646211720),(1717,15101173908),(1720,8523251547150365376678),(1726,7047093121059058548765),(1728,563017029805056045),(1729,56628540252201),(1730,4685936901221731721257),(1737,12349235336),(1740,4611978786491785797661),(1741,5192928284126082183797983338430668),(1742,15100870713),(1744,4685864843627693793311),(1750,139099093852317),(1753,4612109407376003186714),(1757,4686022498755535159343),(1761,38387896309778955612127279),(1767,10671390774),(1768,38387896309805347112812591),(1774,1044961570541600902),(1775,139648648118398),(1776,109412279795844),(1778,2576145827664243249198766473297964),(1787,105563787657280),(1794,157908631861047200754963323570142096556038),(1795,132506654990502),(1802,1080989269927731296),(1814,633901773896676373164203933905),(1816,69827377872990),(1817,69823350890549),(1818,572013781887410217),(1819,127557308047429),(1824,127557309087879),(1835,1080987067146379360),(1838,1144040764491153513),(1840,1080989265364328476),(1859,15504023716),(1860,8228180198764080906376),(1864,4279914873517609754644),(1866,125908243038405),(1869,936857034120347781),(1870,122406174444905658178387972),(1871,123155302629472),(1873,4686004451917607395378),(1875,262463237855265752723526688774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2740175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c00287130385 0x7320e1c1c70126 0x1fc18887f31cae 0x70c4838d450e66) (w 0xd1c00281c70156 0x1fe03f84c90126 0x34220e1c6430fcd 0x241c36b86f909ca)) (q (w 0x2ac18881c31a8a 0x1434f884700fe 0x71c0d98093068e 0x7c1cd88fa80ff) (w 0x1ad40d988fd1206 0xbc422b82fb0716 0x1434f807f0522 0x81a049c093068e))) (q (q (w 0x24e03f80930c86 0x534178803f01f5 0x115c17180e701da 0x1fe06d809300fe) (w 0x2292035c06b00b1 0x3541454093803e 0x6ce0ef80588157 0x1fa0e1c2011209)) (q (w 0x23ac1af86bb15da 0x31d20e3c38f1146 0x2f1454688091ab2 0x71c39086e7108e) (w 0x171c399862b0d96 0x7361af8a1e838f 0x77e19182d70769 0x199c0f1c4650dd5)))) (q (q (q (w 0x7f610d8dba83e3 0x81e26985071879 0xc32107c0eb1039 0xae464780e105ce) (w 0x5160a1813d028a 0xd3c043863d0229 0x5bc3f4408783da 0x205208ac2e70522)) (q (w 0x15c4af42118ffe 0x53441f842b04f2 0xb2c073882f00f6 0x1b341488115138e) (w 0x3ac0a283a9051e 0x205202bc0ed05ce 0x20bc07387c70272 0x15e02b80ed01d6))) (q (q (w 0x1f0c07680e70421 0xb9c075813f026e 0x1f0c03084b4822b 0xb2c0c487ff01f6) (w 0x1d1c40d89c70b62 0x3b40738815106a 0x83c3f28d9d01c2 0xa3c36682911032)) (q (w 0x16417380eb0752 0x745498248841f 0xfc108c0e701da 0xfe173899101f6) (w 0x86e08a83a9051e 0x2afc16580a11635 0x2140438071138e 0x1fe43eb883f01c2))))) (q (q (q (q (w 0xa4407680e70436 0x3ac1d4828f0d9a 0x454107813905ce 0x34a02bc14500ae) (w 0xb9c070839d0392 0x1c602b82910166 0x3e464081ed0209 0x34c3a88a8f024a)) (q (w 0xb9c1b280e1073a 0x4c2c986cd0522 0x1c431585ff0e62 0x4e07580570752) (w 0x55c6f0857d0f89 0x1e646a985c90d06 0x1ba038c1a505ca 0x21144e380cb02de))) (q (q (w 0xb9405880710166 0x4e07380570026 0x1f0a01fc137007d 0x323c40a813f0ffe) (w 0x1bc1b2803e80df 0x4c17380ed01ce 0x15c2c983a90572 0xe743dc401381d6)) (q (w 0xea414882e706ca 0x1f9201fc0570b26 0x1fe202bc143027a 0x3ac02b875d026e) (w 0x4e01f80130572 0x14a41b88ad70009 0x4f448388eb0666 0x205a009c21b0026)))) (q (q (q (w 0x3ac00988190992 0xdd41c640138436 0x289201fc69f0be6 0x166c27283ad0c8a) (w 0x228202bc47b0aba 0x1704297406f8042 0x19d46ae816c80e3 0x2160a6873d07ba)) (q (w 0x122c21a85ff0a5d 0x5341f483dd010a 0x21e24c814c810b 0x1c61ee80710299) (w 0x157c4ee851b02d9 0x54c038852f0ac2 0x21c0a6873d07ba 0x1fd4016807e80e3))) (q (q (w 0x1646ce85bd0066 0x184c5a68685003a 0x1ef436080710f4a 0xe840a6813b010a) (w 0x1f041ee81eb0f36 0x1c61ee828f07d2 0x20fa042c84307b9 0x21403880878992)) (q (w 0x21629687b680e3 0x1212050c5d100b1 0x1b0c36740b18932 0x2f62ee80bc8167) (w 0x14a065c6a710ad 0x1af40f740538d6a 0x3e6360860a81a7 0x16d202dc5d900b5)))))) (q (q (q (q (q (w 0xb74048410585aa 0x4562eb8ade8123 0x6e2092c32306a1 0xf6405741458c46) (w 0x55e3508204815f 0xb3a0b6c5d91405 0xc8c273416f8bb2 0x10600680408373)) (q (w 0x1d7a0f5c6b70af1 0xb5c11841ef8176 0x83e36b8dc2840b 0x4d2090c7050241) (w 0x57c00141358cd2 0x57e2f584388007 0x114a016c6c90059 0x9ac02c421b8952))) (q (q (w 0x87e1368058843b 0x1620b8c17100b1 0x9dc02c422184c2 0x8a62e48058844b) (w 0x162118c5cb00b1 0x9e402c423585d2 0x8fe1318058846f 0x16203dc07b00b1)) (q (w 0x1d402c40818102 0x5ce0b9805880eb 0x162125c2ed00b1 0x69c02c41a18342) (w 0x6960d28058834f 0x1620d1c1a300b1 0x76c02c425385e6 0x7660ec805883b7)))) (q (q (q (w 0x1620f0c1e100b1 0x6d40d7405983ba 0x6c60da81b0835f 0x9f20c1c1b50305) (w 0x6d42e941dd836a 0x6d60da82f684ab 0xfd20bfc6bf02fd 0xb442c842618bae)) (q (w 0x156146805484c7 0x106a135c22503c1 0x22ea136c0a10102 0x8a40ed4273803e) (w 0x25c1b2852f02aa 0x31f204bc15102a6 0x1ccc0eb41518d96 0x1fd43d586cd071e))) (q (q (w 0x114c6c183110646 0x1d7c13685af05be 0x54441d801f0f4a 0x2141f18071029a) (w 0x25a0a9c3df07c2 0x9b204bc28f044a 0x53404b807107be 0x16f400f87a4812f)) (q (w 0x75c16f845283af 0xcbc00f87a5012e 0x2140388249003a 0x171200ec7c1010e) (w 0x7ba042c29105ce 0x1fc14784250856 0x167a00ec071003a 0x534315863f07be))))) (q (q (q (q (w 0x53411487bd07c6 0x21e3b5818280e3 0x6ca04bc23504d5 0xe120a6c24b0102) (w 0x8d40d98d7102e2 0x7be35a82b483af 0x87e10f823f03f5 0x1bca11fc3231a7d)) (q (w 0x28420e426b8016 0x8d456d426d8102 0x1b0c15f4275834a 0x1d4572427786d6) (w 0x364c076801c84f3 0x9f4027801c84fb 0x5c60b881d8809f 0x2282140c5e90435))) (q (q (w 0xb7416988b70476 0x27d40e98c748513 0xce2145c6b501c2 0x22e42d081290c72) (w 0x211c06988310312 0x42407388a3050e 0x103c02e81530816 0xa2c38188eb108e)) (q (w 0x29440c84fb04fe 0x31d40e986830cfe 0x4a202ec0d513ea 0x385464d41538622) (w 0x65a147c8fb1206 0x17d40be8a1702ce 0x54447e86a1071a 0x39c4518153051e)))) (q (q (q (w 0x23fc46680ad0212 0x29bc451410991f6 0x55412581891172 0x87c050819f00b2) (w 0x1a444e4890302b2 0x23ec42388fd0f06 0xa3e0d385a482cf 0x54448182810462)) (q (w 0x1274044812682a3 0x7b4085890304da 0x23f43c181670d22 0x1aec47d86a102a2) (w 0x174084883f00da 0x19fc341827f07ca 0x13ec052881903a6 0xccc482828b18ea))) (q (q (w 0x7c06a89f511d6 0xa3c4c640898e06 0x20fc04485ab0b7a 0x7c47d805d0212) (w 0x1c0c199890511d6 0x19fc05288190516 0x9fc1f281d30d06 0x3544fa8c7509f6)) (q (w 0x228c040827c80bb 0x17416682d305be 0x3ea02ec7030516 0x72044c8b902aa) (w 0x2eca084c0e901ca 0x3ec12588a3171a 0x3852085c0810112 0x3772093c5ab1a8e))))))) (q (q (q (q (q (q (w 0x240c01c80a10806 0x2c1f88127060e 0x20404483230216 0x23ac00f88fb01aa) (w 0x2e2168333120a 0x16f416f832308a5 0x71c14089028073 0xe445c85bd05be)) (q (w 0x16f416f82808113 0x228c1758acc8217 0x211c2298d830622 0xe445c85bd05be) (w 0x42c6a2810b1206 0xe445c808911fa 0x241400f88fb0016 0x17a005c05d0666))) (q (q (w 0x130c15d890d01ae 0x6445e385a707ae 0x39440c405f8aca 0x6247208a53003a) (w 0x1b2c41085c701be 0x16f402f88fd0806 0x23ec350871311fe 0x116447586bb003e)) (q (w 0x17424386430d6a 0x2c03f88b905ae 0x20412980fa80bb 0x1df40c140df81aa) (w 0xb9c0428291042a 0x37c02e88a307fa 0x17600586b5003e 0xf9415a869b0ebd)))) (q (q (q (w 0x1ad45d485e102b2 0x49e18383110bd2 0xf9434d829b0af5 0x49c272827f00a6) (w 0x38542f483070622 0x2c35a805d1206 0x23ec3508333120a 0x2412005c01f01aa)) (q (w 0x7c47d83330112 0x1a4205841480bb 0x1a663a83e90926 0x1b9c50684d303c9) (w 0xb7c19785b100d2 0x22e408589030e66 0x23ec48288fd0072 0x35640ae4069803e))) (q (q (w 0x1c64451838f00d2 0xe448188b90e66 0x17400f88fb0216 0x2c3fc8905065e) (w 0x19541e7405d8666 0x228c36682eb071e 0x22e44818d450e32 0xcbc47d803903ee)) (q (w 0x211c1998905003e 0x17602e800b0ff2 0x1ddc3bc81b10595 0xb9c148808501da) (w 0x1ad406d807f0d9a 0x228c5db805e80d3 0x240c2e388fd00d2 0x1a7c19488fb060e))))) (q (q (q (q (w 0xccc35d8905003e 0x1fe438988ff11d6 0x22e400582e101b6 0x17e2d5805d00fe) (w 0x1a42b28bc71145 0x2262de833311fa 0x134c1d9835f13c5 0x2ec3b782410dce)) (q (w 0x1814265866118ea 0x304c2f380890c56 0x10741f283e907f2 0x1f5c03e849d083e) (w 0x16f418384091206 0x241400f832911f6 0x22e4170805f0666 0x211c02e807f01b6))) (q (q (w 0x1d7202ec00b0ff2 0x28f406d405f85ae 0x2261838ac3017e 0x240c050826b0211) (w 0x2e04194805f0112 0x7c040890511f6 0x17400587f90666 0x2632093c8190b26)) (q (w 0x49e0938593003e 0x150a0a8c08101f5 0x1c20aec407034e 0x168434b807301ca) (w 0x57436587130e22 0xfc419a40738c56 0x294461284ad00e2 0x5441298a1f06be)))) (q (q (q (w 0x57404086cb0e26 0x1c603981890c56 0x131463a81cd14a1 0x1c434186b519d6) (w 0x57474f80730312 0x20419980eb1146 0x20640058e150c56 0x1b4402e85ab0d96)) (q (w 0x1ad20b3c12711fa 0x1cc03881890586 0x240c315815d1d3e 0xca407588a30112) (w 0x59c35d89050462 0x23ac19988fb1702 0x49c47e805f003e 0x17400587f91032))) (q (q (w 0x1d2414882ca80bf 0x784120820d1656 0x228c0d2824b029a 0xca4040813716da) (w 0x8c43658333120a 0x9ac5b740718ff2 0x5360408847024f 0x2cac0ac824103b1)) (q (w 0x3a7c06d86090346 0x92c00f88fb0102 0x59e0b983fc82bb 0x284481815d060d) (w 0x26345b688a3029a 0x2414194807111fa 0x23ec3fc81370666 0x2c02f805d003e)))))) (q (q (q (q (q (w 0x279405f830680bf 0x53674f80fa80e3 0x385403888a301da 0xcbc04081551206) (w 0x1fc3fc8333120a 0x197a0aec01f11f6 0x61c0c4821918d2 0x263413581e1033e)) (q (w 0x1ccc11280a111fa 0x20447d815d038e 0x2c47586bb003e 0x22e402e815500fe) (w 0x17a4220400b80be 0x109c7038c7480bb 0xdf46c1881911fa 0x27d40738cc11146))) (q (q (w 0x17cc0c487f91852 0x86c0de80cb065e 0x704127824508a6 0x1f5c74f883f1206) (w 0xb7c08585bd02c2 0x20403e806d00ee 0x1fc47f88cd00c2 0x2c1998905120e)) (q (w 0x22e4475801f11f6 0x23f4703850880bf 0x62468689030ff2 0x74085802d1b06) (w 0x394074815501a6 0x7c47d88ff01f6 0x1fe2036c07f05a6 0x1b405f80d50386)))) (q (q (q (w 0x23ac559881900be 0x2c4838333120a 0x532036c8b900fe 0x1b42de815501d2) (w 0x2c4838ab31032 0x7c47d8333120a 0x1b602f88b911d6 0x38544c681a5012d)) (q (w 0x25e47d85ab0b7a 0x61c0fd829703ad 0x7840d9821d0442 0x61a065c231034a) (w 0x5360f081b3043a 0x2bac48180a1024d 0x1fc42380cb11fa 0x14a41758333120a))) (q (q (w 0x2c48380eb1032 0x7c02f806d1146 0x1fe2093c8b911d6 0xb7c229832f0cd6) (w 0x228c1758097024e 0x241447d805f00da 0x22e403f8333003e 0x2064543890480bf)) (q (w 0x241c07588eb0666 0x15ca036c05f0016 0x8ac61485f306ea 0xaec1018679051a) (w 0xb5c56b898f04ee 0x25e36b86a106d6 0x381c4ab80bb0605 0xaec1428189024a))))) (q (q (q (q (w 0x94c35a836b04ee 0x285c2b78ac4824f 0x263426281270646 0x25c2d585bd1c2a) (w 0x23ac19989050dae 0xb5c00f88fb0d42 0x23fc466806d1146 0x1b602f800b120e)) (q (w 0xff2093cae504f9 0x36c14882e7010e 0x17c01c80770d6a 0x24140b5856b00da) (w 0x16f404b40878666 0xccc48280871146 0x241c47f88cd02d6 0x2e475805f0016))) (q (q (w 0x2e005808100d9 0x17e0d2822903c1 0x7410e807502e1 0x1a6434d829903f2) (w 0x9d407681a50d0e 0x1da41c1406d82aa 0x25e18d8e90810f 0x16820aec05b0875)) (q (w 0x69431c86990462 0x1b6365806d04ea 0x9346198cc313ed 0x25f406b841282d7) (w 0x159455487170722 0x15d206bc6d70d7e 0x59635385f502ca 0x28840de806304bd)))) (q (q (q (w 0xc6440380c102f2 0x58465981470656 0x18e1438acf0e32 0x61a0b8c15903b1) (w 0x6843174173842a 0x6c00e41798452 0x772008c011002e 0x39c02740178466)) (q (w 0x13e11a801b84f2 0xf3a0c3c15507a1 0xbe4008419f82aa 0x14c42ae41a1892a) (w 0x5400e41a389e6 0x42007c019001e 0x67a00ac4610a6e 0x61c02781db13ae))) (q (q (w 0x54114822502aa 0x2c200cccd5092a 0x6820cfc55b09e6 0x14d400841b18a6a) (w 0x67e0cf855e8387 0x14d40e3c5310021 0x15120e6c553033e 0x444515801508e6)) (q (w 0x72088c5710abe 0x2482035c06b00ea 0x97462341d7817a 0x25c08a81b883b3) (w 0x2b3c74e8cc283b7 0x7761908d1b0122 0x2040aa85a90965 0x87c02f41e18142)))))))) (q (q (q (q (q (q (q (w 0x35c4073839700d6 0x8a40d289450496 0x394035405f8c56 0x43c45b41ed81f6) (w 0x7e609b8b2a83ef 0x37606e8b0b0569 0x2f720eac72d03a9 0x51c40341fb88c6)) (q (w 0x51e35e82d9050e 0xb6c19380131771 0x116c0fd8400841b 0x8564f0848283f7) (w 0x131c293815d16c1 0x13dc3b8878f03f6 0x19ec0c58191031e 0xc5c4188a530cee))) (q (q (w 0x7ee03f889a82bb 0xc4a10cc2431705 0xc6c5f2421d850e 0x88613782bc843f) (w 0x162a115c07f1175 0xc8c081416b82d6 0xb74169889a8207 0x8d627c80108467)) (q (w 0x720dcc0bf0371 0x20426240d981b2 0xc8c53c42438142 0x1e634a8078848b) (w 0x1fea113c2270dd5 0x11d4744424f81aa 0x97e2aa841e84bb 0x2a4a136c00f11b9)))) (q (q (q (w 0x3c41c426f801e 0x9de007834084eb 0x342213ec00f1b59 0x3c303428b801e) (w 0xa3e00786e8851b 0x1e42077c00f01dd 0x3c0554293801e 0x48600781208157)) (q (w 0x309a108c00f0421 0x3c0ad4295801e 0x17e007805e82b7 0x1b2065c00f0195) (w 0x13f4008400f801e 0xa5e34084c080db 0x44214dc0b10609 0x1cf424c801f039a))) (q (q (w 0x9de13b896a8223 0x1b5c4ab842f0ded 0xa9e280860e853b 0x3792105c5ed0415) (w 0x1b940af864d09d2 0xaae2dd825b0902 0x9da064c0c901b1 0x1b6c50a40d98a16)) (q (w 0x32407d42779356 0xade39a81cc855f 0x40629081011b65 0xa8a0f0c73d03c1) (w 0x2442151c29f1d4e 0x1ec09342bf803e 0xb0e00f891280f7 0x2462162c0d503d9))))) (q (q (q (q (w 0x843fb42c78f62 0x135410f42c99006 0x22da04bc6a3012e 0x7f209dc8f70276) (w 0x1a8c1508e050cee 0x87e010892c83fb 0xa863518c430541 0x22ba003c00711f1)) (q (w 0x84c462406f80de 0xcb402182a0859f 0xb4c1438ea28087 0x8d628382348543) (w 0xb46351856d053d 0x228216ac13b11d5 0x3f211ec8b7047a 0xa6a07ecced0c6e))) (q (q (w 0x3a1c488429b814a 0x1a8c50b871902b2 0xb6e30188f085b3 0x23e2171c02105a9) (w 0x756199802103aa 0x67e0cf85530029 0xb9607e80a50021 0x42054c0a91b01)) (q (w 0x355414b80bb020e 0x2004083c5011ad6 0x1e140e342979046 0x14040838827054e) (w 0x13cc30742a79ad6 0x1f9437685390022 0x28400f82a7100a 0x1b214bcd6b052e)))) (q (q (q (w 0x7c30786ed09e6 0x10c0ed406d8142 0x41c3fd40438d46 0xfc400e41db9036) (w 0x2840358d6513ce 0x17a40dc830685d3 0x1a8c6a041b98646 0xbbe125801a85db)) (q (w 0x23e2178c5b911d9 0x100c00885ff0302 0x22840f08b15116e 0x20417780f70016) (w 0x2c43088f70486 0x2c43088f685e7 0xbce17988f485eb 0x60211bc23712bd))) (q (q (w 0xbcc477418181ee 0xbcc00f82f085e7 0x61c0b9801885e3 0x66112873d04f2) (w 0x3540a8417382aa 0x2b143fb88b702aa 0x61e36b85e900ba 0x3420e8c1d110c5)) (q (w 0x1fdc12585ad00ea 0x23b40c382d503a2 0x38cc45040d18512 0x23b40c382d501a2) (w 0x1143568af081a3 0x6e447b872d0dc2 0x23e447682890c86 0x64a022c00b01a2)))))) (q (q (q (q (q (w 0x11445b804f02aa 0x11617982f101a2 0xdf4275830104c1 0x206c37c81190bde) (w 0x17419782010882 0x1a8c36b8a7101ee 0x112068c2870d6e 0x2a1c4074045803e)) (q (w 0x34008826f031a 0x90c1748d650806 0x8a40408499162a 0xba2006c0450016) (w 0x2c00688af01ce 0x208a006c0450042 0x24a40758119950e 0x114010800d115a))) (q (q (w 0x61e1228ad2801b 0x13c45a8075024d 0x6444d407592f2 0x25e4389800b00ea) (w 0x22b402788c28033 0xba2006c00d0032 0x784408801981ca 0x15c400a8cd481cb)) (q (w 0x2acc07240158e7a 0x2c7198173118a 0x114010800d0e26 0x24a40c087ca81cb) (w 0x34022802101ca 0x396543881a801b 0x28a41b880eb1035 0xc8c0e581f30bd2)))) (q (q (q (w 0x20920b9c64301ee 0x1ec07587e10d52 0x840b988af0496 0x8220b9c2dd008a) (w 0x5ce022817306d6 0x60602780eb1021 0x60440782791b9d 0x69c0a6418192f2)) (q (w 0x226c13c80fb0192 0x25e404082310036 0x1c4c39f819e8037 0x9e4219414d8c86) (w 0x84321814d02aa 0x1f920a6c0450016 0x209402e80810cd6 0x840a6881b132a))) (q (q (w 0x6c5a78173008a 0x36006804502e6 0xec073806b0365 0x8a412581a500be) (w 0x1bb424a80108037 0x6c45885ff0e62 0x1ac0b8401b8452 0xb2c1428299053e)) (q (w 0xee41da824106be 0x1ec41187df0272 0xc8c12581a501d6 0x24ac49488ad0d96) (w 0x6e16e86a30036 0x5e43f1809b046d 0x1aac33f86830272 0x13cc10f88270976))))) (q (q (q (q (w 0x100c00880bb0bfe 0x236c58a82430192 0x2a02ec2dd0102 0x8400d805d0032) (w 0x66022800b001a 0x17668683f104bd 0x2c02fc19f0212 0x208c035c2310102)) (q (w 0x6c15c801916d2 0x2c00680210d76 0x6e200cc2dd008a 0xb7403788a516f2) (w 0x16ac02f401b8c86 0x18140e3405f8102 0x140437f87d919ee 0x336c3558e610272))) (q (q (w 0x2ddc040805f1036 0x842d58b7b0b72 0xbbc00d864305ba 0x35447089e480bf) (w 0x6e4412407b817e 0x17c418806b1036 0x64177801b050e 0x2c006802105ba)) (q (w 0x17e03a8019808a 0x17c44d82b71161 0x17e00c800b001a 0x231c20185ff0021) (w 0x2040f08b150486 0x2ddc15b868880d7 0x305c25f815280eb 0x201405c8501058a)))) (q (q (q (w 0x231c0388155065e 0xae4489892b043e 0x3ca04dc00b00ea 0x2dc069837900ce) (w 0x3544088129145a 0xc44122829b0a02 0x17a40388563073e 0x8445d88bf118a)) (q (w 0xb4c02282b90016 0x26c00587cb056e 0x6402f806b00ea 0x36022800b001a) (w 0x2fc06a82010fe1 0x3600f800c8033 0xb1c55981091039 0x2d0c091405f914e))) (q (q (w 0x9ac02f891b00da 0x12640508243083a 0x114005800d0f62 0x2df4038405f8102) (w 0xbbc453805f122e 0x3448482c70646 0x20741fb810880bf 0x229c1438b8d05da)) (q (w 0xb74191805f05de 0x17e022800d058e 0x207455982b71235 0x9e402788a70212) (w 0xb1c02f88bd02aa 0x36022800b001a 0x1324022c2ef1141 0x3202fc593001a))))))) (q (q (q (q (q (q (w 0x1ae2c980678992 0x256203ace3300bd 0x23e407e82351a1a 0xc8416e8d7d025a) (w 0x164c006832102ea 0x2ea05cc23100be 0x1bfc535869719da 0x23e411880b90fee)) (q (w 0x1c62dc80708173 0xd7c07e8a510021 0x1af40398189143e 0x90c365823100be) (w 0x2e4c40b40738c56 0x23d447c82dd00e6 0x2e447b832300e2 0x1ce02f801f11da))) (q (q (w 0x4bc09984031621 0x18ac17280a5187a 0x3f419d881681fb 0x23d412180730fee) (w 0x2e447b832300e2 0x164c00688f911da 0x8c400f805f05ba 0x1d42c9800d0992)) (q (w 0x1c60aa809c80bf 0x34264805f116e 0x3c47c40738b26 0x1cc03588a1116e) (w 0x3a4157400f80be 0x1ac02f88b680e7 0x1cc0a0881680eb 0x3c03a81550102)))) (q (q (q (w 0x32c450400f80d6 0x25e445b801f0102 0x3e02f806b001e 0x12e42ef803d0581) (w 0x52c470812b14c2 0x29c61f403d8622 0x1ae1698b6680bf 0x30fc1f88097010d)) (q (w 0x22fc16988110212 0x15dc0ca88c280eb 0x594463881100ea 0x230a03ac2730aca) (w 0x92439883e50d22 0x21e13987f1039a 0x80456780c1032d 0x59403a817d010e))) (q (q (w 0x231c31a82730aca 0xa1c16980f7117e 0x2240ed4075803e 0x21e00f86a3052e) (w 0x4740548bf7032d 0x30416980f70d46 0x29a04bc32313ca 0x25c1dc81df03fe)) (q (w 0x75c01480870182 0x1ec4f28b8d142e 0xa1c16980f70d46 0x8403380750646) (w 0x14c458f4029801e 0x2df403682430dda 0xa42d58e5d0b5e 0x7c00784c90016))))) (q (q (q (q (w 0x17a014c02100ce 0x200c4f28acf0182 0x1324005829b007a 0x1ec5c687d1104a) (w 0xb6c462892d057e 0xb4c07b80670052 0x26a014c021050e 0x7c00581e1056e)) (q (w 0xa626480290752 0x62402c82410851 0x5640508bf904d6 0xc8c0dc8a1711ea) (w 0x16bc14388b70102 0xa4477801f11da 0xf6169800f0d46 0xa1c3e880f703b9))) (q (q (w 0xc4409a405985a6 0x4f41b4867d06ba 0x9fc40b84a307ca 0xb24285827d14d6) (w 0x23dc0ea86ad00b2 0x1ce447888b7007a 0x7c47685af0aca 0xa1c22382d30d46)) (q (w 0x1c4007802911de 0x49c44d40298052 0xf6040802912f2 0x12645a181230839) (w 0x90c264800b00da 0x22c400d88ad0142 0x7c0108029001e 0xf6177803d0102)))) (q (q (q (w 0x24ca02cc2ef00dd 0x2a02fc8b1056e 0x13c02f40678992 0x36201ec03d0052) (w 0x15a459b404f8d5a 0x2ec1858b4506ae 0x295438e82070ca2 0xc8468d835f1762)) (q (w 0x1c2c395804f0fee 0x1ab445b82dd0d9a 0xf4022405f8dc2 0x47408940298052) (w 0x175c22285250a3e 0x72c5688ad7076a 0xf61b5832301ee 0x42439f80a100b9))) (q (q (w 0x1c4c01e8811033e 0x132411980810042 0xa4264800b1566 0x203c0c6833e807b) (w 0x90c24c84e5150e 0x6c19188ad15a2 0x1324005803d1136 0x1f9200dc01f0052)) (q (w 0x60201ecab301a2 0x784086803d037e 0x19ac264800d0016 0x6c1d4815500e6) (w 0x36040801f0052 0x840378e331189 0x6c0aa80728037 0x340378b4f104a)))))) (q (q (q (q (q (w 0xbbc01080290102 0x13342a5843e801b 0x72c5688ad7088a 0x23c407b806b06ba) (w 0xa4022836b0646 0x6e006800f088e 0xb4201ecb5510c5 0x14ac4f285f3015e)) (q (w 0x205c19784411272 0x19ac47680730fee 0xb4c143801f0102 0x1b5c00788f1088e) (w 0x6c45b81550052 0x21043fb4045801a 0x228411d80810cd6 0x6c45b8155008a))) (q (q (w 0x227200dc00d0052 0x3e0078029088e 0x1cc40b851708a9 0x3c45b82d502aa) (w 0xa438982d30102 0x6c02c800d0036 0x3e28e8454801b 0x1f9200dc2230019)) (q (w 0x84412402980c6 0x2abc1634045902e 0x1c6202cc00d05be 0x23dc476827d07aa) (w 0x311202ec01f001a 0xb6403d88e11582 0xb7c02c805d0042 0x218447a4059801a)))) (q (q (q (w 0x7d402c804480bb 0x1bc00681b5059e 0x23dc0fb88f880b3 0x340a0806b8992) (w 0x63c069406d8752 0x13743fb81610546 0x3dc351801f04fa 0x23dc143800d05be)) (q (w 0xb6c00680b30992 0x34035806d008a 0x1ae02c83a900de 0xb24036c0d5020d) (w 0x1c401682be80e3 0x2c16d8b4f008a 0xb7c1d482d505c6 0xadc10f402d801a))) (q (q (w 0x1ac00582d5005a 0xb603780590752 0x1c6402cc01f11d9 0x132400688b70646) (w 0x1ae2a38933005a 0x23b417683f712b1 0x40c191803906d2 0x3416f86a3116e)) (q (w 0x232c3fd4071850e 0x3ec00e80370492 0xc05680c1182e 0xd9c1b08a1702b2) (w 0xc8c11f807b0072 0x3416f86a30206 0x61a039c00b0dde 0x37dc01b80f50492))))) (q (q (q (q (w 0x1d65a7881101f6 0x22ec05b81530e31 0x2ac60b86b101e6 0x340da87f10a02) (w 0xa03dc0190016 0x1ec10081470182 0x4b4516817d06f2 0x1cc14386e301ee)) (q (w 0xb7c05e806b00e2 0x2e7c016800d036a 0xdc46588ba8007 0x37dc14080f1006a) (w 0x20442bb80fb1186 0x6403a88c70006 0xa1c10e807100e6 0x1a8c5cf80bd036a))) (q (q (w 0x2c016800d05be 0xe4049400380d6 0xb400680031136 0x164085800c8007) (w 0x99200cc943000e 0xfac6258c3d08b2 0x42c10d83110be6 0x1bfc4768aaf0e32)) (q (w 0x1b5c0bd80f7003e 0x1da43d987710fee 0x23c405988410542 0x205c00682df043a) (w 0xa0447640198032 0xd600682df003e 0x661d48019000e 0x6201bc01f1035)))) (q (q (q (w 0x2d343fb40198992 0xd447688f500c6 0x3416f80f7003e 0x23c400c800b0752) (w 0xdc5a68028806b 0xb7c07b810d002a 0x6400583a9001a 0x2472014c035169e)) (q (w 0x2c014881f002a 0x5601a8b4f0032 0xa600f824f03b5 0x8040a380c104c5) (w 0xa1c16f86e301ee 0xa045a78029001a 0x1ae005800d05be 0x2f5c272850f1a05))) (q (q (w 0x540358be31812 0xd400c800b0d46 0x33540d882c2802b 0x2012035c10d0e7a) (w 0x9c4133828d056e 0x18c18883cd04f6 0x434035873d0e32 0xb7c07b8a2d06be)) (q (w 0x6400583a9001a 0xb40018015006a 0x6dc0d04035973e 0xd4492891d0e6a) (w 0xc00a80190016 0xb0a01acb9f005a 0xd41408015056e 0x64005800d05be))))))))) (q (q (q (q (q (q (q (q (w 0x560168b9f0006 0x14422940199266 0xb7c00c8093169a 0xc01686ef001a) (w 0x24a001c015115a 0xb400a80030502 0x23d2001c00d05be 0x2ab4113401585ea)) (q (w 0x282418f83e508b2 0x9fc05d808d01c6 0x29ac37f804503ca 0xb7c35b827d0a16) (w 0x3ac0224019801a 0x1fdc01ac813005b 0xc15c823d0032 0x23dc00f84dd11ee))) (q (q (w 0x1c9c02f40198016 0x50c19083b506be 0x1c087804f0fee 0xb7c47a801911f2) (w 0x2c47b8003001a 0x13e37a85ac8033 0x1c543b386470131 0x227c33b876d152e)) (q (w 0xc15c8cb3138a 0x340b082df0d6e 0x17e175854880a3 0x96c041811f0415) (w 0x17c3ea86e50556 0xbc1bf8051017e 0xc07b808d0a3a 0x22dc0b086a311e2)))) (q (q (q (w 0xb400686b70eb6 0x7c26e804f0fee 0xb600588f70006 0x13740d68aad058d) (w 0x7c34b80bb07ca 0x29ac37f84f50972 0x142c06a86ad001a 0xb447c80030592)) (q (w 0x1372017c01911ee 0x1d6c017404f803e 0x6401688f903ee 0x6647b800d0016) (w 0x9240e980410b59 0x13fc356800301aa 0x349a016c01911ee 0x7f2017cc931d2a))) (q (q (w 0xbc05f80c9008e 0x1f540ce81e509ba 0x1adc409801b008a 0x23c400682df01ee) (w 0x151c00a88f709fe 0x4ec01687f70642 0x7e4022401b8032 0x1fdc00d88f9077a)) (q (w 0x4ec00a8259005a 0xc00680190a8e 0xb7c061401991ee 0x6e00c8323001a) (w 0x16b41f884970e05 0xc3fb801b0faa 0xc175885c8037 0x2c00d87f7116e))))) (q (q (q (q (w 0xb61fb85ac8037 0x23b2017c0390019 0x64124802f005a 0x151c11d88b70fee) (w 0x23b200dc0030036 0x64006801f0072 0x644208006805b 0xc45b823b0036)) (q (w 0x1c59c8058800f 0xcbc00682df005a 0x19c003c0190036 0xc3df82108033) (w 0xb600c82c90037 0x6dc24a81a30021 0x178c014402f8e62 0x7c19182df0fb2))) (q (q (w 0x64016800d0072 0x4541d781988083 0x83c606881b088a 0x1b5c0e58a3915a2) (w 0xbc2ac89130a1e 0x243c2808041093e 0xb7c00f87fb049e 0xe419183a90042)) (q (w 0x3400386bb0032 0x6c00c4039805a 0x6c00f85028037 0x341d4802d0072) (w 0x3b403b801c805b 0xe617580e7024e 0xc016801b0fe2 0xbc01a821e8037)))) (q (q (q (w 0x8446289290932 0xc019801b000e 0x304408a402d8032 0x13bc021811b1202) (w 0x1aec2208ad1041e 0xcbc00682df000e 0x14c46b58010806b 0x1b540488723017e)) (q (w 0x22c3d685f70cee 0xd7c1b6824d0e9a 0xdc6cc81f906c6 0x840eb87310aee) (w 0x9cc01a82c30d9a 0xcbc00c84530066 0xb7c003801b005a 0x243a00cc003001a))) (q (q (w 0xcbc2298019003e 0x6c00682df005a 0x124060802a8033 0x175446b815f0382) (w 0xb7c1908259148e 0x2312015c00d02c2 0xc15f802b0072 0x6400d80070042)) (q (w 0x7e40758036800f 0x64229800304b2 0xb7c00d8007065e 0xe41394019801a) (w 0x1c19784530032 0x6c00682df0006 0x1e24f802e8007 0x3400185bd009d)))))) (q (q (q (q (q (w 0xc2de80588033 0xae264801b801a 0x9ca016c7311b35 0xb416185e50222) (w 0x236c24c80c91ad6 0x16ac00f8ae713e2 0xc2de8019057e 0xbe015800b001a)) (q (w 0x35ac0168a870585 0x126407580c9006e 0x7c57389f111b6 0xbc049803304e6) (w 0xafc00d802b0016 0x16f42df85ab0032 0x1132001c00d0006 0xdac3a083b7101a))) (q (q (w 0x3600185470e26 0x3200cc617089d 0x8447a821304b2 0xa140ac81ee801b) (w 0x1bac0c589fd0376 0x80c1888317044e 0x263c2ec8e350b12 0xdac36b82b9016a)) (q (w 0x317a00dc0030d3e 0x2d41b48ce302ba 0x13ac080402b8572 0x7c4695402d894a) (w 0xbe36b8c351822 0x2b4a01ac4ef1449 0x11fc5a940379666 0xc28080528073)))) (q (q (q (w 0x10e00182528083 0x22da022c5b718cd 0x722023c00300fe 0x126001884901c2) (w 0x8bc3a985510cc9 0x100c70381af0472 0x13e316848b11b6 0xc15940518022)) (q (w 0x17e00182b080a7 0xab2031c0030569 0xc070406b8006 0x1ce001816880e3) (w 0x1ad203ac0030d5d 0xc14840778006 0x206001835280f7 0x1d2a041c0031321))) (q (q (w 0xc4d040878006 0x246001874e811b 0x1d7a049c0031375 0xc3b540978006) (w 0x276001879c8137 0x1fa050c0030f5d 0xc13a407f8006 0x2a6001884c814f)) (q (w 0x1e7a056c0031345 0xc00240af8006 0x2ce00183fc800b 0x106205bc0030c01) (w 0xc06d40b98006 0x2f600182e68177 0x1ffa05fc0030525 0xc19e40c18006))))) (q (q (q (q (w 0x32e00181208187 0x4a063c003018d 0xc0ad40138006 0x216001808481a3) (w 0x1a2069c00301bd 0xc0f740698006 0x366001816681ab 0x7ea06dc0030455)) (q (w 0xc06e40df8006 0xe001821881bb 0x422070c3690575 0xc9c0f140e39652) (w 0x162456b898f062e 0x3a6142806281cf 0x1b0c0c584d71b75 0x91c3b840ed86d6))) (q (q (w 0x33ac00840f184a2 0x22dc28b83a481e7 0x3d647587131142 0x127420f83f10211) (w 0x1f5407dc07d0b8e 0x24c6c288ef0e1a 0x228407182d711ea 0x3d600580f5116e)) (q (w 0x4c04283110079 0x22dc07a803d8bb6 0x3e16b800e81eb 0x139400683db11ed) (w 0x190c071828b0126 0x205c00f80bb11da 0x3d445082d7001e 0x16b2006c8b70016)))) (q (q (q (w 0x2141888bb901b2 0x3445b85db0026 0x36264807f01ea 0x6bc06a81e90305) (w 0x121c007ce410196 0x28411a8e070806 0x7c346868f0976 0x12ac1f480f28127)) (q (w 0x21e04384b90d2e 0x121c34c8c61001d 0x8d4703840319d6 0x3e00f8093010e) (w 0x2442043c09b0305 0x2a049c01f09ba 0x7b440d400d801a 0x2ec06d8043150e))) (q (q (w 0x13c58f409b803e 0x2ec2e380b70516 0x2b6440d801f0172 0xae41b58e351212) (w 0x3404d80db121e 0x13e00f809300b2 0x13c45280eb01c9 0x7c02c80db0126)) (q (w 0x27c27b829c809f 0x342a38d990a46 0x1664c785d915ae 0x1dc038804300bd) (w 0xc4433e82850fee 0xfec21f8795099e 0x1764310803f00b2 0x16bc0a2898f15ae))))))) (q (q (q (q (q (q (w 0x3dc00685470aca 0x1b5c1b586a10d6e 0x1dc02180aa80b3 0xca4478858880bf) (w 0x3dc02c805f0fee 0x13c1b5805d000a 0x1544fe4059801a 0x263c2328191028a)) (q (w 0x16f40d4836b15ae 0x35202ac04f0dae 0x27f40ac8071050a 0xca40c581bb0fee) (w 0x162407383b10622 0x17640d48055005e 0x1b5c02c85bd131e 0x341b5805d000a))) (q (q (w 0x52017c04f01ee 0x49456940558a8e 0x228403d80bd01a2 0x3403b802f00aa) (w 0x324136402f808e 0xbc2ed804680ab 0x16603b80aa805f 0xca41da813f0619)) (q (w 0x843f288250176 0x176017836b1b42 0x17e4078a8700dd 0x34404284430009) (w 0xbc02e805f0042 0x24e05d81ec80bb 0x10c06980e300b9 0x37c06c88b4813f)))) (q (q (q (w 0x1404988111566 0x27c050c07f0426 0x1204fc043005e 0xd2064c54705c6) (w 0x8400240358be6 0x6a069c02f0197 0x13c2de8d2b0a4a 0xdc145401b805e)) (q (w 0x3405d86ef020e 0xbc05d801b00be 0xde04f80d3017a 0x38c006805900b9) (w 0x2f40714037806e 0xdc064800c80b3 0x32603f881080bb 0x58c0de80251391))) (q (q (w 0x1dcc3b887890012 0x55c06287a917da 0x2c240a2803f0322 0x13c35085bd0aca) (w 0x2636b802f0d82 0xa2a01fc07f0fe1 0x22f46b585c700a2 0x14603f80bb0172)) (q (w 0x142062c07f117d 0x37c55980c90012 0x174017809f001a 0x2aa004c03701ee) (w 0x35a028c077017a 0x342069c56502ae 0x5b422c803306f6 0xddc718802d01a6))))) (q (q (q (q (w 0x3dc006852901f2 0x1b042de8035018a 0x322016c04f005e 0x14401f802d00b2) (w 0xdc04f800d0012 0x85c0c1400980ba 0x7c0438052805b 0xd605d81508067)) (q (w 0x34004899d059a 0x10c04981188013 0x2ec20682d70036 0x215200dc009005e) (w 0x2f401bc0d1024a 0x103400d88ad00f6 0xbc03b804f0d42 0x2600487cb0012))) (q (q (w 0x1e406e802d00c5 0x10c03880af038a 0x20403a80090c86 0x7c002800d0a0a) (w 0x2432180488037 0x1fdc002801b0152 0x96401888a08037 0x6c0048043005b)) (q (w 0x6600c8008805f 0x126c06384cb0039 0x8c43ea83110182 0x244778b6b16aa) (w 0x228200ec00d06e2 0xb409b801d0032 0x1d4004801b005e 0x42200cc817000a)))) (q (q (q (w 0x1c40e2807901ba 0x343fb80810a0a 0x7c03a80090c86 0x10da00dc019000a) (w 0x19b405186dd0c3a 0x35542878533130e 0x24321800d0ab2 0x3a6c0bb401d86d6)) (q (w 0xd542018095082e 0x1f5403e849b003a 0x1b143d38325062a 0x38d447888ef01da) (w 0x1c4c071804304b2 0x1407b80090752 0xdac00d81170032 0x2c8a00cc8a1001a))) (q (q (w 0x17a45128ad709ca 0x1bbc39f836b11da 0xea400486430032 0x228400f800d0e26) (w 0x2ccc5f04019807a 0x662ed80188037 0x763a6876100e5 0x32c00cc019008d)) (q (w 0xb404d8018805b 0x40cd89fc805f 0x30142b9801d0cf2 0x176430f8c2906ea) (w 0x263c56b8317064e 0x17a42dc8a250396 0x73c34f86d70032 0xbc1b5802d0012)))))) (q (q (q (q (q (w 0xc5c02b8038803b 0x143c28f8c5f076e 0x263c56b82830c3e 0xdac00e85bf04b2) (w 0xea439f8019001a 0xb437780090c86 0x41c02f401d8e26 0x28a40e58b3300e2)) (q (w 0x6400680b5003a 0xb437780090c86 0x20c035401d803e 0x4013808e8063) (w 0x193c24183e7004a 0x1e8c3ac8cc10756 0x13dc3b882a90f12 0x151c2538bf3180a))) (q (q (w 0xc9c18b869f001a 0x17a436b8dd1150e 0x16e400c86c1005a 0x56401840018012) (w 0x13c418883290002 0x16e45128cf50396 0x24125802f0bd2 0xb436b80190d82)) (q (w 0xc2000c01d0026 0x1d9c04c8159017a 0x28c43bf817f0eda 0xc441948317186a) (w 0x16fc12c820d0772 0x7415c80130002 0x1a7c37780190012 0x36c000c01f005a)))) (q (q (q (w 0x234050401d803e 0x1b406440258032 0x37c0f58ab3007e 0x2d400c800d018a) (w 0x400e8009005a 0x6618880848003 0xb4004801d17c2 0x2ac00d40018002)) (q (w 0x1bbc00488a500ee 0xb5c00682cd005a 0xda004c01f0002 0xb34016869f00ee) (w 0x26004807b0002 0x4006899d0049 0x14ec05340018012 0x27414a82350022))) (q (q (w 0x132004c70b0e56 0xd2006c7690002 0x1fc463401b8086 0x9618e845c803b) (w 0x205a013c0010309 0x22dc47a800901c2 0x1fc010801b0322 0x171c0074009800a)) (q (w 0x6c47a88ef0176 0x1fc58380090042 0x6c013800500ee 0x7c5df400980de) (w 0xd9c1b0800c801f 0x15940c883d70576 0x3600d85bd11e2 0x39040d7822f01fd))))) (q (q (q (q (w 0x23bc2e38e070806 0x11642438631001a 0x22dc0e986ff0022 0x1a9458386ef00ee) (w 0x6c00f8b9f00e2 0x3622f800f0992 0x3ec13b8bb711dd 0x1be43ea85f30db2)) (q (w 0xd9c12b8817054a 0xed41dc8b6d1202 0x1fdc32d814309da 0x6c35288f511e2) (w 0x22dc005800f01ee 0x24583800d0992 0x1fc00d800b004e 0x2ca401940099266))) (q (q (w 0x1dc05d800d817a 0x26004801b00f6 0x3e0348ac10065 0x4c43f180ef04b9) (w 0x1040618205051e 0x231c03b82a7019a 0x2e405b801100fe 0x6c00080b31162)) (q (w 0x186432c826a805b 0x321c03e80fb1bbe 0x2db420488270fc6 0x87c01688050652) (w 0x231c00888f91162 0x1fc05b80b90166 0x267401d892b015a 0xb600d80010012)))) (q (q (q (w 0x2dc05881c304d1 0x15dc0ba402f8172 0x23d445b865b0fee 0x242a388a1002a) (w 0x5c23c401580fe 0x25c309840f0cc6 0x18c437689490746 0x1cc400385770116)) (q (w 0x4429a80b100fe 0x7c00d80b9016e 0x42412a826a800f 0x10243ef807d0bfa) (w 0x20041948b6d1046 0x1400388c3115a 0x2dc00880150042 0xbc05c807f133a))) (q (q (w 0x7c00d802d0012 0x1c03d800c800f 0x1e00d80bb00ee 0x2603b837b0821) (w 0x36000803b0165 0x5aa00ac0010039 0x1e3c3c6875700ca 0x2edc011804b07fe)) (q (w 0x1141eb83c31792 0x1a8447882e10322 0x5e00f801b11da 0x179c30a80cf029d) (w 0x6c37083bf03b2 0x17f4325828a803b 0xc441af801d0faa 0xb240a183b9076e)))))))) (q (q (q (q (q (w 0x964321800504fa 0x1b2c05d82e10b7e 0x17f4008401d8036 0xefc05286ff0faa) (w 0x7404485e90cb6 0x34d440b801711de 0xea445088ed0d42 0x2e7c17085bf04b2)) (q (w 0x2c264801f0036 0x6a005c027000e 0x641dc40178b7e 0x4c00382590033) (w 0x2e005801b05c2 0x1dc05d80bd001d 0x209a007c01b00f6 0xac008873f190e))) (q (q (w 0x2e405b821f0042 0x3445888f90d42 0x5c32189251226 0x2c4ce83a9000e) (w 0x7600f801b0002 0x2447168d3303cd 0x13fc46f80550dc2 0x9e00f80770e5a)) (q (w 0x2ec017865b060d 0xb600f801711da 0x1394014863b0005 0xfe405f81490d8e) (w 0x8c135841d06b2 0xf0c082802b00c2 0x95412c80170322 0x1ae43bf86430b26)))) (q (q (q (w 0x2e405880b7133a 0xe00f80010036 0xc4528b33060d 0x2e0400b80bb005e) (w 0x190c2c98255004e 0x14016801b003e 0x164c12a83a9004e 0x3c00f801b0c86)) (q (w 0x1ae412a801d004e 0x2c00386430b26 0x72001c01f0036 0x1d8a006c00d0a32) (w 0x2c3c3ec400f803e 0x100c31b87251036 0x229448487fb0056 0x400d801f002e))) (q (q (w 0x62c2728220803b 0xc5c0b7805b0ab2 0x17a42478b33064e 0x116429a801d0112) (w 0x2dc01780b10022 0x6c4ce80170172 0x2e7c016877f0002 0x3c5c080050752)) (q (w 0x3e00f801b0c86 0x96400780130031 0xc005899d000e 0x11a001c01b001a) (w 0x52005c00300ce 0x95471b400d805e 0x190c2c9838d1792 0x3e00f801b002e))))) (q (q (q (w 0x16c3cb82150c91 0x5c123825b01e2 0x4600d80010bd2 0x6ec15e815901d1) (w 0x6ac02d818b045a 0xcc422c800f0022 0x22400480b10622 0x1dc03f80bb0172)) (q (w 0xfc0128547018a 0x1aec005899d001a 0x1c2f486a1002e 0x11c010800501b6) (w 0x7c000801b0006 0x21418880888003 0x267406d8007002e 0x7c00d800301be))) (w 0x84002800b0002 0xc06d86a1008e 0x3e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h75 h76 h80 h100 h106 h107 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2740175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3957,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),(R Z1788 u36 36),Z2792⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4034,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1231,Z2031,(R u121 Z2931 121)⟩,⟨⟨Z622,Z4136,Z622,Z622⟩,(R Z1470 u157 157),(R u106 Z2368 106),Z3200⟩,⟨Z930,Z1574,Z2580,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨(R Z400 u80 80),(R Z4055 u107 107),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1311 u154 154),Z2061,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z707,Z4158,Z707,Z707⟩,Z1512,Z2395,Z3259⟩,⟨Z969,Z1599,Z2642,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3997 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u37 Z1910 37),Z2858⟩,⟨⟨Z465,Z4074,Z465,Z465⟩,(R (R Z1365 u11 11) u155 155),(R (R u106 Z2169 106) u108 108),(R u57 Z3011 57)⟩,⟨Z792,Z1536,(R Z2431 u107 107),(R Z3315 u124 124)⟩,⟨(R Z1015 u148 148),Z1643,Z2674,Z3868⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,Z1213,(R u37 Z1969 37),Z2908⟩,⟨⟨(R u106 Z504 106),Z4096,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u60 Z1412 60),(R u101 Z2322 101),(R u121 Z3132 121)⟩,⟨Z898,Z1554,(R (R Z2487 u80 80) u108 108),Z3488⟩,⟨Z1040,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3962,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),Z1810,Z2796⟩,⟨⟨(R Z296 u69 69),(R Z4040 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),(R u100 Z2044 100),(R u121 Z2935 121)⟩,⟨⟨Z651,Z4141,Z651,Z651⟩,(R u85 Z1482 85),(R u106 Z2373 106),Z3206⟩,⟨Z936,Z1583,Z2589,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u101 Z1892 101),Z2832⟩,⟨⟨(R Z404 u80 80),Z4059,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1325,(R Z2086 u42 42),(R u57 Z2955 57)⟩,⟨⟨(R Z720 u80 80),Z4163,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1516,Z2401,Z3263⟩,⟨Z980,Z1606,Z2646,Z3752⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1190,(R u101 Z1933 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4083 u107 107),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u75 Z1377 75),(R u60 (R u44 Z2229 44) 60),(R u57 Z3015 57)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1540,Z2437,Z3321⟩,⟨Z1021,Z1654,Z2680,Z3900⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4019,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1218,(R u101 Z1986 101),(R u57 Z2915 57)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4102,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,Z1425,Z2333,(R u121 Z3144 121)⟩,⟨Z904,Z1559,Z2537,Z3517⟩,⟨(R u85 Z1060 85),(R u106 (R u100 Z1749 100) 106),Z2764,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R u100 Z1854 100),Z2803⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,(R u121 Z1265 121),(R u100 Z2048 100),(R u121 Z2939 121)⟩,⟨⟨(R Z668 u69 69),Z4146,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1500,Z2383,Z3210⟩,⟨Z945,Z1587,Z2593,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3985,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u101 Z1898 101),Z2840⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4064,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,Z1337,(R u106 Z2150 106),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R u75 Z768 75),Z1520,Z2411,Z3298⟩,⟨Z985,Z1620,Z2651,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,(R u101 Z1938 101),Z2887⟩,⟨⟨(R u76 Z496 76),Z4087,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1396,(R Z2299 u173 173),(R u60 (R u44 Z3060 44) 60)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1544,Z2464,Z3328⟩,⟨Z1028,(R Z1658 u80 80),(R u100 Z2692 100),Z3904⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4025,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1223,(R u101 Z1997 101),(R u57 Z2922 57)⟩,⟨⟨(R u75 Z555 75),(R Z4127 u107 107),(R u75 Z555 75),(R u75 Z555 75)⟩,(R u76 Z1432 76),(R Z2351 u42 42),Z3167⟩,⟨Z921,Z1563,Z2560,Z3524⟩,⟨(R u85 Z1065 85),(R u106 (R u100 Z1753 100) 106),Z2768,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u100 Z1867 100),Z2812⟩,⟨⟨Z346,Z4049,Z346,Z346⟩,(R u121 Z1277 121),(R u100 Z2054 100),(R u121 Z2943 121)⟩,⟨⟨Z678,Z4152,Z678,Z678⟩,Z1506,Z2389,(R (R Z3234 u64 64) u191 191)⟩,⟨Z957,Z1595,(R Z2616 u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),(R u37 Z1906 37),Z2850⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4070,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1341,(R (R u106 Z2165 106) u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z785,Z1529,Z2418,Z3305⟩,⟨Z995,(R (R Z1632 u64 64) u160 160),(R u60 Z2658 60),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,Z1958,Z2903⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4092,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u60 Z1403 60),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨Z883,Z1548,(R (R Z2483 u80 80) u108 108),Z3388⟩,⟨Z1036,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3910⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4029,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1227,Z2009,(R u57 Z2927 57)⟩,⟨⟨(R u76 (R u75 Z599 75) 76),(R Z4132 u107 107),(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,Z1447,(R u106 Z2361 106),(R (R Z3181 u64 64) u190 190)⟩,⟨Z926,Z1570,(R Z2566 u178 178),Z3602⟩,⟨(R u85 Z1073 85),Z1765,Z2777,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1080 21),(R u100 Z1797 100),Z2793⟩,⟨⟨Z261,Z4035,Z261,Z261⟩,Z1232,(R Z2033 u36 36),(R u121 Z2932 121)⟩,⟨⟨Z645,Z4137,Z645,Z645⟩,(R u85 Z1475 85),Z2369,Z3203⟩,⟨Z932,Z1577,Z2583,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3977,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u101 Z1889 101),Z2824⟩,⟨⟨(R Z401 u80 80),Z4056,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1312 u154 154),Z2064,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z715,Z4159,Z715,Z715⟩,Z1513,Z2398,Z3260⟩,⟨Z970,Z1600,Z2643,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R u37 Z1911 37),Z2859⟩,⟨⟨Z476,Z4075,Z476,Z476⟩,(R (R Z1366 u11 11) u155 155),(R u44 Z2172 44),(R u57 Z3012 57)⟩,⟨Z793,Z1537,(R Z2433 u107 107),(R Z3316 u124 124)⟩,⟨Z1017,Z1647,(R u100 Z2676 100),Z3897⟩⟩,⟨⟨⟨Z147,Z4016,Z147,Z147⟩,Z1215,(R u37 Z1970 37),Z2909⟩,⟨⟨(R u106 Z505 106),Z4099,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1421,Z2325,(R u121 Z3137 121)⟩,⟨Z899,Z1556,Z2488,Z3491⟩,⟨Z1041,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1102 u150 150),(R Z1817 u107 107),Z2797⟩,⟨⟨(R Z297 u69 69),Z4041,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1245 57),Z2045,(R u121 Z2936 121)⟩,⟨⟨Z654,Z4142,Z654,Z654⟩,(R u85 Z1487 85),(R u106 Z2374 106),Z3207⟩,⟨Z941,Z1584,Z2590,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R u101 Z1894 101),Z2837⟩,⟨⟨(R Z405 u80 80),Z4060,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1331,(R u121 (R u106 Z2096 106) 121),(R u121 Z2977 121)⟩,⟨⟨(R Z723 u80 80),Z4164,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1517,Z2402,Z3292⟩,⟨Z981,Z1608,Z2647,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1191,(R u101 Z1934 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z491,(R Z4084 u107 107),Z491,Z491⟩,Z1389,Z2276,(R u121 Z3036 121)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1541,Z2439,Z3322⟩,⟨Z1022,(R Z1655 u80 80),(R u100 Z2683 100),Z3901⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4020,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1219,(R u101 Z1987 101),(R u57 Z2918 57)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),(R Z4124 u107 107),(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u76 Z1426 76),Z2339,(R u121 Z3150 121)⟩,⟨Z906,Z1560,Z2541,Z3519⟩,⟨(R u85 Z1061 85),(R u100 Z1750 100),Z2765,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u100 Z1856 100),Z2804⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R u121 Z1268 121),(R u100 Z2049 100),(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4147,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1501,Z2385,Z3211⟩,⟨Z946,Z1588,Z2594,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1158 85),(R u101 Z1901 101),Z2841⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4065,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1338,(R u106 Z2161 106),(R u121 Z2981 121)⟩,⟨(R u75 Z769 75),Z1521,Z2412,Z3299⟩,⟨Z986,(R (R Z1628 u64 64) u160 160),(R u60 Z2652 60),Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,(R u101 Z1939 101),Z2888⟩,⟨⟨(R u76 Z497 76),Z4088,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u60 Z1398 60),(R u101 Z2304 101),(R u60 (R u44 Z3072 44) 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1545,Z2469,Z3351⟩,⟨Z1029,Z1659,(R Z2695 u124 124),Z3905⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4026,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1224,(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨(R (R u75 Z564 75) u107 107),(R Z4128 u107 107),(R (R u75 Z564 75) u107 107),(R (R u75 Z564 75) u107 107)⟩,(R u76 Z1434 76),(R u106 Z2356 106),Z3178⟩,⟨Z923,Z1565,(R Z2562 u178 178),Z3525⟩,⟨(R u85 Z1066 85),(R u100 Z1754 100),Z2770,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R (R u100 Z1868 100) u108 108),Z2813⟩,⟨⟨(R Z352 u69 69),Z4050,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,(R u100 Z2055 100),(R u121 Z2944 121)⟩,⟨⟨Z684,Z4153,Z684,Z684⟩,Z1507,Z2390,(R (R Z3235 u64 64) u191 191)⟩,⟨Z959,Z1596,(R Z2618 u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u37 Z1907 37),Z2851⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4071,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R Z1362 u11 11) u155 155),(R (R u106 Z2166 106) u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z786,Z1530,Z2424,Z3306⟩,⟨(R Z1011 u148 148),Z1634,Z2660,Z3825⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4010,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1201,(R u37 Z1959 37),Z2904⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4093,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1405,(R u101 Z2313 101),(R u57 Z3112 57)⟩,⟨Z894,Z1550,(R (R Z2484 u80 80) u108 108),Z3412⟩,⟨Z1037,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3911⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4030,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1228,Z2011,(R u57 Z2928 57)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4133,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,(R u21 Z1449 21),(R u106 Z2362 106),(R (R Z3182 u64 64) u190 190)⟩,⟨Z927,Z1571,(R Z2567 u178 178),Z3608⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1782,Z2778,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3960,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),(R u100 Z1798 100),Z2794⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,Z1235,(R u100 Z2042 100),(R u121 Z2933 121)⟩,⟨⟨Z647,Z4139,Z647,Z647⟩,(R u85 Z1478 85),Z2371,Z3204⟩,⟨Z933,Z1580,Z2586,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u101 Z1890 101),Z2829⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,(R Z1313 u154 154),(R u57 Z2076 57),(R u57 Z2951 57)⟩,⟨⟨(R Z718 u80 80),Z4160,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1514,Z2399,Z3261⟩,⟨Z971,Z1603,Z2644,Z3703⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z1188,(R u37 Z1913 37),Z2862⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4077,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u75 Z1373 75),(R u44 Z2175 44),(R u57 Z3013 57)⟩,⟨Z797,Z1538,(R Z2434 u107 107),Z3317⟩,⟨Z1019,Z1650,Z2677,Z3898⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4017,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1216,(R u37 Z1972 37),Z2910⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z4100,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,Z1422,Z2329,(R u121 Z3138 121)⟩,⟨Z901,Z1557,(R u57 Z2490 57),Z3500⟩,⟨(R u21 Z1049 21),Z1712,(R u101 (R u85 Z2746 85) 101),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u100 Z1845 100),Z2798⟩,⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1248 57),Z2046,(R u121 Z2937 121)⟩,⟨⟨(R Z665 u69 69),Z4143,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1488 85),Z2379,Z3208⟩,⟨Z943,Z1585,Z2591,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1895 101),Z2838⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,Z1335,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,Z1518,Z2404,Z3293⟩,⟨Z982,Z1609,Z2648,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u101 Z1936 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u106 Z492 106),Z4085,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1394,(R u37 Z2278 37),(R u121 Z3038 121)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1542,Z2450,Z3325⟩,⟨Z1026,(R Z1656 u80 80),(R u100 Z2685 100),Z3902⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4021,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1221,(R u101 Z1995 101),(R u57 Z2919 57)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),(R Z4125 u107 107),(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,(R u76 Z1428 76),Z2345,Z3155⟩,⟨Z908,Z1561,Z2548,Z3521⟩,⟨(R u85 Z1062 85),(R u100 Z1751 100),Z2766,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R (R u100 Z1865 100) u108 108),Z2806⟩,⟨⟨Z335,Z4046,Z335,Z335⟩,(R u121 Z1271 121),Z2051,(R u121 Z2941 121)⟩,⟨⟨(R Z670 u69 69),Z4149,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1503,Z2386,(R (R Z3232 u64 64) u191 191)⟩,⟨Z954,Z1589,Z2607,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3987,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u101 (R Z1904 u69 69) 101),Z2842⟩,⟨⟨(R u65 Z437 65),Z4066,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,(R u106 Z2162 106),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R Z774 u80 80),Z1525,Z2416,Z3300⟩,⟨Z989,(R (R Z1629 u64 64) u160 160),Z2654,Z3821⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4007,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1197,(R u101 Z1940 101),Z2892⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4089,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1399,(R u101 Z2307 101),Z3105⟩,⟨(R u85 (R u65 Z873 65) 85),Z1546,Z2475,Z3352⟩,⟨Z1030,(R u37 (R u1 Z1666 1) 37),Z2700,(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4027,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1225,(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 (R u75 Z593 75) 76),(R Z4129 u107 107),(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,(R u76 Z1437 76),Z2358,(R (R Z3179 u64 64) u190 190)⟩,⟨Z924,Z1566,(R Z2563 u178 178),Z3545⟩,⟨(R u85 Z1068 85),(R u106 Z1755 106),Z2771,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R (R u100 Z1869 100) u108 108),Z2814⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,(R Z1309 u154 154),(R u100 Z2056 100),(R u121 Z2945 121)⟩,⟨⟨Z687,Z4154,Z687,Z687⟩,Z1510,Z2392,(R (R Z3236 u64 64) u191 191)⟩,⟨Z962,Z1597,(R Z2619 u179 179),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u37 Z1908 37),Z2852⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1363 u155 155),(R (R u106 Z2167 106) u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z787,Z1532,Z2428,Z3310⟩,⟨(R Z1013 u148 148),Z1637,(R u60 Z2662 60),Z3854⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4013,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1202,(R u37 Z1960 37),Z2906⟩,⟨⟨Z502,Z4094,Z502,Z502⟩,(R u60 Z1407 60),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨Z896,Z1551,(R Z2485 u80 80),Z3415⟩,⟨Z1038,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4032,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1229,Z2019,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,(R u21 Z1452 21),(R u106 Z2366 106),(R (R Z3184 u64 64) u190 190)⟩,⟨Z928,Z1572,Z2571,Z3610⟩,⟨Z1076,Z1785,Z2790,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1083 21),(R u100 Z1801 100),Z2795⟩,⟨⟨Z287,Z4037,Z287,Z287⟩,(R u57 Z1239 57),(R u100 Z2043 100),(R u121 Z2934 121)⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,(R u85 Z1481 85),(R u106 Z2372 106),Z3205⟩,⟨Z934,Z1582,Z2588,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1133 21),(R u101 Z1891 101),Z2830⟩,⟨⟨(R Z403 u80 80),Z4058,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1314 u154 154),(R u57 Z2080 57),(R u57 Z2953 57)⟩,⟨⟨(R Z719 u80 80),Z4161,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1515,Z2400,Z3262⟩,⟨Z972,Z1605,Z2645,Z3742⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z1189,(R u101 Z1932 101),Z2863⟩,⟨⟨(R u76 Z488 76),Z4078,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u75 Z1375 75),(R (R Z2196 u11 11) u171 171),(R u57 Z3014 57)⟩,⟨Z830,Z1539,Z2435,Z3318⟩,⟨Z1020,(R Z1653 u80 80),(R u100 Z2679 100),Z3899⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4018,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1217,(R u101 Z1985 101),Z2911⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4101,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u76 Z1423 76),Z2332,(R u121 Z3143 121)⟩,⟨Z903,Z1558,(R u121 Z2516 121),Z3501⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z1734 u36 36) u42 42),Z2753,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R u100 Z1847 100),Z2802⟩,⟨⟨(R Z326 u5 5),Z4043,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1251 57),Z2047,(R u121 Z2938 121)⟩,⟨⟨(R Z666 u69 69),Z4144,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1490 85),Z2382,Z3209⟩,⟨Z944,Z1586,Z2592,Z3651⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3984,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1156 85),(R u101 Z1896 101),Z2839⟩,⟨⟨(R u1 Z415 1),Z4063,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1336,(R u121 Z2109 121),(R u121 Z2979 121)⟩,⟨(R u75 Z767 75),Z1519,Z2406,Z3294⟩,⟨Z983,Z1614,(R u60 Z2649 60),Z3816⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4004,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1194,(R u101 Z1937 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u106 Z495 106),Z4086,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1395,(R u37 Z2287 37),(R u121 Z3040 121)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1543,(R (R Z2459 u64 64) u176 176),Z3327⟩,⟨Z1027,(R Z1657 u80 80),(R u100 Z2689 100),Z3903⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4024 u107 107),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1222,(R u101 Z1996 101),(R u57 Z2921 57)⟩,⟨⟨(R u75 Z550 75),(R Z4126 u107 107),(R u75 Z550 75),(R u75 Z550 75)⟩,Z1431,Z2349,Z3158⟩,⟨Z920,Z1562,Z2554,Z3522⟩,⟨(R u85 Z1064 85),(R u106 (R u100 Z1752 100) 106),Z2767,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3971 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R (R u100 Z1866 100) u108 108),Z2811⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,(R u121 Z1274 121),Z2052,(R u121 Z2942 121)⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1504,Z2388,(R (R Z3233 u64 64) u191 191)⟩,⟨Z956,Z1592,(R Z2615 u179 179),Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z1905,Z2849⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z4069 u107 107),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1340,(R (R u106 Z2164 106) u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z780,Z1527,Z2417,Z3304⟩,⟨Z990,(R (R Z1631 u64 64) u160 160),(R u60 Z2656 60),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,(R u101 Z1941 101),Z2893⟩,⟨⟨(R u76 Z499 76),Z4090,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u60 Z1401 60),(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1547,(R Z2482 u108 108),Z3359⟩,⟨Z1033,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4028,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1226,(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R u76 (R u75 Z594 75) 76),(R Z4131 u107 107),(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,(R Z1442 u124 124),Z2359,(R (R Z3180 u64 64) u190 190)⟩,⟨Z925,Z1569,(R Z2565 u178 178),Z3598⟩,⟨(R u85 Z1069 85),(R u106 Z1758 106),Z2776,(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,(R u85 Z1112 85),(R (R u100 Z1870 100) u108 108),Z2815⟩,⟨⟨(R Z374 u136 136),Z4052,(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1310 u154 154),Z2057,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z690,Z4155,Z690,Z690⟩,Z1511,Z2394,Z3258⟩,⟨Z968,Z1598,Z2641,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R u37 Z1909 37),Z2856⟩,⟨⟨Z459,Z4073,Z459,Z459⟩,(R (R Z1364 u11 11) u155 155),(R u106 Z2168 106),(R u57 Z3010 57)⟩,⟨Z791,Z1533,(R Z2430 u107 107),(R Z3312 u124 124)⟩,⟨(R Z1014 u148 148),Z1641,(R u60 Z2665 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1206,(R u37 Z1961 37),Z2907⟩,⟨⟨(R u106 Z503 106),Z4095,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u60 Z1409 60),(R u101 Z2320 101),(R u57 Z3118 57)⟩,⟨Z897,Z1553,(R (R Z2486 u80 80) u108 108),Z3417⟩,⟨Z1039,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3914⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4033,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1230,Z2025,(R u121 Z2930 121)⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,(R u21 Z1462 21),(R u106 Z2367 106),Z3198⟩,⟨Z929,Z1573,Z2577,Z3613⟩,⟨(R u21 Z1077 21),(R Z1787 u36 36),Z2791,Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
