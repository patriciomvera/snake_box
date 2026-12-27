import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10603487262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 127007486189767) (lf 141303419363505)) (node (node (lf 92919001391241) (lf 16107044916) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 62128917192721) (lf 3383707)) (node (lf 47830836387863) (lf 8855234388183685070992) (lf 121510666272924) (lf 3408193)) (node (lf 8117414155484147122316) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3252619))) (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 936859236700815496) (lf 811059)) (node (node (lf 87420906365063) (lf 117660629778496) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 8855446076609906966672) (lf 3490073)) (node (lf 100615985504407) (lf 93694038668630720082395158) (lf 140202833862871) (lf 3375445)) (node (lf 1318945) (lf 140200686117039) (lf 132506789404873) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 1679437) (lf 141304358887647)) (node (node (lf 1543675923) (lf 1925315) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 52232775721031) (lf 3227943)) (node (lf 84626873552489231146975240) (lf 31339772715033) (lf 53332689952801) (lf 3408225)) (node (lf 53330676293661) (lf 11806208975238779502624) (lf 925805) (lf 10939990040))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289417) (lf 14027448519) (lf 17248821441)) (node (node (lf 3556974613) (lf 131955757547606) (lf 3556974613) (lf 3556974613)) (lf 132503030849705) (lf 6510288983) (lf 3375413)) (node (lf 10404224882845128286226) (lf 4094124085) (lf 1153045214430625952) (lf 3506535)) (node (lf 106113677893785) (lf 680003) (lf 8855513644349823500462) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 100066161770526) (lf 1597573) (lf 1597573)) (lf 3020234789) (lf 127008023109831) (lf 9445818464107210014896)) (node (node (lf 7379454313395251101828) (lf 13087719478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 132506252353743) (lf 3178765)) (node (lf 47830836371475) (lf 3557187603) (lf 53332690034719) (lf 3547567)) (node (lf 34636696870935) (lf 35738356146207) (lf 131407143297191) (lf 3375485))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (lf 56628003266567) (lf 1044949476249731208) (lf 7986798647)) (node (node (lf 927837191354310790) (lf 15772155968) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243471) (lf 6107619411) (lf 3391773)) (node (lf 118209782161559) (lf 93696104730989123407757334) (lf 140202833862815) (lf 3490133)) (node (lf 53328528793629) (lf 140200551866527) (lf 16175145161) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 1925283) (lf 9597689991) (lf 9597689991)) (lf 26940786663461) (lf 14027432133) (lf 140754603065534)) (node (node (lf 10403094675) (lf 2080963) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 103366625961301253300994070) (lf 3424553)) (node (lf 84628054252200188107210760) (lf 35737953443865) (lf 12986944728738332016672) (lf 3514795)) (node (lf 53330676293649) (lf 141300197744817) (lf 7584194605) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 131952670539816) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915957384) (lf 14966972615) (lf 3195139)) (node (node (lf 83417800140907063963435012) (lf 15772418144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766697) (lf 1794139) (lf 3506485)) (node (lf 120407194837147) (lf 4362575925) (lf 7046996005) (lf 3342703)) (node (lf 123708011454621) (lf 1613893) (lf 62129856946257) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 13423067166) (lf 1335443) (lf 1335443)) (lf 3557072901) (lf 8486466157489704943750) (lf 1007735)) (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685025453) (lf 114912724066449) (lf 3522835)) (node (lf 47832447049751) (lf 31339638464533) (lf 52232909938719) (lf 3162443)) (node (lf 86441664369572614550765582) (lf 11732412989545260630046) (lf 127558852591782) (lf 3473789))) (node (node (node (lf 13221666949) (lf 548899) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 1794253) (lf 1007707)) (node (node (lf 114908697059465) (lf 1638595) (lf 114908697059465) (lf 114908697059465)) (lf 11879702671) (lf 5570600981) (lf 3359007)) (node (lf 100615985488007) (lf 12752183462) (lf 140202699579599) (lf 3424599)) (node (lf 35736342749201) (lf 140200551768223) (lf 1080992019110232232) (lf 123154966773776))) (node (node (node (lf 10134610055) (lf 2080931) (lf 10134610055) (lf 10134610055)) (lf 89462576903014139050622984) (lf 14832738501) (lf 17249067249)) (node (node (lf 29138736029715) (lf 1638507) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 103367511432038389123694614) (lf 3195179)) (node (lf 87971199107220) (lf 8254873627) (lf 141302345490593) (lf 3424613)) (node (lf 123705863954589) (lf 1153027620231151792) (lf 62129856897103) (lf 117657945423896))) (node (node (node (lf 110511187370119) (lf 548916) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 14966972559) (lf 3293443)) (node (node (lf 85771907383428) (lf 15772467302) (lf 85771907383428) (lf 85771907383428)) (lf 132504104607917) (lf 14967087323) (lf 3424567)) (node (lf 1286173) (lf 4094074925) (lf 1603338648525766692) (lf 3457393)) (node (lf 123708011454609) (lf 109964384813188) (lf 13577312605488510992432) (lf 13423050780)))) (node (node (node (node (lf 872488965) (lf 10604077086) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 114912455614601) (lf 1007715)) (node (node (lf 112711552868493) (lf 17047142454) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 123709085524113) (lf 3375385)) (node (lf 87421443301523) (lf 11363446580124630417428) (lf 123710025195735) (lf 3342667)) (node (lf 8191075032088930599054) (lf 106115691372719) (lf 7047274537) (lf 83572547584016))) (node (node (node (lf 1543577607) (lf 1638563) (lf 1543577607) (lf 1543577607)) (lf 127005875314855) (lf 1925327) (lf 208915397443644)) (node (node (lf 7674638256168252850316) (lf 15033983072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 1531272257321074708) (lf 3522847)) (node (lf 6715326495144419672198) (lf 31339772813353) (lf 8265145767599913156766) (lf 3391835)) (node (lf 35736342732825) (lf 35738222010417) (lf 1007723) (lf 17046831120))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 89464347826477860678565896) (lf 6376005711) (lf 141304358904001)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 14899929238) (lf 3326251)) (node (lf 1269787) (lf 1548349) (lf 1153045214564942032) (lf 3359079)) (node (lf 106113677910161) (lf 1153027620096835744) (lf 140203907735759) (lf 15771828248))) (node (node (node (lf 110510650499205) (lf 15033172020) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 53331750412305) (lf 3449251)) (node (node (lf 30238247673875) (lf 16108052592) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 123709890977949) (lf 3211583)) (node (lf 121508719730837) (lf 106115557073053) (lf 56631493189671) (lf 3359091)) (node (lf 303139) (lf 56630687883271) (lf 13577312604388730732592) (lf 10469859356))))) (node (node (node (node (node (lf 1106053) (lf 10940039198) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 127008023060679) (lf 132507191877809)) (node (node (lf 110511187435657) (lf 2080820) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 12396716465226540220432) (lf 3178761)) (node (lf 30238247673863) (lf 8855301943827497320592) (lf 123160135041180) (lf 3440961)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 131407277777095) (lf 3449251))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 8560226109437932765320) (lf 679987)) (node (node (lf 96217938927759) (lf 123158187999296) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 712787) (lf 3522841)) (node (lf 118208171548823) (lf 93696104730989123407855654) (lf 123710025162911) (lf 3391829)) (node (lf 18144022470681) (lf 140200686117023) (lf 15638257865) (lf 92368640737296))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 5436448837) (lf 141304358887615)) (node (node (lf 5570224147) (lf 16107044931) (lf 5570224147) (lf 5570224147)) (lf 35737416622121) (lf 48934106488855) (lf 3309863)) (node (lf 84628054144109948558278664) (lf 35737953542185) (lf 1585320401457315920) (lf 3440993)) (node (lf 35736342700049) (lf 11806208975238511067168) (lf 7584194637) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 126455112319016) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 14966989007) (lf 1157564758318907584)) (node (node (lf 29139004465157) (lf 17047404630) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783057) (lf 5973401625) (lf 3391797)) (node (lf 10404369013426501148690) (lf 4094124061) (lf 843875) (lf 3539303)) (node (lf 123705863938201) (lf 811075) (lf 9372026984762365821102) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (lf 3557105701) (lf 127008023044231) (lf 8892402629997261095088)) (node (node (lf 1155085) (lf 13423263798) (lf 1155085) (lf 1155085)) (lf 3020201997) (lf 123709085573265) (lf 3326221)) (node (lf 47832446984211) (lf 3959873587) (lf 53332690001999) (lf 3211591)) (node (lf 52231030431767) (lf 34638576148511) (lf 130857454854342) (lf 3391869))) (node (node (node (lf 10000375941) (lf 12215148598) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 12175328519692063703106) (lf 7986667575)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 5839151123) (lf 3440925)) (node (lf 100615985488019) (lf 93696104730988573316399126) (lf 140202699612375) (lf 3539285)) (node (lf 18144022437905) (lf 105015642808479) (lf 16175145129) (lf 13087408144))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 31338833174565) (lf 14832771277) (lf 140754602934462)) (node (node (lf 10403111059) (lf 14362935382) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 103367511432038939215151126) (lf 3457321)) (node (lf 84628054252200188107194376) (lf 4228358203) (lf 1585320401054597152) (lf 3539297)) (node (lf 88521357631641) (lf 141300197744801) (lf 893005) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 17047027752) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915941000) (lf 16040714439) (lf 3227907)) (node (node (lf 86321931657363) (lf 131956428636256) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 8255168603) (lf 3522869)) (node (lf 120407060603027) (lf 35738221912093) (lf 7315431461) (lf 3375473)) (node (lf 106113677861009) (lf 630853) (lf 62129722695761) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (lf 88253503491431971867082756) (lf 128106595147973) (lf 974947)) (node (node (lf 86321394720901) (lf 12214689846) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 132506252353741) (lf 3178773)) (node (lf 47832446984199) (lf 33538661720085) (lf 52232641437727) (lf 3195211)) (node (lf 122608365609119) (lf 106115691405495) (lf 130857387475110) (lf 3506557))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 1925325) (lf 1007675)) (node (node (lf 114910844559497) (lf 14362001475) (lf 114910844559497) (lf 114910844559497)) (lf 16040468655) (lf 5973254165) (lf 3408159)) (node (lf 118208171532423) (lf 12752183446) (lf 122609976598687) (lf 3473751)) (node (lf 53328528793617) (lf 9371810785588751483038) (lf 893035) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 11274715176) (lf 13355835527) (lf 13355835527)) (lf 89464347826477860678582308) (lf 14832738445) (lf 17249067233)) (node (node (lf 1677893651) (lf 1925320) (lf 1677893651) (lf 1677893651)) (lf 35737416572945) (lf 122609976533143) (lf 3244331)) (node (lf 84122707067016) (lf 12819341499) (lf 141302345474257) (lf 3457381)) (node (lf 88521357598865) (lf 1153027620231151776) (lf 62129856897071) (lf 123155503644696))) (node (node (node (lf 110512261111943) (lf 1597492) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 16040714383) (lf 3326211)) (node (node (lf 85772108734596) (lf 131956831289446) (lf 85772108734596) (lf 85772108734596)) (lf 132503030833297) (lf 14832853147) (lf 3473719)) (node (lf 10478020867438799962132) (lf 4094074909) (lf 1603340847549022244) (lf 3482023)) (node (lf 8265006124671624773776) (lf 112163408068740) (lf 111225344864161882050265136) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 15771877406) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 128106595147913) (lf 1007699)) (node (node (lf 918828892453707908) (lf 12885450816) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992653) (lf 132505178546321) (lf 3408153)) (node (lf 100615582834835) (lf 11363464594523139899412) (lf 140202833862875) (lf 3178833)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 62129454243881) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 1794243) (lf 25502367804)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 186922480205844) (lf 3178789)) (node (lf 7895918115861830975622) (lf 31339772813337) (lf 9371954918371161129118) (lf 3211615)) (node (lf 53328528777241) (lf 96716463925156082222497824) (lf 1941739) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 7449747535) (lf 141304358772929)) (node (node (lf 1946361877) (lf 126458199326806) (lf 1946361877) (lf 1946361877)) (lf 91882494582086001678942224) (lf 14430027926) (lf 3178801)) (node (lf 17044376608787) (lf 35738222026805) (lf 1013431976714698912) (lf 3408231)) (node (lf 123705863954577) (lf 1597507) (lf 140203907735727) (lf 131951596797976))) (node (node (node (lf 92919001325701) (lf 15435874356) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 62127843434513) (lf 3514795)) (node (node (lf 47830433718291) (lf 2080875) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 123709890863261) (lf 3277119)) (node (lf 6936696433977169445004) (lf 105565801365676) (lf 61029808136231) (lf 3391859)) (node (lf 319523) (lf 12027664488512300269574) (lf 132507192074449) (lf 15771861020))))) (node (node (node (node (node (lf 1204357) (lf 92369580261406) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 118210990497927) (lf 141303419117745)) (node (node (lf 110512261177481) (lf 105565330604086) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 123709085573321) (lf 3211529)) (node (lf 47830433718279) (lf 3691421747) (lf 1826911) (lf 3506497)) (node (lf 1302559) (lf 35738356211759) (lf 131407277777063) (lf 3187075))) (node (node (node (lf 10000343173) (lf 426019) (lf 10000343173) (lf 10000343173)) (lf 30239724199943) (lf 1044945627757707400) (lf 13651140118577370775602)) (node (node (lf 113810124972175) (lf 126456722931776) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 745555) (lf 3244315)) (node (lf 100615582834823) (lf 93696104730989123407855638) (lf 140202833862863) (lf 3424597)) (node (lf 18144022470673) (lf 105015911309471) (lf 15638257833) (lf 9664102416))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 8486322024707295297670) (lf 7315529805) (lf 141304358756543)) (node (node (lf 82814444134824463330082835) (lf 16107724912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 52232641372183) (lf 3375401)) (node (lf 84628054252200188107210772) (lf 35737953542169) (lf 1585320401457315872) (lf 3473761)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 7584194605) (lf 10200973336))) (node (node (node (lf 9739988966106397196292) (lf 11275165736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044931881915957412) (lf 16040730831) (lf 3162371)) (node (node (lf 3557007381) (lf 126458870415456) (lf 3557007381) (lf 3557007381)) (lf 132504104607919) (lf 53332287348761) (lf 3424565)) (node (lf 87421711769747) (lf 35738221977645) (lf 6644342821) (lf 3244399)) (node (lf 106113677893777) (lf 1614019) (lf 9372022478413690945710) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 2751766533) (lf 7896134315035445444742) (lf 9445818464106941382832)) (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 123709085556937) (lf 3358995)) (node (lf 30238650327047) (lf 3691405331) (lf 53332690001951) (lf 3227975)) (node (lf 86441664369572614550798358) (lf 34638307647519) (lf 130857454854310) (lf 3416479))) (node (node (node (lf 11074117765) (lf 12885426211) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 1695949) (lf 2105577)) (node (node (lf 44533509398537) (lf 17047224384) (lf 44533509398537) (lf 44533509398537)) (lf 11879702695) (lf 5973368901) (lf 3490077)) (node (lf 118208171532435) (lf 105015642742935) (lf 122610245099679) (lf 3359063)) (node (lf 35736342749209) (lf 140200551833775) (lf 132506789159081) (lf 13422952464))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 22542605918217) (lf 15906513101) (lf 1153061708313116862)) (node (node (lf 84672462880915) (lf 15034024032) (lf 84672462880915) (lf 84672462880915)) (lf 26941055115281) (lf 103367511405016791359471638) (lf 3522857)) (node (lf 720660063086346376) (lf 4228341787) (lf 123710025212065) (lf 3375461)) (node (lf 88521357631633) (lf 141300197630113) (lf 892973) (lf 13087473688))) (node (node (node (lf 110510650499207) (lf 12214255668) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 13893165199) (lf 3252619)) (node (node (lf 86321931657349) (lf 17047486560) (lf 86321931657349) (lf 86321931657349)) (lf 132503030833321) (lf 8255135771) (lf 3359031)) (node (lf 981886983818403986) (lf 4362575917) (lf 1603340847951921220) (lf 3408241)) (node (lf 123705863905425) (lf 565253) (lf 62129722499121) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 123155906297886) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 110514274869385) (lf 974931)) (node (node (lf 95118293082253) (lf 15772074038) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 123709085556881) (lf 3211543)) (node (lf 84022336846697872777953286) (lf 11363464596172608782372) (lf 12913153249393756454942) (lf 3244363)) (node (lf 122608365592731) (lf 106115691405471) (lf 1908841) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 1335363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 1695939) (lf 8255283261)) (node (node (lf 6493974569610265067656) (lf 14362894422) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 186922882973764) (lf 3440927)) (node (lf 118209782210711) (lf 12282282134) (lf 140202699579551) (lf 3490135)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 909419) (lf 15771762704))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (lf 89464347826474012186542088) (lf 1695823) (lf 17249067201)) (node (node (lf 29139004465171) (lf 16107765872) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446953) (lf 14899929286) (lf 3260715)) (node (lf 87971199107208) (lf 12685107355) (lf 123709890896033) (lf 3506533)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 13503521126143666798638) (lf 126454038577176))) (node (node (node (lf 84122371432581) (lf 1638452) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 1712209) (lf 3350935)) (node (node (lf 1237015) (lf 17047535718) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 14967070875) (lf 3506487)) (node (lf 10478020867438799912972) (lf 4094009373) (lf 1603340847951675428) (lf 3506545)) (node (lf 8265006124671624741008) (lf 1630279) (lf 13577312605488510795824) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 131951999451166) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 128107132035209) (lf 1007667)) (node (node (lf 25840603766799) (lf 13087801408) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 132506252353681) (lf 3424537)) (node (lf 118207768879251) (lf 11363464596172608667668) (lf 123710025195679) (lf 3244369)) (node (lf 8191210140627843104910) (lf 140200686117047) (lf 7584161833) (lf 86871082516496))) (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (lf 127005875364007) (lf 1925339) (lf 208915397443644)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 186922882859028) (lf 3227941)) (node (lf 7896026205551422750854) (lf 35737953558569) (lf 9371950412022486253726) (lf 3318163)) (node (lf 35736342732817) (lf 11806208975238779568176) (lf 1958123) (lf 86871619387416))) (node (node (node (lf 13745036271623) (lf 13423149096) (lf 13745036271623) (lf 13745036271623)) (lf 128104984289447) (lf 6375989319) (lf 17248952545)) (node (node (lf 29138736029701) (lf 14362173526) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 122060220711062) (lf 3211569)) (node (lf 32437673631771) (lf 35738222026781) (lf 1153045214564941984) (lf 3424615)) (node (lf 123708011454623) (lf 565315) (lf 140203773452495) (lf 17046896664))) (node (node (node (lf 110511187370117) (lf 876596) (lf 110511187370117) (lf 110511187370117)) (lf 1925307) (lf 62128917192781) (lf 3547567)) (node (node (lf 17044108140551) (lf 2081003) (lf 17044108140551) (lf 17044108140551)) (lf 7084346957107568115856) (lf 123160135155916) (lf 3350935)) (node (lf 8117288054694580748428) (lf 103916332482716) (lf 108203214782563847118798918) (lf 3424627)) (node (lf 417827) (lf 12027736546106338197510) (lf 132507192074417) (lf 131951865233436))))) (node (node (node (node (node (lf 1335429) (lf 10603626526) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 127007083520135) (lf 9445818464107210014928)) (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 132505178595529) (lf 3326217)) (node (lf 47832447000599) (lf 3959857203) (lf 53332690034775) (lf 3522881)) (node (lf 52231030448159) (lf 35738356211743) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1335348) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 1044949476249747592) (lf 7986798679)) (node (node (lf 927837190414786694) (lf 12885778496) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 679955) (lf 3277083)) (node (lf 118207768879239) (lf 93696104703966975552176150) (lf 123710025097375) (lf 3473749)) (node (lf 35736342749213) (lf 140200551866551) (lf 128108608430249) (lf 100065222246416))) (node (node (node (lf 79187223900077411688054791) (lf 1925155) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1384489) (lf 7315497029) (lf 140754603065566)) (node (node (lf 10134659219) (lf 2080835) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 103367511432038939215151174) (lf 3408169)) (node (lf 84628054252196339615170568) (lf 31339638497305) (lf 1585320401457250336) (lf 3490145)) (node (lf 53330676293657) (lf 106115691323553) (lf 7584194637) (lf 100065759117336))) (node (node (node (lf 9740061023700435124228) (lf 15771959336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1044928033423917192) (lf 14027448463) (lf 3187075)) (node (node (lf 3556941829) (lf 15033262176) (lf 3556941829) (lf 3556941829)) (lf 132503030849681) (lf 6510288921) (lf 3473717)) (node (lf 102815008792731) (lf 35738221977629) (lf 7315726405) (lf 3285391)) (node (lf 123705863938193) (lf 1630403) (lf 1974385) (lf 10469408796)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (lf 3557138469) (lf 8486430125394151096454) (lf 9445818463007429755056)) (node (node (lf 42333143965709) (lf 123157516910646) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 132505178579145) (lf 3490067)) (node (lf 47830836371463) (lf 33538930286613) (lf 53332689936415) (lf 3342663)) (node (lf 86441664369572614550798350) (lf 11732417495893935505438) (lf 1071984270166769830) (lf 3441021))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 1679555) (lf 2097384)) (node (node (lf 114908697059469) (lf 1638467) (lf 114908697059469) (lf 114908697059469)) (lf 12819243183) (lf 5973368853) (lf 3522845)) (node (lf 118209782145171) (lf 104465886920854) (lf 140202699612319) (lf 3408215)) (node (lf 53328528793625) (lf 140200551833759) (lf 15638012073) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 2080803) (lf 13355786375) (lf 13355786375)) (lf 31339370061861) (lf 14027432077) (lf 140203706269886)) (node (node (lf 1220629) (lf 15436677222) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 103367511432038939215052822) (lf 3162411)) (node (lf 720660063086346376) (lf 8254906427) (lf 141302345490641) (lf 3391845)) (node (lf 106113677910173) (lf 869299194305052832) (lf 1957999) (lf 13423018008))) (node (node (node (lf 92919001325703) (lf 12885426228) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 16040845519) (lf 3260675)) (node (node (lf 85772108734610) (lf 15435915366) (lf 85772108734610) (lf 85772108734610)) (lf 106114751766673) (lf 12765696389844703002650) (lf 3408183)) (node (lf 981886983952621714) (lf 4362575901) (lf 1603340847951921188) (lf 3441009)) (node (lf 123708011454617) (lf 112713432342661) (lf 13577312605488510992464) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 126454441230366) (lf 1089541) (lf 1089541)) (lf 94569074278532) (lf 128107132035271) (lf 974899)) (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 132506252353737) (lf 3277079)) (node (lf 84023517438318590189256710) (lf 11363464596172608782356) (lf 12913148743045081579550) (lf 3293515)) (node (lf 105014031999119) (lf 140200686117051) (lf 7584161895) (lf 3383707))) (node (node (node (lf 1105927) (lf 1638435) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 1794255) (lf 25502367852)) (node (node (lf 7674566190327676371080) (lf 15033172035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 186922882973716) (lf 3490079)) (node (lf 118209782145159) (lf 35737953558581) (lf 140202699514015) (lf 3539287)) (node (lf 18143888220177) (lf 1581121) (lf 876643) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (lf 89464347826477860678582280) (lf 5436465223) (lf 141304358904033)) (node (node (lf 3556941843) (lf 2080968) (lf 3556941843) (lf 3556941843)) (lf 62125695639569) (lf 122060220711062) (lf 3309867)) (node (lf 87971199090824) (lf 104466222637210) (lf 141302345375905) (lf 3539301)) (node (lf 123705863954585) (lf 1153027620231053472) (lf 140203907735783) (lf 10201423896))) (node (node (node (lf 92918464454789) (lf 14362001460) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 62128917192783) (lf 3416479)) (node (node (lf 17044108140563) (lf 16107044971) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607913) (lf 122060556427418) (lf 3522871)) (node (lf 121506572181645) (lf 106115557187741) (lf 1892455) (lf 3539313)) (node (lf 1335331) (lf 56630687948871) (lf 13577312605488242360368) (lf 126454307012636)))) (node (node (node (node (lf 2483134469) (lf 17046945822) (lf 2483134469) (lf 2483134469)) (lf 30239321546759) (lf 1044949476249747652) (lf 811091)) (node (node (lf 43432789811215) (lf 13423345728) (lf 43432789811215) (lf 43432789811215)) (lf 3288719399) (lf 8855446076609906966728) (lf 3473689)) (node (lf 87421443301511) (lf 1499191) (lf 123710025162959) (lf 3342673)) (node (lf 8191210140627843072142) (lf 106115691307167) (lf 16175145191) (lf 9663963152))) (node (node (node (lf 1543626759) (lf 15033172003) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 1053962173398220994) (lf 25502253116)) (node (node (lf 1204243) (lf 876611) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 1761367) (lf 3211559)) (node (lf 1253401) (lf 35737953558553) (lf 1843297) (lf 3375457)) (node (lf 53328528777233) (lf 11806208975238779568160) (lf 1941613) (lf 10200834072))) (node (node (node (lf 22541666164743) (lf 117659019165736) (lf 22541666164743) (lf 22541666164743)) (lf 128104447402121) (lf 7449731143) (lf 17248952513)) (node (node (lf 1677893637) (lf 15772336214) (lf 1677893637) (lf 1677893637)) (lf 97318524493969) (lf 122060220711062) (lf 3244337)) (node (lf 50029859676187) (lf 4362575931) (lf 1153045214564843680) (lf 3457383)) (node (lf 88521223381137) (lf 581699) (lf 140203773452463) (lf 86871887822876))) (node (node (node (lf 110512261111941) (lf 1925172) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430754) (lf 53331750395921) (lf 3358983)) (node (node (lf 30238650343447) (lf 17047617648) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320616) (lf 123160135155868) (lf 3375425)) (node (lf 8117414157133615939732) (lf 1564735) (lf 108203214782563847118798886) (lf 3539315)) (node (lf 811043) (lf 118211393167559) (lf 141303419363537) (lf 17046929436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24061fb850b098d 0x240e08581130001 0x241634e87830e85 0x139c07081450a8a) (w 0x242625184ca920f 0x242e31b861b0969 0x24361cb83a104fd 0x52487c5a70845)) (q (w 0x1d3a488c07100fa 0x24563b689138f1a 0x132626786150991 0x52434c86810e5a) (w 0x143427284c8899f 0x24660708316922f 0x14c426a491b860a 0x247e3cb872c923b))) (q (q (w 0x1a64490c7970dd9 0xc140a283251247 0x1e2a493c0e1124b 0x24ae3a089298f1a) (w 0x10fa496c5450c6e 0x5ec0bf845309e2 0x41c2718144925f 0x24ce48f86989263)) (q (w 0x24d630b86230995 0x24de292851b087d 0x24e608883050649 0x5249dc12309b1) (w 0x1db249ec119023e 0x250631b893f9252 0x245a4a1c0d9062d 0x75c0aa49178202)))) (q (q (q (w 0xe541cf827e928b 0xe7e0ea8154872b 0x1aa24a3c5630af9 0x1c82354c7410f1a) (w 0x1c024a4c72d0f2e 0x1e1c389494b8f1a 0x253e3cb873e929b 0x1de634087790c49)) (q (w 0x192a4a8c7830dc9 0x255629a89538746 0x255e3af87730e65 0xcba4acc9210dc1) (w 0x16bc317495b875e 0x21544afc88b12bb 0x20444ae880492c3 0x25961d7833292c7))) (q (q (w 0x1d044b3c78d0e45 0x25ae4b287dc92d3 0x131c4a7c94f0e59 0x25be11c859092db) (w 0x1d243a349718806 0x1b8a4bac70512e7 0x25cc2a349779296 0x13b41a8816292f3)) (q (w 0x13b64b587c686a3 0x25ae45689651109 0x25ee33b86e30631 0x1c924bec40309b5) (w 0x148c26c497f8f06 0x137620284dc9303 0xebc3e349838a6a 0x137629084dc930b))))) (q (q (q (q (w 0x5541cf81cb0fd5 0x26260f087de930f 0x1bfa34ac6950229 0x16a4317498b9242) (w 0x263e174827e931b 0xc8a4c8c1cb0331 0x19ec35649938dda 0x1b5c39e87168d5b)) (q (w 0xcd24cac26d0856 0x101400a4997846e 0x266e30e831a9333 0x1b624cec37f0665) (w 0x136a36cc26d0cea 0x14d449d499f880a 0x268e0e5814e9343 0x109a4d2c1cb1009))) (q (q (w 0x1b8a4d3c4250892 0x1d2437449a98f1a 0x12e418c89ab8e52 0x1d4c3b98726935b) (w 0x26c64b4854a935f 0xf121d3c3a704fd 0x1d2439449b392ee 0x21e40f7886e936b)) (q (w 0x26661f38998936f 0x26e646c81ef1141 0x26ee0f181cb1029 0x26f6100820304cd) (w 0x1d344dfc7970eb1 0x1b5e36b826c9383 0x270e0eb85290abd 0x9a24e2c4f30ab9)))) (q (q (q (w 0xc0a4e3c5a70476 0x114421f49c9851e 0x157c2b0846909e2 0x99c1d689c89397) (w 0x17824e4c32f04d2 0x24dc323864b057a 0xf5a4e6c485091a 0x47400a49cf85ee)) (q (w 0x203c00a49d1824e 0x49c08e88039006 0x24f4409480f8246 0x203e407883d116a) (w 0x274e10183351055 0x2756092811b0029 0xefa4ebc8c91132 0x25443c749d99316))) (q (q (w 0xdcc31d831712a3 0x1e0c3c749db81b2 0x277e4a8863a93bb 0x25dc18b49e1863a) (w 0x238432888e293c7 0xf124f2c63f0b82 0x9ac0ab82c10342 0x814105885f010e)) (q (w 0x279e18b8315019e 0xb4c305849b0f5d 0x16c0ab49e98582 0x27a41e282510342) (w 0x15cc2ce85bf11c2 0xc7406784b30ae2 0x223411c885f0416 0x8644f38621060a)))))) (q (q (q (q (q (w 0x223411c885e8ae7 0x1d442b983370686 0x19e436387010dca 0x27943c5878f0cee) (w 0x5522b9c62f06d2 0x195447149e78106 0x15cc4f5c8a113d3 0x100c3e888770c5e)) (q (w 0x15ce27385890b0e 0x27b63ee86510fb5 0xccc26c864511ad 0xe1c1de49ef8252) (w 0x2354408870105aa 0x1b8c32889a10cee 0x222c182831511ae 0xd0c1b4820b13de))) (q (q (w 0x1a0437f83be93df 0x27bc3e749f18342 0x3ac00a49ef90ea 0x195446b49f381da) (w 0x27bc4fbc89f13eb 0x27be27385731196 0xefc4a5c94b0f15 0x17040da83870c7e)) (q (w 0x268446a881113f3 0xda419b88d70ca2 0x217411c888b13ee 0x232c4f787cf10ea) (w 0x161c31784e70ae6 0x1b8c3c686c68ae7 0xc544fdc25313df 0x27f610582d50b3a)))) (q (q (q (w 0x27fe07a80cf02a5 0x2444500c0ed02ad 0x2442501c11b13aa 0x280c0aa815101d6) (w 0x15ce27085729407 0x1ef24efc9df0629 0x1e0c3984a05836a 0x1bc63c186f0940f)) (q (w 0x1b4c504c7810cd5 0x1e0c3644a0b8002 0x282438a46c98ede 0x283621580011413) (w 0x408784ed0f79 0x3d43e587bf1206 0x19dc3c5863a89db 0x283e495863a9207))) (q (q (w 0xc1418a4a118a96 0x13b4504842a9427 0x131c26685070216 0x13b631587cb0fae) (w 0x27b2504c6190add 0xc8a4f6c63f0b82 0x285e19b8a15860a 0x19ca50cc20b0ae1)) (q (w 0x1e1438846738cea 0x15b233ac42b0d12 0x1c8c3a784b50c3e 0x19443ee46898cee) (w 0x1f1c4b287bc9437 0x151431580f5036a 0x1ef250ec4c70992 0x142c28684ed130a))))) (q (q (q (q (w 0x12d41f583ed143a 0x19e439687410e4a 0x1e2c3c786810cee 0xda432789ed0f12) (w 0x286c29f87c90cc6 0x1f72276c4a30f8a 0x13b627689858caa 0x287e37a87490e69)) (q (w 0x1674510c20b04a5 0x100c27687d09447 0xfd42c485730f9e 0x1cb43a08a1c89db) (w 0x1e243c586810cee 0x198c3e2836913da 0x1f4425189850f92 0x14fc1fa87cf0806))) (q (q (w 0x286c27685050ae6 0x261607284b689db 0xf4a4f6c92b0a95 0x13b43174a1b8726) (w 0x25d41df44ed8b0e 0x25b42a24a1d8a8a 0x289e2c3862e944b 0x131a514c9690a89)) (q (w 0x170444b4a2b8c56 0x28ae2518a2a945b 0xc5c4bbc977077d 0x28c62018874945f) (w 0x1512519c4a3096d 0x253c2a24a0f941e 0x24e251ac1af122e 0x252c31c49398c56)))) (q (q (q (w 0x28e650f8326946f 0x1a8a51dc9290d35 0xde41ca46a38cfa 0x28f60e783d907ae) (w 0x1e3a51fc0db0fcd 0x186c25b4a4192fe 0x1e3c3948a438c76 0x1b9437486790cf6)) (q (w 0x291e0e783d2948b 0x19b6336866b0001 0xc724c9c6811325 0x29261b48a450416) (w 0x188c33c8725096d 0x291431d83170f1e 0x292e10583188cf3 0x12dc394867b0dd2))) (q (q (w 0x293e2e08636949b 0x294617d81e507b1 0x522529c5c111a9 0xda433c4a5580c6) (w 0x222c11c885c94af 0x1b3633e86cc94b3 0x295e070834514ad 0x21a237bc67d0ded)) (q (w 0xc1418c4a5b8b82 0x1baa52ec0e10676 0x282c136467d8cfa 0x297e52283169417) (w 0xda40708a618c3a 0x214c52bca57068a 0x195444f4a6390ae 0x15cc52b89f694cb))))))) (q (q (q (q (q (q (w 0x27de513840309da 0x12da369c6d304d9 0x1854533c6371482 0x186c31b4a698c22) (w 0x29ae3908789096e 0x29b630e862314cd 0x29be43582391131 0x10aa538c6190ad9)) (q (w 0x252c31f4a738e2a 0x12d430d863a94eb 0x29de33b87230f16 0x1d143b8c7730ee1) (w 0x29ee2a585f914f3 0x193a53ec5050c9d 0x27dc43a4a7f856a 0x1e3434d49f78806))) (q (q (w 0xb545114a818dc6 0xd1419f886c9507 0x221419d886e950b 0x38418c4a87950a) (w 0x28fe0708a3e9513 0x60a545c4810f59 0x1c0c1e141838126 0x71c0dd87ea951b)) (q (w 0x2a464b3869a951f 0x199633386650001 0x1b2a333c91f0dc1 0x2a5634f8a938ee6) (w 0x133254bc1bb0a89 0x41c1828a999472 0xe743244a9b8c56 0x82c5368a88953b)))) (q (q (q (w 0x195432f88ff0b82 0x17045364a9f81c2 0x82c3288a891156 0x295c0708a9f115a) (w 0x2a8632a886a953f 0x19ec3748a9f14c6 0x128c07084b70e52 0x2a8e32a8882953f)) (q (w 0x259439680f50991 0x28d439f88070d02 0xebc4034a358a8a 0x28d4282850d0c9e) (w 0x2a8c43781c71106 0x15cc2c483f5153e 0x295c4f54a358472 0x15cc51a89eb90ee))) (q (q (w 0x27ae2b989ea946b 0x221454fc6551131 0x2a6e2518a571536 0x2204552c6511105) (w 0xc9c30e86370b82 0x1a0433d87890dea 0x41c266872d0e6a 0x128c54d886d0c56)) (q (w 0x8641fa8a3513d6 0x29f42a246818ae6 0xf14382867b0e8e 0x12dc54881448e6b) (w 0x28d654884b693d7 0x2a6e0fc81fd1511 0x522553c78b13c9 0x1a042764aa98206))))) (q (q (q (q (w 0x220a340ca2713ee 0x2a1c32a88990676 0x21ac1a3888293ef 0x1a044fb82390caa) (w 0x21ba555c4ed144e 0x2aac5318349068e 0x289c34089f70472 0x1a72276c4ed0ae6)) (q (w 0x1a7638186818f06 0xc8619486170641 0x522194c305064d 0x19ec3c949f78d3a) (w 0x2aae2e086388cf7 0x18ea556c9d9142d 0x2ac618b8aaf8c3a 0x19de33b86e30f16))) (q (q (w 0x3323c5c1011021 0xea43274ab382ca 0x1e4c3748ab0956b 0x2ae64ba854a956f) (w 0x1b1255dc075016d 0x2a6255ec6ed0f2e 0x26c44c24a998c56 0x21c46b49b18946)) (q (w 0x207a55fc33910d6 0x3d408888ad073e 0xe7e251862b099a 0x1704456865f11fd) (w 0x1c8425b830f0c7e 0xe7c39687970f12 0xe7e2518337157e 0x27cc55fc1cb02a1)))) (q (q (q (w 0xdcc0728a5e9583 0x207c56087fe9587 0x3d40888ac31583 0xfd410182191532) (w 0x128c182805907ce 0x232a1cfc3f5073e 0xe7c4714ac580fa 0x285a1cfc4ed0ae6)) (q (w 0x100c46b4ac7870e 0x6d4507439f873e 0xe7c44c4ac986d2 0x3941a18a48873f) (w 0x25ac0c28ac110d6 0x484199839b07ce 0x25dc18a4a49863e 0xda40da834312ef))) (q (q (w 0x15bc4d784b69583 0x5442e0859d019e 0x22b432f83cb11fe 0x187430c861b1582) (w 0xc6a560c37f0416 0x29b41b98acb948a 0x280c2e080cf0ffe 0x197c1e588ff02a2)) (q (w 0x2b361f388d7115a 0x141428684d911c5 0xccc5608acd1592 0x235a560c20b103e) (w 0x15143ff81a11406 0x1e5c390873f130a 0x128c28684c90e5a 0x2b0407a812911c6)))))) (q (q (q (q (q (w 0xf9c1fa881f10d6 0xdcc0d48a0e9583 0x8e45248ac0959b 0x15cc02c8203073e) (w 0xdc431c439f89da 0x3d454c4a498b92 0x1514308896c9583 0x25b628681b51592)) (q (w 0x1cb431b8611098d 0x1d243cb85c10f26 0x128c2a287470e7e 0x2b3e041889e9593) (w 0xc1454c4ad182ae 0x1fac4f98ad095a7 0x6840d981a90f52 0x14344b688ab1592))) (q (q (w 0xf9c1fa82030946 0x1944276857300b2 0x280a4b6c39f0caa 0x2b1c3f9888d03be) (w 0x12d425e861501ca 0x27943c787830e4a 0x1ebc041842907d2 0x152c23a84811196)) (q (w 0x2a9c3c686ef0e82 0x23844508369036a 0xf9c101821912da 0x194427685730b0e) (w 0x1cea4b6c39f0caa 0x129428b842b129a 0x1e0c1f48725096a 0x2794041878f0852)))) (q (q (q (w 0x11f424088cb0f5e 0x15142a5847508b2 0x55a22cc8dd1166 0x1ebc0d088cb0106) (w 0x24c55d45178392 0x1fcc4f98516929b 0x1e343a084590382 0x23844508369154e)) (q (w 0x116602c83e70406 0x5f4148835506f5 0x59403d801486ab 0x3d40cc8517829a) (w 0x1e9c18283371532 0x86415a83af0482 0xf9c02c89f307ea 0x193c15a80a70406))) (q (q (w 0xadc05349e580b2 0x2aee0438156954f 0x24bc0a781651221 0x9e454c837b01ea) (w 0x1e9c120830504de 0x2aec3d183431406 0x1eb44f9840113ca 0x8643da879d0f36)) (q (w 0x1641f383f50406 0x68427685730b12 0x5fa488c1c90382 0x13c427a87df13e6) (w 0x124421f864f0a5e 0xadc15a837b0176 0x9bc13c827b055a 0x902497c0830406))))) (q (q (q (q (w 0x80c4f98a031576 0x18fa568c05907ce 0x1e0c3c78ad58b82 0x33c25b8ad78e4a) (w 0x13b42b9808302ae 0x24f40b2819895b3 0x1184236894d002a 0x20443f8893d88d2)) (q (w 0x80c4888ad9081a 0x1164251805907ce 0xe7c328865512da 0xda42c3857309da) (w 0x24f2488c1c10342 0x24bc568493d87ce 0x1edc49e840d15b7 0x72448887fd103a))) (q (q (w 0xf9c10181a10382 0x1944276858900b2 0x24464b6839f0caa 0x2b644978ad10ff9) (w 0x13b42c4805907ce 0x3d42664ad98802 0x18ec308815515bb 0x1e343c1872f0f1e)) (q (w 0x2b644c287230e4a 0x20c251857307ea 0x2b5c4c24ad989da 0x77c40e87df15af) (w 0x13b42b98ad903a6 0x74c4084ad98946 0xcdc1a18a5895bf 0x1ca43a48ab714b3)))) (q (q (q (w 0xda4251898501ca 0x80c49e8810956f 0x2b7c55b87f100b2 0x1641f38ad9081a) (w 0x194432a896d08b2 0x161c2b984ed073e 0x29641e24ab786d2 0x152c3a387490e0a)) (q (w 0x15cc3d682d90902 0xf1252cc8d506d2 0x21a419b8adf85a6 0x280c3828abb112e) (w 0x1ff43a489f30396 0x2b862a589b10e8e 0x72c568850514fd 0x261430887fd098e))) (q (q (w 0x1e4c391872d0c76 0x1cfc3a4878d0f2e 0x128c1fa87470e82 0xebc50b889694ff) (w 0x18ec308864f06fe 0x2b8e1b486f50f26 0xc1419b81131531 0x40e58a03112e)) (q (w 0x261401180d70ffa 0x1d2439484b5096e 0x1c543c0866b15c6 0x151428285070856) (w 0x2b8423f847914fe 0x207442588c30f6e 0xfd4101821911ee 0xda4251805907ce)))))))) (q (q (q (q (q (q (q (w 0x1e6c0e589e488f3 0x152c28284810f3a 0x1ca43a389850a8a 0xb643d3466b8946) (w 0xdfc1d783c1142e 0xf0416c879c8e2b 0x1414327837f0e2a 0x1e4c31d8611144a)) (q (w 0x19ac3a487050dea 0x2adc52c840108f2 0xfd410c83691222 0x25b422c84a30b12) (w 0x13b41cf86510caa 0x227a23cc5870ae6 0x1c560e5866b9576 0x24464d887eb13e6))) (q (q (w 0x2b444f2c3730fd5 0x1ea444f81d315b2 0xebc12089110902 0x1641f38203056a) (w 0x22ac40584ed0ae6 0x1faa488c5890c9e 0xf9c56c837315b6 0x1004276858900b2)) (q (w 0x67c19c8ac094b3 0x221415a8857060a 0x27cc5018ad11576 0x1ea455381bf0fd6) (w 0x80c10c840114b2 0x15cc02c83e707ea 0x68440584a309da 0xce45694a7f9222)))) (q (q (q (w 0x67c42b888501ea 0x86415a8235047a 0x2ade39784cc954f 0xcac50fca1f0999) (w 0x27cc28b4ac18c56 0x5b406481508a2f 0x2b0407a81990a2e 0xebc4428241060a)) (q (w 0x11b4553864f06fe 0x68453f840d086e 0x80c10c8ab51222 0x162402c83e707ea) (w 0x15cc27684590946 0x11e44b6880b0b0e 0x5b61cf86510caa 0x1e5c442872d1455))) (q (q (w 0x150c3f5873f1406 0x29643d48481037e 0x11a4564840d0342 0x11e4455816d0a0a) (w 0xfd4101896d08b2 0x15cc2c3805907ce 0xe7c32a865109da 0x5540cb864e82db)) (q (w 0x29c20681d30106 0x1641f382b708da 0x11660908964832f 0x1b2c31c87730f21) (w 0xda44fe8a830c3a 0x4a426c44798b82 0x1364094888a8d97 0x1bb44f881569223))))) (q (q (q (q (w 0x2744190824100f6 0x13641bf82b501ea 0xcdc52f80cf0c9e 0x8643658911060a) (w 0x2072488c3690406 0x1e4c563863f0b82 0x18443a387490dea 0x5440d08a0f0a8a)) (q (w 0xcdc52f80cf06d2 0xda43288219060a 0xccc445496d8a0a 0x134c29a864512da) (w 0x227c02c83e71222 0xe7c32a816d0806 0x5b627685730b12 0x70439a439f9462))) (q (q (w 0x24bc3d2473586de 0x28940d081b50392 0x21d4200864f0a0a 0xb5419e862b0e6a) (w 0x8d411e885310da 0x162402c83e7056a 0x194444083b70946 0xe7c43b84ed1106)) (q (w 0x1cd60b683f50ae6 0x1e94568893d0819 0x7040e488070fce 0xf9c10181a1036a) (w 0x1e4c527491180b2 0x14143278882925f 0x21dc1fa89111592 0x26440e58516927b)))) (q (q (q (w 0x13341b780f50fce 0x1e5c382872d0782 0x152c3a3873f0e92 0x2d228bc2d90902) (w 0xbac040826b052e 0x18ac28b87a503a6 0x9fc4368241032e 0x24f455a837f075e)) (q (w 0x2b24282850d100e 0x194444087351222 0xf9c1fa82031106 0x21fc2b9858900b2) (w 0x21dc2c384ed0946 0x21ba0cbc16d073e 0x5b60b681971546 0x289a0cbc20b10bd))) (q (q (w 0x138c43b416d82da 0x256418b42978f8a 0xf0c4c58320873f 0x145e290864689db) (w 0x23fc10c847910d5 0x23b433088ad0cba 0x246a2b9ca2702da 0xc9c37687970dc2)) (q (w 0x100c471862b020e 0x198445683690432 0xc14513816d11da 0x235c2b982391132) (w 0x1e0c3c7863e8ae7 0x1cd61b4872d8dca 0x1ffc0f18ad111ad 0xc1439a831701ca)))))) (q (q (q (q (q (w 0x21ac11c82351132 0x15cc3ee84790b82 0x1984456821906d2 0x5b4476865d11fe) (w 0x29ba11ac883144e 0x8d444183370686 0x5b44768661115a 0xcdc43c4235944e)) (q (w 0x19544518239111e 0x289c11a865302da 0x21841a188788ae7 0x5b432a88a30ae6) (w 0x15ce51382350ca6 0x15cc10c847910f1 0x1954451865111d6 0x289c11a865302da))) (q (q (w 0x244636682528e8f 0x24f61b781b90789 0x23324b6c53509b1 0x6841df49d18806) (w 0x27ce0e58aba93e3 0xc5a518c7890c7d 0x3d40a980cf0e5a 0x28c43cb86ed064e)) (q (w 0x23341828219010e 0x15cc4e888d90c56 0x1d1c4308239111e 0xda432888eb0b82) (w 0x194c32a88a310f2 0x1bb60b68a27046a 0x41c327853511b1 0x285c193881506fe)))) (q (q (q (w 0x1e3c31c8611158e 0x1b943c687830dde 0x1bb43e9891b0dc6 0x21e42e08369060a) (w 0x1d1c4308239111e 0x195447588a30ae6 0x289c11a86510ca6 0x8d60b685890432)) (q (w 0x15ba2b9c1210665 0x1b8e18c86218c42 0x1c243c186eb0ea2 0x18ea372c7950f1e) (w 0x113430446eb9482 0xd1c436444d8c1a 0xe7444146098682 0x44006813a8ddb))) (q (q (w 0xf64177890c8277 0x1264210472d87a6 0x5740af89948e8f 0x289e198886c93a3) (w 0xf4c15982910601 0x27743a84a3187ae 0x29662d1887493bb 0x297e1eb81e906f9)) (q (w 0x136a537c51909a9 0x14843254a7f825e 0x252425b4aa3873a 0x1eb2553c9091293) (w 0x28fc4a44ab580c6 0x1bb419949498996 0x2522560c34700aa 0x12fc09f82970946))))) (q (q (q (q (w 0xddc1bc827e9293 0x141432588829593 0x17042eb888095a3 0x1e3c441863d0c92) (w 0x1c944a487830c22 0x128c51f84b715a2 0x198425f813f052e 0x2b24123824306b2)) (q (w 0x252607a820310fe 0x12da568c5290c95 0x252419946eb8dd6 0x25261a38ac10dda) (w 0x9e415682b514bd 0x2526330894904de 0x28fc0a1ca350285 0x40403182970946))) (q (q (w 0x7740f888070f4a 0x1bb41e981a103d2 0xd1c09f86611292 0x25ac40546ed897e) (w 0xf624a4c0f50202 0x2a8c43b496b83d2 0x1bb41984a5f8cc2 0x1824441839d14be)) (q (w 0x1e343ad4609868e 0x15c02c83348ddb 0x2b06280855894bf 0x1602569c46b0bc5) (w 0x1e0c3b74ad98c3e 0x21ba3b7c75d0be2 0x90a304c3470c12 0x8642bf4adb856a)))) (q (q (q (w 0x1dbe3b7857e95c3 0x136a571c04d02a9 0x297c56d4ae58252 0x4a426d83350666) (w 0x54c0f180f095b7 0x2c001804d02aa 0xcd419982b50486 0x266e4cd863c95cf)) (q (w 0x1e0c3b9878f0dce 0x15bc3a8875315d3 0x227c2d488ab0b82 0x158c2ca80e506e6) (w 0x78c501889e95d7 0x82c4428aeb0fd6 0x20bc44e886f0672 0x2bb630487c9114a))) (q (q (w 0x1ccc195862309a1 0x187419547338de6 0x2bc648a85f095df 0x18bc579c6531159) (w 0x18ba576caed15eb 0xe743ee4af78cc2 0x160410c833115f3 0x15bc3a7878d0eb6)) (q (w 0x1f3c2d487db0b82 0x1f1c10585630b2a 0x2bee31387c50672 0x2a722bdc57b0be1) (w 0x15ec2bf87dd0b9e 0x1d3c3c6875b0eda 0x16a43ed85c10ade 0x16543138afb0f9e))))))) (q (q (q (q (q (q (w 0xce43e3820b0ac6 0xe64564457b8f8a 0x286a3a7c3d707b2 0xbc4172827f1592) (w 0x2a8c3ee4a1b8e9e 0xce43e3857b0fa2 0x15ee57b86610f8a 0x18f2551c15f09dd)) (q (w 0x2bee25d8a419482 0x15ba57ec7830ea1 0x82431e8aff93ba 0x16a447c4b018b9a) (w 0x8244ca4b0391a6 0x1d4425d856f07d6 0x26bc2b647258e4a 0x2c1e3b9875e960b))) (q (q (w 0x1bb62c086ed0e45 0x2c02244c4890abd 0x4a44e9472386ea 0x13e42ae49d395b6) (w 0x17f41eb4adb8a32 0x222c46b839d0c92 0x7bc2d488750672 0xe7447f4b018cc2)) (q (w 0xcc415682429613 0x2b9c0928b0907ae 0x21344408339112e 0x19840f782471602) (w 0xab409282429613 0x2c2e19883330406 0xc21084d30821 0x3c4216842f07de)))) (q (q (q (w 0x13c406381790a02 0x157c2b0815502ae 0x2802586c4990106 0xce44414b0f80fa) (w 0xacc3248b119132 0xa445858b0d0602 0x7bc12383d707a6 0x1c92589c5e70cc2)) (q (w 0x12cc30e830b1546 0x1cc42b6832b0996 0x1e0c3a686f50e72 0x1ad43cb87490f1a) (w 0x63435886b70d66 0x158c2e985d113a2 0x1ac608884a30442 0xfdc359c09d13a1))) (q (q (w 0x1ad43998191031a 0x1d743af87830ee6 0x1f9c0d286b10afe 0x21dc22084fb0222) (w 0x1e942828521126e 0xa04177855f0ac2 0x21f4403890d139a 0x21cc43f882510e2)) (q (w 0x179c1108339104e 0x1c961d1856306fe 0x1fa41b980e51335 0x1dcc27d878f0dce) (w 0x1d443a989370f06 0x27342b7855f0ac2 0x21b444488950416 0x1cc431487248e63))))) (q (q (q (q (w 0x19842b185c11622 0x39457447258bce 0x1ffc3a8875306e6 0x21441058a030ade) (w 0x158c2e088831192 0x7bc392839d0e67 0x1ccc58847259626 0x1bcc577863c8ea3)) (q (w 0x1d7c3cb87730f12 0x1ac4088857f0eb2 0x8842e08563034a 0xe8c40346b18c52) (w 0x24dc43b84410d62 0x157c3f385050a42 0x24344e68ac90502 0x2094438887d0f4a))) (q (q (w 0xce4413887310fe 0xe842b185c10e62 0xd645868751073a 0x19840f7872507b2) (w 0x16c4589837f0bce 0x16542bd8b090bce 0x2bb4304824715ee 0x22441ce88f48af7)) (q (w 0x2242358c87b0672 0xf5c585887b0672 0x7bc33082470d62 0x1824576857b0faa) (w 0x1ac62e786468af7 0x17e2392c3391115 0x1c9443a47319282 0x1c96330862f0b46)))) (q (q (q (w 0xe7432485850661 0x1d442d188d68ea3 0x1c96330862f0e4a 0x161e26d85870669) (w 0x1d6610c80f50669 0x1d7631785a3113d 0x15ee2bd872515e6 0x542392c7730ea5)) (q (w 0x18ba012c155004a 0x1d7e32e87538b3e 0xe523b9c2ad07ad 0x24de1e983d905de) (w 0x9fa4a0c5a30f9d 0xf641c9839905e2 0x2504317499b87a6 0x13324a0c7c90cc2))) (q (q (w 0xe4c13f49cd95b2 0x59e0b383569547 0x16421abc39d0661 0xacc3244ad9809e) (w 0x2bb648683d715d3 0x2742339c6730001 0x6940b98175011a 0x2bbe29084d6811b)) (q (w 0x2744e883750119 0x1ad40c8818d013e 0xcc204ec1a50d56 0x1ee2355c3990ee6) (w 0x207235ac8ff05ae 0x90a3b9c8970222 0x192419885db0bae 0xe9e1d683a69613)))))) (q (q (q (q (q (w 0xcc2585c5cf0c91 0x158c2bf4b138572 0x2c5e29084d8962b 0x2c6600280030279) (w 0x1eda58dc5cf0c9d 0x1c1a58ec2d505a6 0xadc0cf47078e12 0xcba0cfc3ab065e)) (q (w 0xb5c3ed42b7855a 0x9e41be4b1f8f32 0xfd43a3437d84de 0xe6415b83d68e8f) (w 0x2a9e2518aa6856f 0x149415c85850bc1 0xcc432586491612 0x170453a83c08b0b))) (q (q (w 0x2c862d488749613 0x16141bf8b091102 0x1e941b782d31106 0x91c437887f0fce) (w 0x1d7c4524b238c5e 0x93c16b8aeb1156 0xd0c2bd87eb0f52 0x78c0d081251646)) (q (w 0x2bae31781ef03da 0x2c963d482d71155 0x2c8c593c3430af6 0xcd4573875f047e) (w 0x78c0d0824715d6 0x220a575c1ef03da 0x2bac329865d164e 0x2c22575c1ed03de)))) (q (q (q (w 0x16140d3836f06fe 0x16c450187330fce 0x18bc2ca824710f6 0x220416a887f10e6) (w 0x4944038b2114b2 0x16163178aeb0242 0x19ee394867b0c7d 0x21bc2c28a5915cd)) (q (w 0x227a2c2c62f048e 0x227a394c3430b52 0x55c01580bd0932 0x2b3c0aa473380ea) (w 0xb5c3d4873313aa 0xb0439488ab0e67 0x16141a1857b113a 0x1ad22c2c62f15d6))) (q (q (w 0xf6431785a3161a 0x1ad61db857b0582 0x1ad41eb839d11ad 0xf5c1ce862f1602) (w 0x16141db857b0582 0x1c2435c458595d6 0x1ca609081508d73 0x16144eac6531105)) (q (w 0x22ac16087329407 0x280c1a1857b113a 0x161432e866115d6 0x1cce590862e8b0b) (w 0x21b419e886f0cc2 0xf642d18b0c9407 0x21d4567c6610c5e 0xb5c3d2886f0582))))) (q (q (q (q (w 0x14fc4db8a031102 0x1614436833d0af6 0x2bae2c186469407 0x16a44454b0d89aa) (w 0xce444286610c5e 0x2b3c4454b238686 0x2c8c44b82d70f4e 0x15ec44282c103de)) (q (w 0x161450183430672 0x1f141a486088b0b 0x26343e746098b0a 0x15ec0f88b1f1407) (w 0xd1c1a187c90cc2 0xf5a567c5850c12 0x15ec1608acf15f2 0x1f2433083390f8e))) (q (q (w 0x18242c283470686 0x2c0435a88388af7 0x7bc33083570c5e 0xce441787c11056) (w 0x80c4138343068e 0xdfc325457b8af6 0x192a2c2c61d064a 0x16f42f246098742)) (q (w 0x10461f384108bcb 0x103a2f0c5bd0bc1 0xf9c206440f87ce 0xfce1f283f2881b) (w 0x9021f8c3e507e1 0x80c12242418406 0x90e1018242848b 0x85a2f1c5bd0bc5)))) (q (q (q (w 0x16f456942178402 0x2b3e32e898c8d6b 0x8c2116c1fb0459 0x7ec117423183f6) (w 0xfee1ef83fa845f 0x84a1fec3df07f9 0x16d42ea421383f2 0x246e19d891a8bab)) (q (w 0x271a4c1c1331305 0x21444eb49c780e6 0x25360ef894c93af 0x2a0a480c6271201) (w 0xf944e54a838686 0x252608389489397 0x24da4d8c4e11361 0xcec493493783b2))) (q (q (w 0x27f61a189fc924f 0x274a2c2c6110b09 0x19c400049d3863e 0x19a633480008ce3) (w 0x11a000c66f0001 0x1a3406240478cfe 0x19fe34780c48cdf 0x9b2062c6910189)) (q (w 0x1b44136468d8d9e 0x9b636a826c8d1f 0x10aa348c7110855 0x1c5c21546cf8e26) (w 0x10ae38c842a8da3 0x1892277c73909dd 0x1df431246d58ef6 0x18963bf86248e23))))))))) (q (q (q (q (q (q (q (q (w 0x19ba023c797008d 0x1e34277466f8f2e 0x1b563c686d489df 0x1a82388c7830e21) (w 0x1d2435b46a18e92 0x19fe3a4867e8d6f 0x312357c7090d5d 0x1e1434640c58e12)) (q (w 0x1a463c286908d1b 0x1a3a334c7870cd1 0x1e1c367468f8f0e 0x1af63c086bc8d9f) (w 0x1c32360c7810d81 0x1d9c00047098f02 0x9b63b3826c8003 0x1b42338c73d0ce1))) (q (q (w 0x1bf434346d18e7a 0x1a2e37e868a8d0f 0x5237ec8c10029 0xf9400a4435886a) (w 0x1c36419801487cb 0x521edc3db0029 0x10bc00a43e787ce 0x10ee21d8014885f)) (q (w 0x52389c85b0029 0x227400a47179162 0x1ce646480148e33 0x5239ec8c50029) (w 0x222400a4749916a 0x1dee45e80148ecf 0x523bec7cd0029 0x21cc00a477f9172)))) (q (q (q (w 0x1e0e3d580148f03 0x10fa00ac7ef0029 0x2421f40138026 0x3e007843e8013) (w 0x1c3221fc8490df9 0x20d41ed46fd83ee 0x1c36411871287b7 0x1c62389c8390e2d)) (q (w 0x214439c4717905e 0x1ce6426873c8e33 0x1d9a39ec83d0e91 0x21143bd47499056) (w 0x1dee3e0877c8ecf 0x1e023bec8410efd 0x1e843c1477f904e 0x563f180148f03))) (q (q (w 0x1b8a23cc34308f1 0x46c38b46e38416 0x82c2ba4783824a 0xc241838a0a8f0b) (w 0x1e36489856e8f0f 0x1e5e092811b07c9 0xd9c1e286770e01 0x188418a47a181ca)) (q (w 0x1e543c7867d15fa 0x82c2ce85c10c72 0xe1c08883248c43 0x146c292800e8f57) (w 0x1f8e14782168f9b 0x169c4e387ef84ce 0xe9c19948338476 0xa1c22389949093))))) (q (q (q (q (w 0x216e2b785710b66 0x21ce28985110da1 0x1092444c3871131 0x46c092879707ce) (w 0xda41b787e6913b 0xc240ad866e9163 0x63435981908cdf 0x24e204fc191013e)) (q (w 0xcdc0c8c305073e 0x46c386439f870e 0x46c3bf46b3824a 0x8e42c648b5824a) (w 0x96436485f89173 0x1b2616b80630902 0x1b9c45ec7250add 0xc54462c6191183))) (q (q (w 0x1704105859d0c42 0x271e1d083d69193 0x2a8a569c9b30629 0xf641e982e305de) (w 0x188430e88c89547 0x2be6494863e8c43 0x1704580ca750789 0x186431b4b1f85aa)) (q (w 0x2c8e48989290ade 0x283625384a51419 0x52c548ca910979 0x19e65308678964f) (w 0x298610e82231415 0xbbe17782e304fd 0xf3a594c0f90cd9 0x11f42154b2b86fe)))) (q (q (q (w 0x88458a4b2d88ee 0x2cc62848544965f 0xf12599c30b1415 0x16d42f84b3585aa) (w 0x7e41294b378b66 0x1a8c3bb4b3983f6 0x1e9c0f287e89677 0x2cfe596854a967b)) (q (w 0x3e45a0c30d0649 0x2d161cd83329687 0x2d1e44c83a31011 0x2d1c1cd839d103d) (w 0x34c07b8144968f 0x188c30a83249693 0x1a644b38921096e 0x185607f81450d36))) (q (q (w 0x16025a5c5cf0bed 0xffc48e4b4d8442 0x17ce59d85f2969f 0x2400780130e2d) (w 0x2d4604980bc9677 0x1c625a9c21f064d 0x2d5647e8009001e 0x2d5e04980790179)) (q (w 0x5225acc47d0a95 0x15ba5adc05f01fa 0x2ca25aec1f903fe 0x33c0b94b298206) (w 0x7940e7879c96bf 0xf8c2e0856c96c3 0x16e431c4b6387ba 0x17045914b658b66)))))) (q (q (q (q (q (w 0x1bea5b4c1f916cf 0x2dae1a5838f04da 0x135a5b6c5b90c6d 0x18cc31d45338a66) (w 0x12d25b8c36316df 0x1b6a5b9c3e107ba 0x16dc2b746db8d1a 0x2dde150832296eb)) (q (w 0x18fa5b6c5b316d9 0xfac3444b79850a 0xd7c5b74b7b8b96 0x110c538863696fb) (w 0x10c2c04a718b96 0xa8c14f8b148087 0x18406f814a8547 0x12f41f58a0c96ff))) (q (q (w 0x1a6225ecb73096e 0x1040214047808e 0x1b7e33686de8087 0x15b25c0c5d70c19) (w 0x100c2c54b838ac6 0x2e1e2b18042970b 0xf925bac5b316e9 0x17c5544b898066)) (q (w 0x2e2e01082549553 0x30e06980c3096d 0x9625bcc28716f1 0x9625c6c20d00c2) (w 0x2e460a58b8f952a 0x2cea5c4c2011711 0x3fc1934b3b9152 0x2e5600983e69727)))) (q (q (q (w 0x5225cbc65912a5 0xb2c36b4b99920a 0x3c39e42c38586 0x2e6e46f80130012) (w 0x136a1c8c6fb0721 0x52a37dc405026e 0x1a8c5bf469d8d3a 0x2e7e3148b2e973b)) (q (w 0x2e862b786190c79 0x1964178890d0c91 0x2e964ee856c9747 0x2e9e2e584430c6e) (w 0x1664597845f0b01 0x2cbe11086290ac6 0x109a5d4c75b0b01 0x191a5d5c5a10806))) (q (q (w 0x19b25d6c6510bae 0x2d265ad8b4916fe 0xefa3b1c6f70ec5 0x248c1904a37946e) (w 0x264c36249238292 0x23f40098b549327 0x235c29a881096ab 0x25d64ba854496b7)) (q (w 0x2a5612b8a950291 0x152a5bfc5c10bf1 0xb9413f4baf88fe 0x170434442e585e2) (w 0xffc2028b9485e3 0x2ec63148b4c972b 0x23e4009800f0e71 0x1bfc49083249767))))) (q (q (q (q (w 0x17e453c8546976b 0x2ede1f7842894f3 0x18c431b4bb98922 0xdb42e48b009777) (w 0x2efe0368426977b 0x2f064d383f30849 0x16442c582b90481 0x2a363408a8c8483)) (q (w 0x12825dcc0791771 0x107a5e1c427134e 0x107a5e2c4270052 0x8842764bc787e6) (w 0x2f261ac863e89db 0x15145e5c969096d 0x2f3e15e85e0979b 0x1e41f784910841))) (q (q (w 0x2c5412485f097a3 0x135a124c7710ade 0x19225e9c405026e 0xbcc173827f0752) (w 0x36c25b42e78c1a 0x183615183c285e7 0xc925eac36d0789 0xfea5ebc0ff070e)) (q (w 0xfac4854bd9808a 0x242e49489670b96 0xc8a36dc6db05b5 0x2f6e3148385044e) (w 0x2ca45eec22b064d 0x2ca636b86d30ce2 0x116e22d84570af9 0x2ca25efc52b09a9)))) (q (q (q (w 0x8d42c64b298c52 0xda431c4be18b16 0x160c235840e97c7 0x140c21884fe97cb) (w 0x16a432f862e89ff 0x2f9e242855e8a07 0x254c4354be98a4e 0x108424680090a3a)) (q (w 0x18bc2d18be90822 0x214c19b88570cc2 0x215403e81570062 0x47c09081230e1a) (w 0x29a5f5c8670232 0x29e0cd81990576 0x1234009851d8a3a 0x10dc28e4bed890a))) (q (q (w 0x149c280855a8a3b 0xcdc42a45278026 0x2fc6294886a97df 0x1474293842d014e) (w 0x1c3406480eb17da 0x5440aa80710106 0x3264338beb004a 0xc04159864910d5)) (q (w 0xf4c1eb8291159e 0x1784324451d8cc2 0x1474171886b0a4a 0x18bc2d183d7159e) (w 0x5e41be451d8cc2 0x126420e830102ae 0xa4428e855f0aba 0x19841e9862f07ae))))))) (q (q (q (q (q (q (w 0x194c4354179959e 0x21ac15c86488a3b 0xcc419980550486 0x215428e862f0b46) (w 0x214c0bc8857066e 0x14765f7885282f3 0x2c3c04181550d66 0x69c0d887e50f46)) (q (w 0x168c23684108a4f 0xac2148421016e 0x1acc09481250062 0x55c0aa851d0106) (w 0x14f228ec4990106 0x11442b0855b0ca6 0x10841f9842d0862 0x214c1b48b088a7b))) (q (q (w 0x149c1bf8acf10d2 0xb640648179100a 0x2b3c434851d0f46 0x149e1ce886a8a3b) (w 0x2a22adc3a110d5 0x14623882bb00a2 0xac22981770135 0x14405b80bb0526)) (q (w 0x157c2b0815702aa 0x1042028c4990106 0x1084269809b88d2 0x2ee063870d0062) (w 0xc09380570a79 0x2ee0ab81550176 0x18cc1fb82271329 0x1c44268832b0c62)))) (q (q (q (w 0x39404e8a070de2 0x4c22084fb0fca 0x21ac48685250502 0x20844338853060a) (w 0xdfc411886510b2 0x18a427885050ac6 0xc041ec409d8946 0x2b9a0bbc27306a6)) (q (w 0x272149c8230d66 0xed4290885f0222 0x1c4386829310aa 0x157c2b080bb00fa) (w 0x18bc2d18863100a 0x198402881770f46 0x148409e4051959e 0x19841ce86470f9a))) (q (q (w 0x55c0aa80c710d6 0x1214246841d0bc2 0x168c567886700a2 0x215c2ad86610c5e) (w 0x14606481790a3a 0x2764e9840314fd 0x2ee08c811f0e19 0x18bc2e785950be1)) (q (w 0x1dc443586530c92 0x18fc584879106fe 0x21a416c836f0b82 0x1f943d18857159e) (w 0x6840f181ed03de 0x161c4e9405180a2 0x14442e40c98252 0x186430f8afa80a3))))) (q (q (q (q (w 0x12ec30d863c82ef 0x1d5439289b50f22 0x175c5d141798ada 0xc06027840e8527) (w 0x2b621dac1231301 0x3943f2441d809a 0xcd4026815288e3 0x17045d2863e8a3b)) (q (w 0x253c265453d86d2 0x1b2c42f455b8a8a 0x283a359c5050a1a 0x259c4c283730c36) (w 0x90a378c5450e82 0xcc43a881250572 0x195454e862f0666 0x149e293886b0f9b))) (q (q (w 0x21ac31f865114b5 0x281e2a287411252 0x274c52dc16d0669 0x138442f812909b6) (w 0x2cb2503c62f140e 0x5cc048815f0d16 0x5540ef87e502ea 0x217c3d181290106)) (q (w 0xc4410784e10902 0x25cc2b785450a8e 0x1e3c3c986af15fa 0x18fc1f583ed0f2a) (w 0x21a42b185c10a7a 0x16542d185a910c6 0x219442c8369140e 0x215c0288861036a)))) (q (q (q (w 0x2184359885d0a4e 0x2594435452780a2 0x194431746b38242 0x149c3598804940f) (w 0x1ace32a89528a4f 0x2b5c3f2495390d6 0x17f41ac8ac910d2 0xf5c32483d30566)) (q (w 0x219c32a83a30c5e 0x21ac27084a31046 0x218419b885703aa 0x149c42a885f00a2) (w 0x16a45b3886895af 0x1954317859510ba 0x259c25b886b0622 0x44428684cb0e5e))) (q (q (w 0x13843158ad7100a 0x144430885f0946 0x149c42a833710ae 0x11ac2c185e08623) (w 0x160e26a86090c8e 0xb04304c4810bf1 0x219c39683d90f46 0x2bb45644ad79046)) (q (w 0x12044bc4ad986f2 0x160c2828ad70eea 0x1e8c2ca85e70b82 0x21a443388230e5a) (w 0xe5c3d181b305ca 0x2b641e9872d07b2 0x208c43389a1100a 0x16a442e497983c2)))))) (q (q (q (q (q (w 0x18bc4bc886a95af 0x19d633a809092f3 0x2cb4048c68b0121 0x14142a3848108fa) (w 0x83c0af886b0b06 0xc6c0ba81730422 0x1e4c33e86af12e6 0x21a42e0863f0f2a)) (q (w 0x219442c81a915ae 0x160e1b980e5060a 0x160c40289a110d5 0x2a8431789790fca) (w 0x215419b88570622 0x14602888610a4e 0x29ea188c50d0ab5 0x103a293c2d90902))) (q (q (w 0x160e26d84d908d2 0x55a345c11f02a9 0x156a4bcc1510096 0x2b5e5078aa18c36) (w 0x18fa028c05110a5 0x2bb624089ed93da 0xcca57dc5050c95 0x19543254ba58252)) (q (w 0x3ac076870c97d7 0x162c0b6858c97db 0x2fce48f84ca97df 0x15125fac1b51449) (w 0xaf45894bf789ce 0x2fe631389089627 0x1443e1834510a5 0x2ff623785e097f7)))) (q (q (q (w 0x90a11ec23d06ad 0xccc5898bff80aa 0x300e54e83571803 0x19543174c05873a) (w 0xd5c3a88c00980f 0xcec42a839d153a 0x195402887c310a6 0x1465fd8857180e)) (q (w 0x2fee1bb82ef1479 0xf62028c05110d5 0x1602600c1e505de 0x100c20f4c0992ae) (w 0x2fee5fd89369817 0xf4c32682b31591 0x303651e81cf0746 0x303e0ec82ef079d))) (q (q (w 0x2172307c4970c1d 0x1332608c62f0b46 0x165c2b74c13923e 0x12a42ad4c158ac6) (w 0x2de41e24c178a0e 0x89c5994b7986da 0x2cce19083251686 0xc8a60cc4970abd)) (q (w 0x133260dc1fb03fa 0x19443234c1d820e 0x30861b48620983f 0x22ba548ca910289) (w 0x1ec5004c23961e 0x309606c81449403 0x309e19f81c70289 0xf841ef84e31839))))) (q (q (q (q (w 0x26ac18b4c298c56 0x14340d4855a9857 0x39418b4c2d8222 0x30c62be88ba985f) (w 0x2d32619c08702a5 0x19325a6c3e307be 0x2f1a326c5d90a6e 0x168c45d4bc7978a)) (q (w 0xf8c1ee8a18986b 0x24464888756986f 0x1d5a245c48b0abd 0x11a426d4c398cfa) (w 0x7bc0a84c3b89b2 0x30fe19d8324987b 0x532620c30501fe 0x962621c1d30102))) (q (q (w 0x2ed41df4c458d8e 0x311e0f08150976b 0x1512624cb631185 0x168c4d34c4b836a) (w 0x19444c64c4d8806 0x31462e7857c989f 0x3122629c6530c5d 0x22bc3978acf1226)) (q (w 0x22cc088862b09a2 0x14142948521101a 0x2d32624c3e107be 0x315642c8b631382) (w 0xf7c4df86b10af9 0x76c2af46b187c6 0x135402b84d883b7 0x16bc62a88c298af)))) (q (q (q (w 0x168c4574c558b52 0x6d41e14c599176 0x195444d4c5b870e 0x15b262ec8c706d2) (w 0x102c2c84c5f8c6a 0x318602a84da8817 0x78c2ae4c638b22 0x138433d8b7298cb)) (q (w 0x319e2e0887106d2 0x10745e04c699136 0x31ae00185a3080e 0x31b63238bcf0c95) (w 0xc5a62ac59518a9 0x2712637c305066e 0x6b41df44f589ea 0x2c405349c5870e))) (q (q (w 0x6640a7804908ce 0x2c604384268093 0x2d32233c653118d 0x31243584b4d8c52) (w 0x221c62c8629118e 0x2d8a358c62f0b2a 0x14a40ed4c498b2e 0x1ac43a68c4883b7)) (q (w 0x22ba358c62f18b2 0x119c35888c3159e 0x30d662a8c348d63 0x18ba624c5ab1185) (w 0x316632e8c558b56 0x168c42c8b4d1175 0x221c58388af0b5e 0x18ba5a6c62f0b2a)))))))) (q (q (q (q (q (q (q (w 0x18dc30888af186a 0x17044438b4d0f22 0x30d632a88c6969b 0xda418a4c71969a) (w 0x22dc6388c6898e7 0x317431f4c698d62 0x21c44da85c10f26 0x90262ecb4d16e6)) (q (w 0x318e2d1840318c6 0x2032638c0f50649 0xda433189a113f2 0x31a44598b4d0bce) (w 0x1ac445b84e70f96 0x221c19b83b718ba 0x1ac461a889a8d63 0x231a358c871169a))) (q (q (w 0x139c52b48878ca2 0x2d36443862e93f3 0x22bc35888c30b52 0x22fc41886da8d63) (w 0x20c60e083be8db7 0xefa45fc50d0a89 0x125c2144c35836a 0x31a611c826698bb)) (q (w 0x49463ac07102a9 0x1476092851c98ef 0x26be5b189af16e5 0x195435a4c7989c2) (w 0x25bc44d8b1318f7 0x22ec42c8c6717de 0x16542cb859d0c5e 0x319e35885e718f2)))) (q (q (q (w 0x3d410c895b1019 0x2dca406c8c70a1a 0x20342c04b738e42 0x247c4df84c7099a) (w 0xf8c1f083df16e6 0x25721f1c6270d62 0x16644578859110e 0x2d321f1c4e107c6)) (q (w 0xf8c406c8bb0b3e 0x12ea443cc671186 0x684067854712d2 0x10a40aa815308ea) (w 0x274c28285af010e 0x4a445784d912fa 0xf741f088871166 0xf8425d48878d62))) (q (q (w 0x312442c496987ba 0x2d362ca8c3716c6 0x3940a881e30fd9 0x308a4b4c969019e) (w 0x39425d4b7383c6 0x1fb2611c3dd07c2 0x46c1ed8c2316e6 0x1d544da8969024a)) (q (w 0x1ac444388b7169a 0x119c317496990e2 0x221e44388b712d2 0x54a4b4c2390669) (w 0x14ea5a6c0290062 0x64c1f986450862 0x104c1ff81550c5e 0x29fc19984d9082a))))) (q (q (q (q (w 0xf6a209c129169a 0x4a45a68413133e 0x22ca1edc6b1110e 0x22bc45b83db09c2) (w 0x4a458b88c68827 0x269a20ac6b10826 0x16bc04382370822 0x22bc209883515ce)) (q (w 0xfcc2168335082a 0x105644386b1169a 0x2bdc42c84791135 0x86420a85a30472) (w 0x2b3c461833510e2 0x10563588413115e 0x1fb4458867b1845 0x17040f781e31136))) (q (q (w 0xa4018815710e2 0x2b3c46184150f2e 0x104c4438835115e 0x2d341f840298d62) (w 0x2b3c4d788c287e3 0x104e457802907b6 0x141446386530ab1 0x11243a6891f098e)) (q (w 0xf7c1f98b6308a2 0x189c014888707c2 0x2d3448f8adc882b 0x230c5b184150e9a) (w 0x221c1f083df159e 0x22cc31388af0052 0xf8c46140298826 0x22dc20988b318f2)))) (q (q (q (w 0x105640680298052 0x230c6338467116d 0x22ec2d1862f082a 0x22bc20988b30052) (w 0xcc415786b48053 0x8e4134896f0b1a 0x21644578653010e 0x179c633859d116e)) (q (w 0x1ac401485950c5e 0x104c40688c28827 0x25f41f844139176 0x22ec20988b30252) (w 0x22ca1f8c6b1110e 0x197445b83db07c6 0xfc42cb88c3115e 0xa601485950c5e))) (q (q (w 0x3321edc08702a9 0x384498416b82d6 0xe040608a0a87c7 0xfc61918bdb064e) (w 0x263a209c2b30bc5 0x13c208441585ba 0x112620f842908d6 0x28a2233c03107e5)) (q (w 0x8b22acc9850352 0x1e5e2be8581054e 0x20360e481b50f39 0x19ca41ac1c71409) (w 0x1dea443c0d701ce 0x1f64004800f0026 0x1214246800e9177 0x18ac49a8324931f)))))) (q (q (q (q (q (w 0x26be48f8921020e 0x2eca502c35304fd 0xc5a514c8f90012 0x47c4d147878f0e) (w 0x2b761b9863a9347 0x1782146c28d0c7d 0xc5215fc2bf08e6 0x24a44d48371051a)) (q (w 0x11ce56c83d2851b 0x31ca56cc45707f9 0x213a573c1f903fa 0x2044104b638caa) (w 0x2dce16c82d50f3e 0x21c2d2806f0b05 0xda44d98ae69767 0x308e0d089b3904a))) (q (q (w 0x20b45b980cf02a2 0x213c328884b16c6 0x20b4611814e986f 0x3944124c2396c6) (w 0x1e7c0a681df0fc2 0x212c61b8c2305b2 0x2d8c416884f0ca2 0x194c4274c23819e)) (q (w 0x20845498250986f 0x18ac193807b0de6 0x464414883b0dfa 0x7f40fd81210246) (w 0x12c02d80f503f2 0x20fc0da89b28dfb 0x1bf637e8801186e 0x212c4d9c651109d)))) (q (q (q (w 0x2d8c41686fd16e6 0x26a457388248dfb 0x20ec31583270dde 0x7ec09081231052) (w 0x3d45b1882d03fa 0x1bbc4d48ae696e7 0x31260fd83870642 0x143431f85ed0a8d)) (q (w 0x194c328883f1096 0x1c043ca83c5109e 0x1ba44d4867d12e6 0x4a441d8ae706d2) (w 0x55c0d08c491052 0x3d45b988010dfa 0x308c4128b63105a 0x8e419845ed819e))) (q (q (w 0x2dce2e0856e8dfb 0x308e11b81250669 0x52a59cc2d71671 0x41c1934c4980c6) (w 0x7f425186d498cf 0x1e3436341ff83fe 0x1e362e08b5c8dab 0x10324e7c39d139d)) (q (w 0x212a206c58d08d6 0x16542d58b5d0b82 0x20941a28ae698e7 0x22fe0d788be98f3) (w 0x31f6412834315cd 0xcca63fc21504d5 0xe744274c81873a 0x7ec19d8c669907))))) (q (q (q (q (w 0x213a633c82503fa 0x1e5456a4c85980e 0xcdc5738c878cfa 0x20b2644c82506d2) (w 0x2f82644cc89190a 0x26cc3174c8b8bae 0x20da4d9cc891096 0x17b41e84c898b52)) (q (w 0x20b41ac837f0582 0x19f460d8a230632 0x1b1c19c84791192 0x1e345b488210eae) (w 0x7e40fe81fb0b5e 0x212c41b8595104a 0x2d72464c9b31912 0x7e40fe83150c6a))) (q (q (w 0x1bbc48989a9104a 0x20b46398c069367 0x26cc19c83371042 0x7fc4278913104a) (w 0x20b20ffc8c90dde 0x16544128337180e 0x18ba4d9c84f03fe 0x7f44d983190bda)) (q (w 0x1bbc4d4882503f2 0x7fe0ff85951192 0x20043f0850d0de1 0x7bc0ea81e1107e) (w 0x2b2a464c8250342 0x7e40fe837301ca 0x7f456549b3904a 0x20da511c82503f2)))) (q (q (q (w 0x2d766428acb8b5e 0x11ca5b4c5af15ed 0x211c0fb884f073a 0x20a45b189b30fc2) (w 0xf4a0fbc8c903fe 0x15ec31083591906 0x138441f866103de 0x20840ff882903ee)) (q (w 0x3214644884b16ba 0x27f441041f7904a 0x18bc6448acb1096 0x20941b481fd03f6) (w 0x11ce0fb882d03ff 0x54c40080f50621 0x2aec04381a10396 0x17b43f083431042))) (q (q (w 0x138451189b3019e 0x128c41b8c37107e 0x7dc416882506d2 0x256463341f788e6) (w 0x1efc41281f914ba 0x26d425b431183ee 0xd1c54d84738dd2 0x210a3f0c82501c2)) (q (w 0x8e407a850517f2 0xd5c32a83330c96 0x208448f884f1906 0x7dc3df84e30fc2) (w 0x20b418888290946 0x19f418d882506d2 0x7f425b872b0e42 0x209407084a303f2))))))) (q (q (q (q (q (q (w 0x7de0fb87bf09c6 0xc46160835907a1 0x2a6c18c85ed0f7d 0x17b641281f903fa) (w 0x18ba3f0c4630ac1 0x18ac41486550ea2 0x7dc3138843109e 0x20062cf8c8a8ea3)) (q (w 0x2f84198864303fd 0x11e44108acb0472 0x18ac414882503f6 0x20044258751105a) (w 0x7dc3138843109e 0x213c6448a0683ef 0x11e61fa842483ff 0x1d4641283471535))) (q (q (w 0x170441bc3690c7d 0x20940ff884b107f 0x213a421c67d0f2a 0x211e19984d90c8a) (w 0x1b9c3928c731909 0x1e32421c843105a 0x1c940ff884b0b3a 0x210e42188210dce)) (q (w 0x54c06783690635 0x1efc41081291766 0xcdc1a283431052 0x7f42f68b63105a) (w 0x20940fb883b03f2 0x210c63c484f9086 0x4a45d981529193 0xc6c4108829019e)))) (q (q (q (w 0x2b9c1b48c7d066e 0x7e40fe88c90f7e 0x210c41281f71076 0x1e7c0f583d89367) (w 0x94c59c83590582 0x3244148339062a 0x1d5c3668acb1042 0x7e40fe81fb0f1a)) (q (w 0x7fc42581f71076 0x213c2ca8843104a 0x20820fcc9b3105a 0x7e43df87511596) (w 0x7ee64281f99086 0xcdc4148129108d 0x1efc42188250bda 0x20ec0fd882d1192))) (q (q (w 0x7de0fc862f03ee 0x25f20fcc07b02ad 0xa43e541fb823a 0x7f622884668053) (w 0x19ba0ffcc290051 0x18ac3d540d581aa 0x17b61a08aa888cf 0x160a337c33f17ad)) (q (w 0x18ac60e45838016 0x1e3619f89c48ea3 0x20ca1f1c33b07c5 0xb445de479f8006) (w 0x3bc00280f28f57 0x3ce2cc8b9e81df 0x2f023cfc0730f3d 0x136a3dfc4250062))))) (q (q (q (q (w 0x158c50c47cb818e 0x209655a87ce9043 0x20a62ee85250c8d 0xd2c06080431415) (w 0x94c18c83150542 0x1b3433e8a15064e 0x88431483050dee 0xa1418a434b83ee)) (q (w 0x1b3433e834b04a6 0x94a142c221060a 0x166415182ab1326 0xd2e07982210c52) (w 0x8c02180c10ce1 0x248418c8571064e 0x1b1c36289a91226 0x158c18f86b1060a))) (q (q (w 0x8842cc820b0c52 0x6c18c46c583ee 0x1ac4182867d050a 0x129c3124285863e) (w 0x216c00e86710c62 0xf414287570ae2 0x1b5c362825504a6 0x1604597831f0d62)) (q (w 0x158c31482210b32 0x16d410583050696 0x18921a5c1f701e6 0x7dc2238633141a) (w 0x15c42b782870696 0xc7c35882850eae 0x94c07985b5165e 0x16642c08255007a)))) (q (q (q (w 0xa162b186290442 0x16d436985c50ba9 0x952143c1f70eca 0xc72111c22300be) (w 0x30e42b846c59356 0xebc32547658632 0x5144998908905b 0x187431186ea9067)) (q (w 0xb6c36d86de8dd7 0xec11646db83ee 0x1bc11b8266845b 0x49c08e87188dbf) (w 0x2c00180f09077 0x1b3c39d85148017 0x14562e1856c81e3 0xc36085830d064d))) (q (q (w 0x7dc332869301d1 0x207c28688e281d3 0x1b3e24088d48d27 0x242239dc7e10ab9) (w 0x1f862708543129e 0x41c085811301d1 0xa7c15385f681d3 0x210e1d18ad0854f)) (q (w 0x1b8a423c23906ad 0xa6c502484b9226 0x26440be817f0576 0x10408b419b8336) (w 0x135a08bc3250646 0x136214dc04b009e 0x135e29182bb825a 0xff2291c40314dd)))))) (q (q (q (q (w 0xc1c48c43fd8e1e 0x4040d681488e1f 0x23260fb89d0909f 0x2982046c1f70119) (w 0x7dc42d491983ee 0x19960fb866490b7 0x19a2000c1f70001 0x7dc506466983ee)) (q (w 0x19ce0fb86729267 0x19c2336c1f70cd9 0x7dc36b467183ee 0x27e0fb809e8daf) (w 0x1b4a36cc1f70db1 0x7dc34646d383ee 0x1a3e0fb868e8d1b 0x12f2136c1f704d9))) (q (q (w 0x7dc4ca44bd83ee 0xb0e0fb82c2929f 0x2daa4c9c1f71691 0x7dc594499583ee) (w 0x27160fb8b329367 0x1e1a1f8c1f707e1 0x7dc443478783ee 0x221e019821683ef)) (q (w 0x1b0e33886c3045d 0xfe0c6803f031d 0x1b5a0c6c34300a1 0xfac25a418f8ce2) (w 0x27f6094833493a3 0x28161a280e1145d 0x282e2d7808704d5 0xbc016816f0301)))) (w 0x2d800a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(5,10470203527),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,87971199107205),(20,548888),(22,544759510679549850211432243333),(31,86441664369572614550798343),(33,108203214755541699262603271),(35,84929621543246900267909127),(36,549708549720457967030062203028),(40,11274756136),(70,386578382675346380550001040468561434411025),(72,15089778950056423038980),(77,1035950524204638342),(78,7933005275836798148755),(79,3189150858733424164177580376726053472253952017),(83,549707643026093256057979797638),(88,8560226109437932544153),(93,6198822165229935296552),(97,1531272253495500819),(98,130869245464505973024653331),(100,1049456922959610009),(106,124824616379946375282081811),(116,215421516141055859897210675204),(119,10470228117),(120,262472306053458110236139733022),(121,1612349146650828841),(139,421996328048354498179238603032272612556818),(157,963859941059395735),(161,26599393441678863657762824),(179,855787295844065437),(181,986374640124461203),(182,127006949040225),(187,486443190145482772),(188,3984965148163143335956),(193,66497856775238581375606917),(198,92363339276341),(199,262463237744553761983627837444),(200,215420307399721715249061290004),(203,963862685005815845),(205,318541185977412686956187226029941211709588),(207,8191178623676855869590),(237,9445881507353287975057),(251,1842008535035191302),(252,761196308224704645),(253,1040449724912705683),(254,14832672917),(255,188022327369783),(265,10773132750418941878276),(267,11544076420),(273,732891939128536606404528775175),(278,10846928735012546469897),(279,10847144907794660253702),(280,10847144912193109417990),(282,15503777959),(286,1148544911525994671),(288,8560329690579020873862),(289,1035923583082487942),(290,1035927981531652230),(292,578539513939236769778528472925482716512297),(310,1806001728584532012),(322,59488956659650241290534362150435323908),(323,14610321265865221685294),(326,1878031834496253997),(329,77077913385045457242562722),(331,117657945448500),(333,122060220211335),(337,13208400238713585934383),(339,13577312602188096593959),(347,9445602261084432236694),(349,122060220391571),(351,131957436235919),(353,14905446628855839596585),(370,8892384591956164354210),(371,42540468476325277764821471385024192657),(375,8633945523490613641361),(376,1878063174000508996),(377,1531272257320755225),(384,1035941177416278153),(390,93696104843579114092019731),(392,1153027620230111281),(400,11437260579666835849238),(404,93696104703966975753502742),(421,886396200108261897898589257769),(424,1270082716897075218),(426,544751652698575308123723169932),(427,140200686051494),(446,12685009052),(456,14757679017633627095070),(458,8633945526239057166495),(463,26296534923593984560586772),(467,9408893424920318804130),(474,123709487833241),(493,905316444572688534),(497,10330568524685056933913),(498,887298196832829572),(499,896305396087570564),(504,231980319633815929411054522488411987144528029234020356),(505,13691822212),(509,1468220762757849094),(510,1837524728295251974),(517,1044962121572728967),(518,70126220897290830721892486),(519,1035941177416278150),(520,1035945575865442438),(521,1144046262788145329),(522,8633945523490613698722),(526,127558852092039),(533,15053020595190753755202),(535,923326993851793540),(538,932334193106534532),(541,986377388634980484),(543,129202415255684),(548,72241878047169870420320452),(550,9445818464106941358256),(556,140200014766233),(557,108203214755541699263078479),(563,93694961046367352297766943),(568,756690502862307349),(569,169880452743188),(572,1044945627622998087),(580,9445818456959444705440),(581,9445746397715132317841),(606,102762605773346755779280900),(612,12617996333166656798742),(615,1906764406486890619787100750528520),(619,123709487833235),(622,9408852905719019782279),(630,2089249140121645640189681982504982),(631,15385134048311459332122),(634,1153045214363123867),(639,15034196124),(641,16174883009),(650,13134590744420275560516),(651,1153061708313141463),(654,100615582810247),(657,1040455223679312073),(659,279807093712985201993234776081),(665,968387732626989206),(670,4169432588900238893109),(684,29319919509902465624694813),(685,292183169190859650092543246358),(697,104465886863513),(701,15099961385),(705,1035946125218201747),(706,767600205018230451037509443606),(707,1049465721200238742),(746,1648379043718479918),(752,1080995317645164718),(753,1144046262788145326),(754,1144045712428351662),(758,84628054247701536751951879),(761,84931208287543697500405808),(772,111225344855152483302244369),(774,59489443474633438989962801551258279968),(775,77380144848956865694474416),(778,217896187330714006963695591444),(784,508939747000229929),(786,15938536383717355175986),(806,9445881516149314142367),(818,1751936540138848260),(819,2810165),(820,1769950938648330244),(821,7084310920612692525120),(822,1787965337157812228),(823,93696104744499372198453273),(824,1823994134176776196),(825,1842008532686258180),(826,2150158270771006118234128973406212),(827,1878034033720860692),(828,396349756315967508),(829,22885007420),(830,3547445),(831,129660319644891343849947155),(832,3449113),(835,3350793),(836,1878060425221439556),(837,720663361822457991),(838,1751958533056086060),(839,1769972931565568044),(840,14352044320389790793794),(841,1144031963700273247),(842,118476722705714804257079302),(846,97019543903250137147932680),(848,3514649),(849,3547417),(852,2892061),(853,1153027619761283232),(854,3514653),(855,3547421),(856,1491011),(857,140202632290463),(858,1144046262788087982),(859,3514655),(860,3547423),(862,3252517),(864,3252519),(865,252559716987521837668862312452),(866,12580949705037439074324),(868,2292179711696774630600197338767377),(869,122060220588185),(870,3547433),(871,1080973868241920017),(872,14942340130748496445506),(873,1783483730447679532),(874,1337628469937061924),(875,1819512527466643500),(876,1842030525603495980),(877,18610368442077862137924355328336510980),(879,8560113501852780404871),(881,881506399244266207247021187092),(882,115154169283418501283086356),(885,48382538571796),(886,103065280022179525270487078),(888,3579091737046694494237),(891,3547447),(893,118210990366855),(894,127006345191593),(899,3547457),(900,3252551),(902,756685010740740136),(903,11363464597822077575193),(904,15532708014095745040434),(905,109960961769604),(906,58034675057157776897900608),(907,864771401797632064),(908,139647775719556),(913,4501473982225467121693),(914,3481957),(916,824246703410585748),(918,633902377769060657947357741201),(920,4501514520123631337520),(921,17181843508),(922,169881794781237),(924,1080944183911415920),(925,1153045214430617760),(926,963850593599782998),(931,8301940164456271118407),(932,819735405523927094),(935,633896029395829624506663829661),(936,103366404595866019574505497),(937,17181843687),(940,12281241623),(942,140752992075840),(943,16175128801),(945,2941239),(946,257521149362949080337843781652),(947,1035908187637710950),(951,2393604140929220610521119093817382),(952,3481969),(953,8855256897381701705751),(956,15237560108916392214578),(957,684627416702812184),(958,1008886589873487968),(959,80273342496820),(960,657604719426961424),(961,7084373967159050666048),(962,13134568226420125245481),(963,419245489656327940694835022079388746301444),(965,900806792731369495),(966,11806208974138932191257),(971,59488916131983744046680402108340305926),(975,127007083274375),(976,2398328960301654081565),(981,508942495779233824),(991,1044945627757322376),(997,118210788761747),(998,9408708776785840767129),(1008,4353868502242194751510),(1009,11879620740),(1015,8560086480255150260356),(1024,17114734823),(1025,711649014467035166),(1030,711647912471830561),(1031,689133764974657566),(1040,13134550211471859949609),(1042,900803498021822473),(1044,1153061707843379407),(1046,1153061707239055519),(1048,96717644530288698296041501),(1049,2393557092557860778727296989315092),(1050,711652310518341665),(1051,208914457567285),(1053,1144032513120985220),(1055,208914793111605),(1057,1153061707440464031),(1059,1148544911525994665),(1060,9408893420521534013590),(1061,1032535084037082600784714342420),(1063,693273021577870709375000322056),(1069,59152755425690987526808712696490737700),(1081,122407650373614628820762655),(1091,13221855397),(1092,1144014365272825887),(1102,574464933503090080909326614660),(1112,10469515325),(1114,824242854582845492),(1116,1071984270166646953),(1117,981897982155882520),(1118,1914089222240485412),(1119,12986944725439729623065),(1120,1391671665465507876),(1122,1391679912071200804),(1124,2150128559605231334346751075393563),(1152,103366958043227526810714191),(1153,27985395772),(1154,2892057),(1155,29319919365771333220900886),(1156,12618104422856315822102),(1157,27985117261),(1158,9408893426020367302818),(1159,69823140833611887920095368),(1160,107900466575600955592851492),(1161,3416421),(1162,3023205),(1163,12618009843414641926169),(1164,2150190453584585897409895756611588),(1165,1387141674270367769),(1166,140202162643142),(1167,3383639),(1168,3383607),(1169,1785005566613209172068741805162504),(1170,19607897943394122334570776875350802452),(1171,292180447927025258976732454934),(1172,3416445),(1173,3121505),(1174,4501491996077509509152),(1175,28723593329),(1176,84628017358724685541613588),(1177,32039596730626465721270276),(1178,12617996333166656643094),(1179,77379886400860856299806865),(1180,93694961032856553415680031),(1181,122060220391577),(1182,11806208971939439157273),(1183,3121521),(1184,1040455219181781016),(1185,93089501971846011145134105),(1186,1013397337601654920),(1187,13208400242012188368966),(1188,864738961506115607),(1189,3121473),(1190,7674552683927042113669),(1191,262470492037476332793191841836),(1192,3121461),(1193,999905231423922216),(1194,1153061706769375391),(1195,2941271),(1196,2548021),(1197,1148518521434792086),(1198,17181515945),(1199,140749703553078),(1200,140749702610984),(1201,140748091883550),(1202,140200014766230),(1203,3416405),(1204,127005875314838),(1205,9445746381770938777757),(1206,140202162249878),(1207,1044962120432017577),(1208,8560329699926144901289),(1209,3514721),(1210,1445708813008830496),(1211,160950945671164982053786910752),(1212,87971199090823),(1213,15384836788193312669716),(1214,127008023060630),(1215,3449173),(1216,123709487833238),(1217,1148536115969646727),(1218,1531272257320951837),(1219,5866753748655124512796),(1220,7121168378863580069916),(1221,2629943),(1222,17181843657),(1223,8634089656273023344775),(1224,67101249760377172994998414),(1225,8052809885670516225224695043317785),(1226,32038895686789422668677150),(1227,100616656568455),(1228,7933005284632488460420),(1229,633898146528692006746655572128),(1230,12282150975),(1231,118210990096519),(1232,140202162249881),(1233,5866771764703707332743),(1234,6198831174628346757150),(1235,1044947826982305928),(1236,3416373),(1237,2793781),(1238,217902232402538453024372981780),(1239,1022566885453503855081363529753),(1240,3579060207451256389661),(1241,28317776302989068642133190450579977017154502541316),(1242,3514709),(1243,725163659089150004),(1244,7895931627206777421888),(1245,725165861937872926),(1246,127554691555464),(1247,3383655),(1248,2941285),(1249,9445881507353287975065),(1250,28317910111549796070677938874462989585784925896708),(1251,9445881489758954578080),(1252,42374010718411283269738077724578283656),(1253,77379886544987041975279776),(1254,59489889687644719326815724927050891286),(1255,77380661380287484403196064),(1256,186922882973773),(1257,1035946124077498521),(1258,17248821300),(1259,1143998428126150710),(1260,11474167581912007639072),(1261,4501257784704677158937),(1262,3121509),(1263,4501275800752655581220),(1264,4501275800752655466516),(1265,11843079942089057124372),(1266,864776894657568821),(1267,905311496300576913),(1268,141301607047254),(1269,26599393549769103206694932),(1270,3984933617468998909984),(1271,2531625),(1272,11806641322452408827960),(1273,7416352313389977116820),(1274,17248616641),(1275,97019543903250137147949064),(1276,53330676457497),(1277,93393356740225405496377380),(1278,118209782268057),(1279,84121766518805),(1280,761196308493181061),(1281,140753662836760),(1282,19647332235247982129446937),(1283,17114734824),(1284,1603349094557614116),(1285,905320293467455641),(1287,4501442454831938109472),(1288,4501442451532866355232),(1289,11363464596172743024676),(1290,93696104730989123407880230),(1291,93696104744503220824875046),(1293,633898146528692003996467200157),(1294,240188780625044442153583312928),(1295,93998336303003415255498774),(1296,89464347826480609927438374),(1298,292183169190859650092543557664),(1299,104464745152564),(1300,1080983771162443888),(1301,12617996333166656798775),(1302,131953610039350),(1303,160950945671164982053786877972),(1304,633897844481704544924962390160),(1305,186922883014676),(1306,154487289954324),(1307,36876222287734175758221344),(1308,103669742715787666243502102),(1309,3121433),(1310,77379886400854259230040221),(1311,10469187605),(1312,187474920702012),(1313,1711554781283581972),(1314,169880452562964),(1315,9445602264933595340957),(1316,1711434936193818669),(1317,11363446580124630458388),(1318,26599393549780649756663828),(1319,25502367857),(1320,9445818439364976550033),(1321,16107765869),(1322,693273020434064477219409018897),(1323,48382874132505),(1324,15638257716),(1325,1040440927611699297),(1326,1387138925356941337),(1327,13356163207),(1329,864783493337776153),(1330,141304358568000),(1331,549498534073352212),(1332,65428190330900),(1333,226506643800084),(1334,59379533897748),(1336,1711563578450518093),(1337,14610298737421724516418),(1338,21542830140),(1339,229254080528444),(1340,279807093712985205292776423456),(1341,279807093712985201994241540128),(1342,140203706007647),(1343,118210789040275),(1344,2531609),(1345,10920981434131632431142),(1346,100059920670745),(1347,105565330546713),(1348,11363446580124630417433),(1349,900799097895395409),(1350,10367362937489166041120),(1351,864776896871931929),(1352,26598877040935039339249684),(1353,3481897),(1354,17281748935912820717348933904443293704),(1355,12986944728738331598873),(1356,1785067471473744751977227037753366),(1358,1153061708312879287),(1359,141300197670966),(1360,304568916554973916234814586902),(1361,633896029395852146353091379345),(1362,17248952372),(1363,4353854988144777281556),(1365,208915397484604),(1366,2393485284176568275008929151631392),(1367,25501859891),(1368,14020912637693596704788),(1369,716158662482231443),(1371,125732639067887431091535894),(1372,1445708812606111776),(1373,905316444572688532),(1374,2548009),(1375,716158662683574420),(1376,77379554490088414483415196),(1377,396347557091360797),(1378,963854442091814998),(1379,93696104744499372399837215),(1380,8633945525139679756445),(1382,36875816589983236523024413),(1383,16175079625),(1384,1153061707440439455),(1385,160950341060667709701239373856),(1386,25502294076),(1387,292183169190859650091066851350),(1388,1468229559052197894),(1389,9445746396066401747101),(1390,208915396993053),(1391,96716463916146682937737233),(1392,108205022599515166275854434),(1393,752189108969980039),(1394,118210789040281),(1396,1153061705091522735),(1397,9445881511752878506183),(1398,34156139337730741841952785),(1399,1148541614467629206),(1400,13171484235866900856880),(1401,141302345236544),(1402,127558449889344),(1403,15571099841),(1404,27985281084),(1405,140754602672223),(1406,3449189),(1407,1715930838636183588),(1408,3984789486886149554208),(1409,15772491888),(1410,1535786853541363780),(1411,3481959),(1412,4169256928723025133600),(1413,140754602672239),(1414,9445881511752878506199),(1415,905311496569036933),(1416,139650191007785),(1417,16040517807),(1418,13208400242012188368934),(1419,140202833797270),(1420,963870386419851397),(1421,140202632265839),(1422,1080943079768596521),(1423,4169256927623245013024),(1424,16175145012),(1425,229255423000612),(1426,8855301925678172479529),(1427,26598877040935039339233288),(1429,869298093987987519),(1430,123314603042287727034376258),(1431,1612345296749518889),(1432,12986944727089064181791),(1434,96718234826097957221507104),(1435,1657386792460812336),(1437,981897982156210240),(1438,7121262956098378498064),(1439,8276094662233603991439555902849056),(1440,93696104730989123407626259),(1441,93696104730989123407650835),(1442,106115154305174),(1443,106115690315806),(1445,13577880060690558484528),(1446,108312164221061),(1447,140202162643145),(1448,62870636594536924620849285),(1449,767558489734897463723628347399),(1450,139652608147660),(1451,62871559003799854209179781),(1452,12987016787981637361696),(1453,122609976541214),(1455,10478421703199000076314),(1456,869283249304879120),(1458,25502244924),(1459,229255758544932),(1460,123708548587689),(1462,3113067),(1463,25501859899),(1464,25501851677),(1465,1603343596730990628),(1466,195720251244580),(1467,767558489734897463724165423142),(1468,14020966683637904154656),(1469,229255154434125),(1470,25501900859),(1471,1657386792259289136),(1472,77380661380308928101482672),(1473,1603340847951962180),(1474,1071984270166909129),(1475,13208400238713585721351),(1476,108312969494662),(1477,732891937394475107831146151941),(1478,89464347826477860678475781),(1479,84930876002923001273417736),(1480,17281748935912820717339926705188536328),(1481,767558489734897463723427094553),(1482,579421832775745762476176982148),(1483,1148550411030372511),(1484,106690950460167170545598472),(1485,981902380337037398),(1486,130869466852464702311833605),(1488,14021128836867210838052),(1489,77077913403061505019486370),(1490,118210252169369),(1491,549496335721177165),(1492,125732639139953822296227878),(1493,8892371093253386739848),(1494,140203907670238),(1495,12986944725439058542609),(1496,108202698242201285109932073),(1498,2393485284176568275008928950255638),(1499,8560226111637156855941),(1500,1044947826981871749),(1501,25502253147),(1503,8560226109437932347527),(1504,1044945627757215876),(1505,594281344819589377503037358216),(1506,1044949476249747589),(1507,1044949476451098822),(1508,25502916716),(1509,194069708554260),(1510,3579091737048640651284),(1511,1080995317645164735),(1512,923348437818286213),(1513,999917328266616967),(1514,11806208971939439288352),(1516,1468220762757849127),(1517,93695551342177711003418671),(1518,767558491468895913001336619015),(1519,140202431144134),(1520,15973810407),(1521,1711434935858372661),(1522,1076488417469587590),(1523,9445746397715132653728),(1524,9445746389468392456351),(1525,140202632290494),(1526,6198813158030546354216),(1527,130857454854241),(1528,1013432522980450344),(1529,124825944730198607066185750),(1530,2393564522011522253558116824653855),(1531,1585320401456857113),(1532,12618036868861905264662),(1533,77379886400846562447302801),(1534,1080995317645303982),(1535,1035923583082487959),(1536,633896029395852148002358796433),(1537,77380661330747888971997352),(1538,9445881510101060608168),(1539,17114661057),(1540,103669742931986839857840166),(1541,8560329699926614810820),(1542,633902377769191265085330546845),(1543,579414276066963901515499298961),(1544,140752991879208),(1545,124825944703176459210506262),(1546,1603343596999467044),(1547,35666890756857810747916310),(1548,9445818456959444656288),(1551,140203907727582),(1552,508942495779299369),(1553,100616656593031),(1554,693273020434118520415205924886),(1555,693275741697858329887904022548),(1557,12580949705037439189012),(1558,292183168969494214857810239517),(1559,11363464596172608782365),(1560,886434585716887172540965371971),(1561,905316444102901908),(1562,96717644530288698296041503),(1564,2924853),(1565,14430101654),(1566,1013416029299327124),(1567,767558489956258394258014412822),(1568,93696104730988573517668377),(1569,6235715653377287422097),(1570,125732122414916735919751176),(1571,869281050014171284),(1572,693273020434064477219409002513),(1573,12986944728738331893791),(1574,1040449725181534344),(1575,17114734793),(1576,108207678930658481849253958),(1577,17114661089),(1578,17181843625),(1579,14899929223),(1580,16175079593),(1581,96717644530285399425548319),(1582,8892375602350102446216),(1583,13134635780416549191741),(1584,118210788909191),(1585,1040449724912943272),(1586,9445746397716004708505),(1588,8560329682331811217544),(1589,15503794311),(1590,9445881515601102094542),(1591,11363487116369903132692),(1592,93697322468302865973043250),(1594,905311496300576903),(1595,905324141154082951),(1597,9482707449202274214062),(1599,8560081978854747472005),(1600,140200686051478),(1603,20737564732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5be14c828f0c15 0x19c0c0c6650d05 0x77c040815480cf 0x182e2838bcc8533) (w 0x199631581071065 0x4c004800f0ef9 0x19cc215468391d2 0xf141c082c29067)) (q (w 0x7042a24a0d877e 0x25ae564896a9433 0x992511c12f09b1 0x53a013c269004e) (w 0x242214dc1270536 0xc5c4414a6189c6 0x1a52537c63b0c3a 0x8ec20546958cd2))) (q (q (w 0x142c2838a728477 0x26a40728ab08817 0xe9c3274a9b9252 0x2ac61b38c2e9553) (w 0x18ac19d81070649 0x168c4694ab5860a 0x2b9e1e4862f1597 0x2ca647c82f710cd)) (q (w 0x2254599c39d11f9 0x55406381569673 0x285455e8256818f 0x98443383390442) (w 0x18a42ca82c100b6 0x2d262d788d2957b 0x82c19289590631 0x33c5a488670672)))) (q (q (q (w 0x2af40aa815701ea 0xf1c1bf83050c52 0x18bc43f8ae711e2 0x49421f4abd8792) (w 0x984121443f8236 0x10fc0aa8335009a 0x9ec3178abd112a 0x98657383c9078e)) (q (w 0x219c21fc95d11a5 0xdcc2e08178957b 0x10fe1e4843e82f3 0x88416085951441) (w 0xce419286f31526 0x9407a8629060a 0x225421f88670c5e 0xf1c1bf82611666))) (q (q (w 0x21fc57388f10792 0x8844fd831884c3 0x28521e3c3050672 0x3fc190443f8442) (w 0xbd443349fb8442 0x244c0d586e30f6a 0x1bbc07089271352 0x3fc1bf833b1882)) (q (w 0x10e421e82611176 0xe7444a887f0866 0x1ed647e83a31036 0x139c5cd852111d1) (w 0x98445d87b509c6 0x23f46368433087a 0x179c21c83c915ce 0x18a459c47b58b82))))) (q (q (q (q (w 0x3841e38b38924f 0xbdc433887f0416 0x22ec16087b511f2 0x10cc21c843d04c2) (w 0x98657388f1124e 0x9842cb85991651 0x522130cae711e2 0x1a8c0a343c78356)) (q (w 0x249e32a86488f6b 0x542130c2610b7a 0x2ffc1994a15823a 0x24442b74a218662) (w 0x98613088fc9223 0xcc2573c5a30c5d 0x19cc1fe4b298432 0xc9c311875087fb))) (q (q (w 0x2ce6076814c9667 0x1425aec10b0995 0x1545714b638af6 0x197424e860680ab) (w 0x16ec2de8bef11d2 0x2dae094815495c7 0x53c07680eb07cd 0x2b8c17e4b9f83be)) (q (w 0x9ec130827505fe 0x9ec13a82ff0b3e 0x247c5154ae384c2 0x16f42d28be09767) (w 0x4844a24ae395c6 0x15c2084945810e 0x18142fc88f8977b 0x10a25ebc2c108ea)))) (q (q (q (w 0x14d43274bff810a 0x6840ca817e9837 0x312c2a280cf1036 0x10f421984fd0cf2) (w 0x28643fd83690a7e 0xef438289730a0a 0x21fc1bd837f06d2 0x16f413a86490c8e)) (q (w 0x98445482c104fa 0x22a452b887e82ff 0x221c214419584c2 0x221e13a847511a6) (w 0x1c1c1e2836910fd 0x22a4160854b0e96 0x33c0ab4c1d84c2 0x21fc1b48c298cf2))) (q (q (w 0x99c4438c1d0342 0xc0c0ca87d90102 0x9ec13a817f0ca2 0x23a20bfc2611152) (w 0x2f5a0bfc17f18a6 0x21c0cac4290ee2 0x234c3ec83e90f22 0x158c273853d0c7e)) (q (w 0x21fc2cb85c106d2 0x23a4317865111f2 0x984454817f18a6 0x234a0bfcae311e2) (w 0xfa43c88081032a 0x158c29e863f0fb2 0x165c2e0834506d2 0x194447c830310fe)))))) (q (q (q (q (q (w 0x23c413d82750c5e 0x5fc13088a915c6 0x20c213417f91fa 0xc1c1848918832b) (w 0x4840948538910f 0x19229cc43d0872 0x44c4e641818302 0x126c46949cd87f2)) (q (w 0x23f432886078c0e 0x9d40bf82fd05fe 0x9842dd827b0b7a 0x2f5e0e383c282ff) (w 0x307617f85e71605 0x98413d8275048e 0x2d244334c3782fe 0x193a0bfc17f186e))) (q (q (w 0xebc56845398a72 0x9d45a48c1c986f 0x21fa60ec26104f6 0x96c1214c41831a) (w 0x164630404d809a 0x318602c840e84b7 0x150a633c5d3129d 0xda41e24c738816)) (q (w 0x98445483370582 0x31f6270854498f3 0x2ac43fd81cb00a9 0x26a418f827b048a) (w 0x18a4563881b0e02 0x1bfc4908ae311e2 0xcdc0bf8219060a 0x206e13088a910fe)))) (q (q (q (w 0x206c63c81a100a9 0x2b8c13d831f048a 0x234a40dc87f02fe 0x64c1d94c798f7e) (w 0x55419984d90c8a 0x134130827d0252 0x22540bf827b15c6 0x31e40a941939036)) (q (w 0x64c208827b009a 0x97421c8ae3046e 0x13640d889502fe 0xcb447e8c530a71) (w 0x5fc12e85bd009a 0x974317881b112a 0x974317404d82fe 0x194c47e417f82fe))) (q (q (w 0x9764fc819391d2 0x21fc02687d902fe 0x23f2026c2611152 0x13413a82ff0ca2) (w 0x3074303826104f6 0xbfc17e85bb0b7a 0x9ec026826104ea 0x30544e0834a809b)) (q (w 0x18841b883610416 0x276455a417f8b82 0x9ee152894e84c3 0xbf6317865511f9) (w 0x2aec10b81cb0059 0x5fc43388d31416 0x9f41bd804d087a 0x3943fd80cf04ea))))) (q (q (q (q (w 0xbf445483690cf2 0x16f45f788f110fe 0x10f427e865111f2 0xb6317853f0866) (w 0x234c1f480870849 0x158c310853d10ce 0x12fc28e84110b2e 0x19e406788f10872)) (q (w 0x9d617e88a906d2 0x9f6199864509b1 0x225413a88df0252 0x23e42de8bef005a) (w 0xb643f862f0ca2 0x12cc50582050dc9 0x188431f853d10ce 0x234c2e085970ac6))) (q (q (w 0x2fbc478804d005a 0x18bc32888f90b7a 0xbf4454887f06d2 0x30541028a0a805b) (w 0x18fc3c78afd11a6 0x22a41b4804d0b82 0x21fc016818d05fa 0x22a4317865111f2)) (q (w 0x16f45f788f105fa 0xb6317819311fa 0x22a4317825d10fd 0xb601687d905fa) (w 0x1e444df8afd0491 0x1362b187890f1e 0xb20c9cacb0059 0x5fc55e42499606)))) (q (q (q (w 0x23f454e88950492 0x23c4016862d0b7a 0x21fa0c9c87f0326 0x249c1ce88950672) (w 0xb212ec5bd11fa 0x974433402d9692 0x219a0c9c193005a 0x25d41e2402d805a)) (q (w 0x9d62828a7884bb 0x22a46208c2110fd 0x92401682470326 0x17142e1894e805b) (w 0x92610583148327 0xbf62b1820b16e5 0xc8a17fc3070629 0x3040c7437b8616))) (q (q (w 0x24642c040c18042 0x8341f685708767 0x1b4c10f866c8867 0x3ec08286728873) (w 0xdb416883bc887b 0xf401d8b328a73 0x1a3c35f4571820e 0x1a44d145bb845e)) (q (w 0x44449a84668b7b 0x44c33645c38a1a 0x181e11589cc8b8b 0x1f6615282ab0afd) (w 0x45e08b80010d2d 0x51a3fdc0e70cd9 0x19a40dc05f020a 0x44c3394067807a))))))) (q (q (q (q (q (q (w 0x19cc1fc84cc90cf 0xa7c118487f887a 0x2cea118c25504b2 0x96214fc4f909f6) (w 0x11412a489580c6 0x234e31986389153 0x237e0e781e91029 0x23a640389651105)) (q (w 0x23c610583670639 0x23e61b2820f0639 0x1642469c35f11a5 0x80c13f423f847e) (w 0xccc19a83930732 0x6c5c548fd805a 0x16e42db877892eb 0x115c22f85ee8b6f))) (q (q (w 0xb3c16286d288af 0xbfe1b082fe859f 0x117e1c183890da5 0xd8e31983630c79) (w 0xd3e191834f0ef1 0x1f7a4d1c61d0c6d 0xf445449c183ae 0x10401c82549153)) (q (w 0x17e201cc8a9099a 0x111e596842b088e 0x192a454c2030661 0x45426649cd873a) (w 0x10ac34b845d0a26 0xa425181f70002 0x19fa08ac0d701ce 0x2d0233fc15b0212)))) (q (q (q (w 0xb448646978216 0x9fe016827e921b 0xe524e5c02d1395 0xb451e4395805a) (w 0x2af60168ac8947b 0xe9a3a7c02d0e9d 0xb44cd43a7805a 0x24de01689369337)) (q (w 0x22424c02d1091 0xb45514009805a 0x1cb6016872c9547 0x3a177c02d05dd) (w 0xb4009400f805a 0x2b260168ba28027 0xb9a172c02d05c9 0xb414942e7805a))) (q (q (w 0x286e0168a1a8527 0x303a565c02d1729 0xb45fd4ae3805a 0x2cce0168c0c9607) (w 0x10525a0c02d1801 0xb44c74415805a 0x66e016819a931f 0x2aa24b5c02d12d5)) (q (w 0xc2c3bc402d805a 0xd3e185834e9553 0x1dfa554c6331551 0x4c41974b498012) (w 0x2e2e16a85f896e7 0x1d225cac3850dad 0xe2c0784ba386ae 0x12145aa40f1929e))))) (q (q (q (q (w 0xa241094bfb891a 0x24a42e08b670c7e 0x3160ad80c48513 0x18fa570c5cf15c1) (w 0x13e445d4c018626 0x2d9c6008288981b 0x1f7a144c9290b82 0x237e46f87f503ba)) (q (w 0x2d26009800f1691 0xf4c1ec82e91219 0x341018ba2981f 0x1c325d1c011000e) (w 0xf5a60ec0090026 0x2622620c90d082a 0xe4c20a498983aa 0x102a63cc3d907a6))) (q (q (w 0x158c2b74c8387d6 0xec61d8827e990b 0x322643680e10f8d 0xc52645c0930069) (w 0x2043d64c8d8c3a 0x32461b787e4991f 0x324e3e980e110f1 0x1f1264acc8d0c75)) (q (w 0x28fe51f87bb01ca 0x1fd223cc4790999 0x1e6a4ddc9bb1382 0x1e724e0c1cb03a6) (w 0x27064e087df03be 0x2d2a64bc3f90229 0x9c2c784750582 0x163e11c85a7121e)))) (q (q (q (w 0x9a2487c9a50fc9 0x15d24d2c2f90b5a 0x4ec19a45758b82 0xde4620413b8406) (w 0xdde32d8c0f06ee 0x1df202ec05d0291 0x202a5a5c0eb01da 0xdda4c4c9890396)) (q (w 0x78c3f5437783d2 0xe9413f4c4183de 0x158c3cb43a58756 0x21c4eb81548757) (w 0xeaa3cbc8d71402 0x191a1d5c6690d7e 0x12043d44c9988d6 0x327607581509937))) (q (q (w 0x24009800f0029 0x25e04b83f2802b 0x21e4437882706ed 0x3286102856e993f) (w 0x13ba0b2c1650335 0xc24062419b8c62 0xd941078314818b 0x13be5a3833286cb)) (q (w 0x328e08080f51292 0x9fa60ec00f1839 0xf6c46b43938726 0x17de2e985f6994b) (w 0x9fa653c5a712dd 0x8dc5b94ca98466 0x1bc08f814c96e7 0x59608c81649957)))))) (q (q (q (q (q (w 0x19ca1c9c3990725 0x1fda1ccc0d301be 0x592653c7f1194e 0x1fc2c741658022) (w 0x4ac266877b07ea 0x39c0c74cad81ea 0x115c1fe4caf81ae 0x9c10b82649963)) (q (w 0x32d616e8abc9967 0x290263ccc790e9e 0x21d2520c98506e6 0x32e64408cb7959e) (w 0x10362d2840d0b21 0x32ee2068a5f0b21 0x194c65ec95d10e9 0x33060f18150997f))) (q (q (w 0x108a65fccbf1105 0x11ac232807f07d2 0x178443a875b05e2 0x18b42e78b151102) (w 0x189c325864f0ca2 0x8cc11c877f10f6 0x23a4198812b0432 0x220c40383af16e6)) (q (w 0x141465f88790a1a 0x143422c88069987 0x1fd406d87d2998b 0x33264008880998f) (w 0x18443138a4f10f6 0x6d43a0855b1252 0x3d409088071896 0x30cc43a4ccb8946)))) (q (q (q (w 0x21e406788831996 0xfd44b74ccb997e 0x13265fc84c910f6 0x132407a810111d1) (w 0x1cfc48f88750b5e 0x1f140e38ccd98fa 0x330c65f88791996 0x7a43308c789997)) (q (w 0x7bc0fc88b4999f 0x6a440341f9987a 0x334607a81210ab6 0x1f14403850d1999) (w 0x31e40d081e1039e 0x21bc4418655193e 0x21ec3138cd098f3 0x21e466288471902))) (q (q (w 0x31e43f38a3f03f2 0x209c665888310de 0x2c6a0fcc4a3019e 0x194c4ae4b1b8a0a) (w 0x189c6618aa698f3 0x67264fc23910f6 0x189c55342bf857e 0x1cfc6258878998b)) (q (w 0x1694264891f197e 0xebc4038cc510f6 0x330c441831f144e 0x7e464f80f503f2) (w 0x2f2c62544c981ea 0x21d463c88790a1a 0x132444184a311d2 0x16ac50344c983f2))))) (q (q (q (q (w 0x21ec07a8cc49797 0x2fac42383330a0a 0x13244378883073a 0x31e444141f983f2) (w 0x138465f88788993 0x26920fcc1f9193f 0x143448449a5810a 0xb841354cc38222)) (q (w 0x14340da855a85c3 0x2c22665c111198b 0x6842ad4b0985b2 0x7941e74ccd81ea) (w 0x334e32e862e99a3 0x19ca170c5ab05c1 0x18ac480842b0c0e 0x335e336840a99ab))) (q (q (w 0x10b423083f30851 0x18ac6164cd99782 0x336e02283fc985b 0x1cda66ec6ef0649) (w 0x15c40a447b58f6a 0xfe41158c0899bf 0x195447a4c0990fe 0x6bc2ad4ce1914a)) (q (w 0x174c113857e99c7 0x339e08c877e99cb 0x33a627c84fb0025 0x9a2582cb050969) (w 0x104400180590fde 0xfa4214842508c2 0x12fc43d8563160a 0x24ba3f7c5af0946)))) (q (q (q (w 0x12d458289b50c32 0x8145b34ceb8b82 0x8d42f782670eda 0xfa4214842508ea) (w 0x1fbc5f785cf19d6 0x194444084a30b82 0x21e42d7862f1106 0x132643a80870992)) (q (w 0x2de4303837f1389 0x26fc3c9887b0c96 0x194438386f7123e 0x1cac39089b51002) (w 0x1ac467584b51102 0x18ac2ad85051106 0x71c19f89eb01be 0x21e40fc886d020e))) (q (q (w 0x13243e284a3197e 0x18ac2b18c088fdf 0x1a6c3978cde938b 0x200444082890dde) (w 0x1af433689c510f6 0x1fbc1f5840b0856 0x27ac28580d301be 0x71c19f8c170ab6)) (q (w 0x18ac35882470946 0x41c65f88791106 0x7e443684c90f8a 0x1af635988068513) (w 0x1d0448488bf0a0a 0x1fbe3908967123e 0xf4a4e2c50d19c5 0xe8c51e81cf196a)))))))) (q (q (q (q (q (q (q (w 0x19543f784b7147e 0x1f144e28807104e 0xa2443747ef8946 0x32fc43c88830fde) (w 0x18ac26487c5020e 0x1dfa0fcc1f910da 0x7e2144cb0f018e 0x1e4c31b41f9993e)) (q (w 0x12d458289b50c32 0x522264c5cb07d6 0xb241e147ef951a 0x2c16328864a951b) (w 0x1af2604c2391975 0x20da35ec5050a1a 0x261464fc9b50f26 0x160411486d6996b))) (q (q (w 0x8a626088730756 0x11406b80e71961 0xc9c18b84cd0ac6 0x19f448f87790ee2) (w 0x1e543c487910dee 0xc142e084a31556 0xe1422b80f09963 0xc941b284cd1212)) (q (w 0x32c430c853c81e3 0x1dc4078445786d2 0x1e4437b867d123e 0xc1425187950f12) (w 0x18c422b83eb106e 0x3c62e083691962 0x14f222bca5703f1 0x78c3cb4cb18966)))) (q (q (q (w 0x170465a87ff0f2f 0x32ee0fc83370946 0x78c65fcabb11ad 0x128c2e08cb50ffe) (w 0x33c33c4cdf83f2 0x23fc65d8cdf19c7 0x1f7265dc1f906d2 0x19743298cbb14ae)) (q (w 0x11842084cdf83f2 0xfa4676c4250852 0x1634209826899df 0x78c3ff4cf18802) (w 0x33ce06780e51576 0x8141f486df19d9 0x158c0438c150ada 0x153c27b8bfa8adb))) (q (q (w 0x5641f484290aa6 0x1abc4bf81730976 0x69c41b87950f1e 0x207c67987970ffe) (w 0x17042d78945010e 0xc7c47f87dd11ae 0x138c32e86530946 0x1e5441b415986d2)) (q (w 0x33cc39a83168dbf 0x235c2e08337060a 0x56447f88990fba 0x138c32e865306d2) (w 0x1c620acc1f919be 0x251608f87978232 0x29dc18a856b106d 0xcdc1b489a91252))))) (q (q (q (q (w 0x7242414cdf860a 0x15142a1871f19eb 0x181c480850703ee 0x35c27084a319aa) (w 0x117466d460781ce 0x128c2668909064e 0x28ac56c85428e3f 0x18445074ad98816)) (q (w 0x33de66281b519b7 0x12fc4768693103e 0x35c38f4cf98946 0x1d043ad86790c0e) (w 0xcdc18286ef0e5e 0x22642648cdf002e 0x33ee1b484a30e32 0x23b467d862b1131))) (q (q (w 0x33e4090811f0232 0x7e41b485e70ca2 0x33e607a813f0052 0x24242f8837f1635) (w 0x1c1c48f876d0782 0xf063ab874d1226 0xcc22b6c56d11c9 0x15b411c8be10c86)) (q (w 0x77c3d882d90782 0x23342d78abb0342 0x32d43fa8369097e 0xf0625181f90b82) (w 0x16946348afd1941 0x189c55588e50f1e 0x3b41e086110c26 0x1ec2e08cb50fea)))) (q (q (q (w 0xda4251877d11d6 0x247c23c43c183f2 0xfa440887890b5e 0x1704675807b106e) (w 0x128c662881d1006 0x16bc467447983f2 0x143467b4b1b8b4a 0x17046508c6899ef)) (q (w 0x18ec3c78afd1636 0x200c40b807b1943 0x184c3138cf7103a 0x46c1e084790c22) (w 0xda42518121024a 0xf0667c80f503f2 0x23ac315833701e1 0x27cc46a4479911e))) (q (q (w 0x2b0c33c87fd019e 0x207444b8337060a 0x1fa267dc1f906d2 0x1c7a67ec88b13e6) (w 0x202267fc337060a 0x19b41fc8cff19fa 0x12dc20580cf01ae 0x247c4bf84cd1212)) (q (w 0x1e543c4878f0dee 0x33ac65a883707da 0xa42648cfb0b82 0x7e41b48cf7027e) (w 0x340e07a8d018946 0x32d453480cf19f9 0x340c3158809145a 0x198c1e0847919ee)))))) (q (q (q (q (q (w 0xedc25180f519f2 0xa40fc836902b2 0x25a447a43c1827e 0x265c5a54cf78c4e) (w 0x265e466808702a6 0x12dc1fa82190dd9 0x158c06787bf066a 0x128c46b808702a6)) (q (w 0x16ac4b488f519ee 0xcdc67181528ddb 0xda446b8899010e 0xedc33186ed03f2) (w 0x1fd2376c3c102b2 0x23ac2e08cb5132e 0x338e32881f90946 0x97c3f881cb02a9))) (q (q (w 0x2044529895b196a 0x207267cc6510b5e 0x27cc4674cfd92ca 0x33c1fc8ca7102e) (w 0x12dc1fa8507022a 0x247c4bf84cd1212 0x32d441b87890f1e 0x33144b48cfd0b82)) (q (w 0xc7c328813f03f2 0x4562518ce30992 0x143441b892b1895 0x16bc67c8a531257) (w 0x1efa653c6510946 0x6d40a98a2507ea 0x235467e80870a1a 0x33f62868c4a99f3)))) (q (q (q (w 0x1a545c38459102d 0x25cc25b80d719fa 0x1e3c3c989bf12fe 0x33ac41b83ed0f12) (w 0x329c4b48cf90b82 0xa40fc84a3022a 0x338c18f8651027e 0x1a562868bf4822b)) (q (w 0x233c40b89f30fed 0x12dc67e80cf12d2 0x1e4c4bf8973130a 0x1844313863b0f1e) (w 0xda42518ce3022a 0xf6c466411583f2 0xc140888ac31376 0x7e44478479066e))) (q (q (w 0x149a23cc13f0052 0x310c3d645278392 0x33c2938c331022 0x20dc3c7897f096e) (w 0x7e42518cfb0b82 0x1d044948836970f 0x2e1c0888cfd145a 0x2aea5c3c1f91a02)) (q (w 0x1fa406787a703be 0x32d453485271116 0x2e1c3158897145a 0x1bb4328811508f2) (w 0x7e40ac84a30782 0x56452b87d2822b 0x1f521e0c11503f2 0x12dc6568507192e))))) (q (q (q (q (w 0x25fc3b884cd1212 0x1e243c78791123e 0x33ac41b83e90f9e 0x194409887db0b82) (w 0x3d466287dd0f7a 0x128c26481f913f2 0x81460a4479863e 0x25a413587d50ddb)) (q (w 0x16bc57e808505d6 0x149c3e7878f0f32 0x21243ed85c1106e 0x1f0423c87dd0ca2) (w 0x31ca23cc1f913f2 0x44c0fb866d165a 0x1de43188cd519fe 0x1e2433e83150aca))) (q (q (w 0x170467588370f2a 0x39c3ee86510fb6 0x1cbc3a0875b01ae 0xc1466f86790dde) (w 0xda423c87c7066e 0x13240fc89f90052 0x149c3cc41f78946 0x1f6c65085c1010a)) (q (w 0x1f543e387cf0ca2 0x184c313862b0fba 0xf044fc81f70c22 0x4560fc8369022a) (w 0x10a20fbca5f07cd 0x104466c8461169a 0x11e64d58ab08783 0x9121d3c3a70661)))) (q (q (q (w 0x9ac13382ad855a 0x26ae494883e9093 0x2c4c30086430bc5 0x1634013833108d6) (w 0x20da5fac23912de 0x15b4621c7250f22 0x23b432888eb0b82 0x210425f889d17ea)) (q (w 0x138c3e9808703f2 0x15b627088cd0b5e 0x54c3df800b0781 0x12fc2b68969132e) (w 0x1f4c46680870b5e 0x2ac21e0c4e109c6 0x2764233456d8e6a 0x55c40a81a1070e))) (q (q (w 0x55244ec08713e6 0x2d2c1cf80571376 0x1fd444e80cf0f7e 0x194447585c10ada) (w 0x223c19b830511da 0xda42d780870782 0x138c27087d3119a 0x4560fc8159022a)) (q (w 0x23b20acc66115e5 0x56445183c18caa 0x21c3df8c3282b3 0x227644f83f50b5e) (w 0x2caa4cbc11502b1 0xa944ca49bb86b2 0xdc4153899493b3 0xf8c48d83270a82))))))) (q (q (q (q (q (q (w 0x68433542a7956a 0x128c553855b019e 0x39438a87ea8a83 0x454456466b819e) (w 0x1fac4c48a008e2b 0xfa46754af381ca 0xfd444f85af084a 0x12dc390891f099a)) (q (w 0x46438b807b15e6 0x1504286880b023e 0x1f2445584a301ea 0x202c33581f895e7) (w 0x247c44e84cc8cd7 0x143433584b70e42 0xf9a2a0c4a30a82 0x1efc07680eb046e))) (q (q (w 0x21c0a982991392 0x15643f5889f0b5e 0x128c4b2880b0a1a 0x26c214cc651105e) (w 0x261c0d081d31936 0x202c44f808702aa 0x150414c88850222 0x265c0fc87c915e6)) (q (w 0x45438a86511156 0xa7423285e08533 0x108c2c786d90c9e 0xfa4215863306e2) (w 0x33ac2648a4f0c7e 0x227c2d7807f0b82 0x4c409583af0e2e 0x1dc432888ab1136)))) (q (q (q (w 0x12dc4da87930e4e 0x15060fc84a3022a 0x22145438305054d 0x141c1fa8541054f) (w 0x298426685050a16 0x1c5432888ab01ea 0x1cac33e86a30dee 0x1c9c3b88721123e)) (q (w 0x259c3a088bf1016 0x7e425180e1096e 0x150608a8299132e 0x22fc40589650e29) (w 0x38425b89670e82 0xa644cb81f90946 0x29822a0c541022a 0x15044428107054e))) (q (q (w 0x247c3b88741117e 0x259c37b86a30cfa 0x12dc39587210e4e 0x1944455829901c2) (w 0x4540fc84a30e2a 0xbd45a84299932e 0x150632a88fe854f 0x4843ee45598cbe)) (q (w 0x1eb403d82a68b1f 0x46c55d87f10e26 0x11d424087dd024a 0x1f8406780e50342) (w 0x163c3498aa70ab6 0xa9e25184bf01ea 0x13be18f850d09dd 0x163e0a68abb191d))))) (q (q (q (q (w 0x32fc1e5c3cb0665 0x2c2335c655019e 0xfd423a88d70b5e 0x247c3a084c70a86) (w 0x19ac25b872112ce 0x265c14c86550946 0x156415384ef0fba 0x265c14c865503f2)) (q (w 0xfd46098a6a854f 0x16bc55d87bf019e 0x1c6403d85c111ae 0x1a4c0ea811f0232) (w 0x13be07a84a3097e 0x156c06781a1197d 0x3d425184ef154e 0x195432f88ff0fba))) (q (q (w 0x3292277c9970532 0x12fc349855983aa 0x12042c7466b8caa 0x156c3f080cf0342) (w 0x207a2c7c4a3154e 0x163c44c81110ab2 0x265c14c86550cd6 0xa9c47f84ef0fba)) (q (w 0xa9e14c865f0caa 0x714277c4810a95 0xf3c1ac8ad48ab3 0x246a2c7c31f168e) (w 0x163c44c8ab51376 0x15643dc82f503b2 0x1e4c45f88ff103e 0x26d437b867d0e82)))) (q (q (q (w 0x128c25b872b12ce 0x197c153858f81c2 0x265c0fc82990caa 0x170457f8a4e8533) (w 0x1e0c03d8c69040a 0x3842e08a68854f 0x22ac4b482a70f92 0x184445688850ca2)) (q (w 0xcc2153c5a50c26 0x6bc40f466b8792 0x1f7409580e10286 0x16c02589d70e32) (w 0x3d43358269004e 0x195444c8cf70472 0x18ac67085a5054e 0x128c4cb82990c4e))) (q (q (w 0xf02025c11503f2 0x13840ac41438cc2 0x2612025c1150096 0x456182833708f2) (w 0x19a4336870b15b1 0x1d6c3038cff0226 0x1324377872f0e82 0x39c06b84a319be)) (q (w 0x5661b483370cf2 0xa6662589ab0e81 0x68c4f542a78a1a 0x11e64ae889e8347) (w 0x1c4a264c5a50c5d 0xcd2303c11b024a 0x2804303815504be 0x32d43f8825f83c6)))))) (q (q (q (q (q (w 0x2574251862f14a6 0x12c0fc895d0f9e 0x3164025895d113e 0x19ae65d87dc8c0f) (w 0xcdc66080f501e1 0x14fc44588d50fe2 0x1c560fc80e5019e 0x1f86313862b1121)) (q (w 0xda444583370cf1 0x18bc2d287e10e2a 0x1c560fc804b12ba 0x157c2ae848d1819) (w 0x1f3c29481d117d2 0x14fc07881110f7a 0x1eec19b862b0052 0x1f6c02584a3022a))) (q (q (w 0x19ac38a87c703f2 0x12c30384790052 0x3022078c45718b2 0x3c444f46078b4a) (w 0x11ca078c04b12ba 0x255c58a466b8946 0x14142e7821917f2 0x192c324833101ea)) (q (w 0x1c5631383af12ca 0x235a44ec04b18a9 0x1f3c153881108b2 0x22740fc88d5119a) (w 0x3c423c804b12ba 0x143440542a78096 0x22b46518715154e 0x1c564518627063e)))) (q (q (q (w 0x115c38a84c91149 0x12c0fc82a701c2 0x340c5c342a781e2 0x1f3c31581590bce) (w 0x1ac40fc88cd1116 0x246a0acc04b12ba 0x3844fc888f0cd6 0x3c40fc836902b2)) (q (w 0x12c23c40f1854e 0x2af460740f181e2 0x78455e83d882b3 0x5660f08158854f) (w 0x26141ecc3730cf5 0xe8416e83d688af 0x78446b815982b2 0x315452984570fe2))) (q (q (w 0x11e6251895d1072 0x7e423c895d0f9d 0x2ff223cc04b01e2 0xd5c4e68a9d0466) (w 0x249c5fe8bea8cd7 0x19ee17482dd121a 0x996100820304c9 0xa940c383711329)) (q (w 0xf8c48d8a61064e 0xc14083833b156a 0x19f435186f70c56 0x1c56390891f0e56) (w 0x181c4abc66b11ad 0x26143f84607897e 0x222c46b871506ee 0x128c46688390c0e))))) (q (q (q (q (w 0x3c41db804b03f2 0x19aa303c89d08f2 0x25743034987908e 0x2c0c3f446078096) (w 0x22fc22b87a71012 0x28b441588970ab2 0x22742c789870e2a 0x181c25b89670e82)) (q (w 0x7e4251847901c2 0x3c607883b70096 0x20ca0acc1e102b1 0x134222bc3f907ee) (w 0x8a422b83ab021e 0xa2c0af815d02b6 0x2bf40ba81730ade 0x1e3c357891f137e))) (q (q (w 0xfac1f687950f12 0x1fc40d381790c7e 0xc7c22c881104be 0x1f3c01482470946) (w 0x158c6588a5306d2 0x2c6c31388d711aa 0x7e4271862f0b56 0x1384025895d119a)) (q (w 0x1194636422981e2 0x258c29489c30c8e 0x235c114895f073e 0xda446a85631962) (w 0x1f3c2d585a51636 0x2574317889f119a 0x138c02581f9048e 0x255a114c0f109c2)))) (q (q (q (w 0x257431785ab0b4a 0x3394115818e84bf 0x3144df8aa90656 0xc143ca87890dee) (w 0x19c405f8712818b 0x98c36b807b00de 0x2fe10c82270456 0x2c1c33f84570b01)) (q (w 0x2fc19586f30dea 0x31431e83630c62 0xdfc4868281052a 0xf5c1f583ed0222) (w 0x19ec07281791022 0x303c3f883591086 0x257c18288d706ee 0x2354313856304be))) (q (q (w 0x169458d81ef14a6 0x23343e788390b56 0x128c4ae862f0452 0xa4270804b03f2) (w 0xf0a025c0f109c6 0x9fa062c1c905b2 0x2a62078c2eb05be 0x1822114c22b07f2)) (q (w 0xe045ca425f85b2 0x31c08f871884c7 0x72c0438b0f07b6 0xbae4ae88ce85bf) (w 0xa12195c0e50ffd 0x28e42654363937e 0x8a60898228873f 0x162c10c83f51531))))))))) (q (q (q (q (q (q (q (q (w 0x1b341b143ab8b1a 0x82c2b787570e9a 0x2b221b1c3050ac6 0x24841a744798bfa) (w 0x13460e28a54869f 0x1422c7c1c51891 0x1ed448445fd868e 0x96436082ce8c0f)) (q (w 0x2e3c0a342318462 0x19f439286e2859f 0x12dc33fc72b0e4e 0x1c5615c85e08dc7) (w 0x2ce23daccb910f1 0x21c4de489d80fa 0x257e3e089579072 0xa124b1c0eb0e31))) (q (q (w 0x244c5498b070866 0x82c2b186ef0de6 0xacc2f04997860a 0x5d4047808c9377) (w 0x240078712811b 0x265c21f408f8026 0x27262cc8c84937b 0xec21d2c3a50ae5)) (q (w 0xc1414243a98752 0xec6105889911ea 0x32722b9caf11829 0x2c3c63b871913ae) (w 0x4840aa4a399132 0x1b1c397803894ab 0x1c455987188073 0x2ace0e5814f00fa)))) (q (q (q (w 0x2c3c4bc879702a1 0x2b262978c1c8f2f 0x55256cc05f0291 0x22d60ef8b0f116a) (w 0x2ac2578c1e30ac1 0x24545c54af3860a 0x2c0e2e88c6695ff 0x60a58dc2070629)) (q (w 0x5c44c4418381da 0x20862cc88209313 0xc32421c65b1085 0x18ac34b430d8c56) (w 0x2cae32e8c188d2f 0x22fa499c3e11265 0xd044fd48bf89ca 0x10fe314843e93f7))) (q (q (w 0xff20c0c0290301 0x165c17e43fd87be 0x273e32c89ce85fb 0x261a59cc62919c9) (w 0xce41a549878caa 0x199627186648697 0x64a0bfc33902fd 0xf7c22b41938b66)) (q (w 0xbde17b867a88af 0x2c0a33dc339132d 0xcec13045b58b6a 0x5e6072817884c3) (w 0x2832254c4a90c15 0x18ac2b8460b867a 0x265e18f8ca28ae3 0x27aa1b1c59906c5))))) (q (q (q (q (w 0x18ac1cf4a0d89ce 0x2c0e3158cca873f 0x15ca4e2c4e51389 0x82c14245738b2e) (w 0x1362cd804c850b 0x27a43fc62710fd 0xf74223409f834a 0xfc631483f087bb)) (q (w 0x1c7a05fc8d1017d 0xd0c61041ff83fe 0x10fe19c843e888f 0x59238fc3731535) (w 0x166433d416581d6 0x12a627084a88cf7 0xa124e2c1011389 0x2cdc1ee42858672))) (q (q (w 0x2fe45780be87bb 0x55a0ffc62b03fd 0xb7c40f4a9b83be 0xa1216fc8d70fba) (w 0x2d2a59bc9bf1526 0x72c4f983db023e 0x84410780be96a3 0x6e40a240bf840a)) (q (w 0x55c0fe8420970f 0x2e3e2928be683fb 0x2e5627184e10fa5 0x1fbe03181c30fdd) (w 0x3125f4c4e11199 0x2ae60e484811572 0x21b45fac0e50fd1 0x1fc4072887497fb)))) (q (q (q (w 0x303619588829813 0xe9a2b8c5710291 0x78c00543a78472 0x308608f8ce6981f) (w 0x1e1a624c51b1451 0x23e647c831d0422 0x1f12425c9a91095 0x319e0c680510692)) (q (w 0x1d3a639c9050289 0x9b41c84c8583ca 0xabe157827e84db 0xd761ae836b0dad) (w 0x10a2183c307062d 0xc14525436b8932 0x2b660828ad88723 0x942647c59d11a9))) (q (q (w 0xdfc49c4251840e 0x19be37b866e992f 0x1e8a255c4ab16b9 0x2d4a5aec2d505b2) (w 0x27bc18e4b538226 0xc1412449ef84b2 0x247c49a83169937 0x51434d86991352)) (q (w 0x248448f85c2926b 0xb5c2f984d08b87 0xce402845f38902 0x44408387bc9943) (w 0x19f44ba8a4a9947 0xd8c4e487570d9a 0x88418285990416 0x226419d87dc86c7)))))) (q (q (q (q (q (w 0x1d8e3b180f292eb 0x24d2652cc390639 0x169c05849358202 0x31160318c44994f) (w 0x17844934cad85ae 0x170c39f8cfc9963 0x1eec0df87988b87 0xf7c1f084c6996b)) (q (w 0xefc168826287c3 0x1a40a644c7878a 0xf84255886680d3 0x17441fb894687c3) (w 0x12ae03a871287ef 0x131c1ae83851519 0x42c2e2435d8da2 0x219e01d866c8b8b))) (q (q (w 0x22546c1071849 0x3122243c487091e 0xb5c44a4c258a4a 0x31261b188f4912b) (w 0x2bfe2cc8aff1829 0x1441a08ca10f89 0x7040e4879a9973 0x32fe27287ce9977)) (q (w 0x844347835b0629 0xd9411786c30d7e 0x285c34b83250226 0xcdc18286f70cfa) (w 0xd6e094897c845f 0xe7432c85d70c91 0x100c2d385908cb3 0x2e1432084d48d7f)))) (q (q (q (w 0x234420185a30c5e 0x332e47788dd11f6 0x2f8a66ac27d12b9 0x82c5ba87250f22) (w 0x274a5bac5b90b66 0x2344094857719aa 0x224c46e84e70fae 0x178266acccb11f6)) (q (w 0xeb42358be50b52 0x135462b864b0c8e 0x2f9629086530c5e 0x224c46e8cd511ce) (w 0x3356665857711f6 0x2c4c51085ab0cd5 0xe7432a8a9d0c5e 0x23ec44989f9114e))) (q (q (w 0x2f94473887d0aee 0x15dc47d88dd1126 0x2f9266fc7d71996 0x6d44964ce38aee) (w 0x16cc28285351032 0x320445384d90b72 0x337c67188e70252 0x224c47d8ccb19aa)) (q (w 0x2f8c4534ccb91ba 0x62c0a24cd590fa 0x2f141f24187830e 0x337e09a8b448317) (w 0x338e27380e10289 0x283a672c5a30b15 0x5ba673c1bb06e6 0x9bc216848f0bca))))) (q (q (q (q (w 0x123e287854682df 0x17c221cc21b0871 0x18f22f2c5c10b3a 0xdcc072831712a2) (w 0x394615898499d7 0x33de2948b329857 0x246a62bcc57081d 0x244c5c14cf992b2)) (q (w 0x23064608a4a99f7 0xf1a309c6170c26 0x221c12a43c780c6 0x1184007840e910f) (w 0x122e28f848a99ff 0x6e0a4801b0289 0x1cfc0a480ad0a91 0x139408389af0d32))) (q (q (w 0x6c4338148815b 0x1bdc3518b430642 0x142c2158baf0e96 0xb1c36986d9015a) (w 0xefc1e1836d06be 0x41c272862b182e 0x2ebc01d8832815b 0xc84285801b0292)) (q (w 0x26bc34089731686 0x1bfc38187051242 0x13943158c17015a 0x2df4369401b820e) (w 0x20c43a40ad96f2 0x4643c042c78f4a 0x147e041807d0f3a 0x20443d681190955)))) (q (q (q (w 0x55c0a889790a3e 0x147e1b88b1a8957 0x13522a4c03d0b01 0xdcc310468187ce) (w 0x219e52d84da9067 0x90c28e8c0f00a9 0x31641998335056a 0x1476318819280ab)) (q (w 0x14724d7cb710c76 0x16d42f7451d8c66 0x2c6e55e83d294b7 0x128c4f54b7183d2) (w 0x10a25d7c13f172a 0x1fc13586050062 0x305e1018590981f 0x2d2241ec83d0806))) (q (q (w 0x62a680c5310a56 0x100c0fd841f04b6 0x1c2c1a7868e8317 0x1c4a1fdc3fb1266) (w 0x44003800d189e 0xda41de470b90a2 0x208c2d789569267 0x1dfc38b8839088e)) (q (w 0x21340088007001a 0x45a385c7c10e16 0x45e18280d701ce 0x257a3e0c0d70ff5) (w 0x3400387130b5e 0x165402547fb8022 0x197c4c6883892af 0x32841b185c10e72))))))) (q (q (q (q (q (q (w 0x1c00887fb0e1a 0x21423fdc70b001a 0x209c3fd870b1746 0x2e8e4fc88268ff7) (w 0x163463dcc7b0c5d 0x1fec42285a30b22 0x340e13b82030e16 0x341641c85e709ce)) (q (w 0x2f662bf8bd90af9 0x99c13280850605 0x22f630c88bc8607 0x80c10082710605) (w 0x2cdc373427184ee 0x1b8a181c3050dc2 0x168c41e80e10946 0x208a59bc363108a))) (q (q (w 0x90259bcb3712ba 0x21142d18bef0d6a 0x1c008870d06c6 0x341e18f8277001a) (w 0x1e0424081c514f5 0x99c13280850582 0x2cdc32a8d070b5e 0x442f385c10efe)) (q (w 0x80c100800d000e 0x2142100cd051072 0x804132c74906ae 0x80c00680070022) (w 0x1c5c4fc877e8403 0x4400680070402 0x2cde2fe88268403 0x2cdc4ae865510a1)))) (q (q (q (w 0x20e42f38d030402 0x208c2d78270966f 0x80459b87170692 0x340c00680070022) (w 0x340a100c5e71072 0x9c62f388391746 0x21145f78c7b0b21 0x1654138882f0b2e)) (q (w 0x9dc10185e70402 0x9c633387508403 0x1c34101836304c9 0x1d9c2e08b6916c6) (w 0x2104330862f0b46 0x3400380110402 0x1c0088713104e 0x20f43894265801a))) (q (q (w 0x12fc00680070022 0x1c5c223877e8ccf 0x34003801104ca 0x20f62d2882f8e1a) (w 0x3400380110cce 0x1ad43168c168ccf 0x210413b85e70ca6 0x4441742778402)) (q (w 0x1032316c00d000e 0x9dc333862d12ba 0x163213bc00d0406 0x441018277107a) (w 0x246a13bc00d000e 0x4ea206c3690e6a 0x10343a48be5186e 0x17043bf88510ca6))))) (q (q (q (q (w 0x1c2c09f82011082 0x44132871704ee 0xf1209dc00d000e 0x1a02100c2d90386) (w 0x148438c42658276 0xf9c26d426584ca 0x6d445d880f0276 0x10ec1328683038e)) (q (w 0x12fc09d842f086a 0x9de29084d484cb 0x9da206c36d04c5 0x2ed2316c13b07ce) (w 0x18ea333c30506d2 0x1d2418283250c22 0x1bfc38089291242 0x1c2e07a8369077e))) (q (q (w 0x1c2c09484e70ef5 0x9941f384db0efe 0x10ec21a862d0d06 0x1dea385c13b085e) (w 0x14142a2473593f2 0xefc382897309aa 0xf9c385877f06d2 0x10d4316868304ca)) (q (w 0x99609d842f0876 0xcdc45d8ae50e91 0xf9c132877f068a 0x4ec21d842f086a) (w 0x136c094873484cb 0x10d4316868307ce 0x1dfc09d843b085e 0x200c29a86808c5b)))) (q (q (q (w 0x4ec3168749070e 0x19c2132c71904ca 0x178a316c0d301be 0x1c2e2c8858b0572) (w 0x1c4a39ac305187d 0x4a43a48ca112ba 0xf9c32a84db0efe 0x10ec21a82651676)) (q (w 0x203e38c813b085e 0x19544ae85fd0efd 0x1c64407877b011e 0x10ec21a82651676) (w 0x241a407c13b085e 0x14d440181af01fe 0x68448348038a0a 0xccc1e9850501ea))) (q (q (w 0xd6432a839d139a 0x20be27380e10cf2 0x137c5f583a30271 0x1dfc41787491006) (w 0x1c6409f880f07ce 0x10ec21a82651676 0x1c3226fc13b085e 0x168c4ae876702fe)) (q (w 0x1dfc0948749011e 0x137c45d84db0c5e 0xf9c32a82770d06 0x10ec21a82651676) (w 0x137e38c813b085e 0xd641e9839d0e31 0x1d9c0bf86210e92 0x7bc57b86610b46)))))) (q (q (q (q (q (w 0x111c38b47498af6 0x38437147498e92 0x17042ce84a309c6 0x137c5cd87490ef6) (w 0x4ec21d842f086a 0x22f439346e38af6 0x17e23a4c4b714ce 0x20c3c0848105ae)) (q (w 0x22ec00a81e102ae 0x1d2406780e101ca 0x111c5b38b3b0eda 0x13842e0859d0416) (w 0x1a0c26f8b9b0946 0x10ec21784350dc6 0x10d421d808f0276 0x323200ac13b085e))) (q (q (w 0x1b8e5248371041e 0x107c21280850941 0x8040e1869c9007 0x138c070834506d2) (w 0x2da43bd87810e2e 0x200c02d8087010a 0x5438685af084a 0x2e6c1f383e50bce)) (q (w 0x10d421d808f09be 0x90a00ac13b085e 0x168c2c8408f833e 0x67e10c82210ece) (w 0x2bea00ac0150efd 0x186c26643e586fe 0x3fc26843e78c22 0x46c092873c886b)))) (q (q (q (w 0x158c3ec860c8877 0x28a4004801489bf 0x12344c780130c1b 0x1cec2b0851b091b) (w 0x246a34ec6530aba 0x9c627184a304e2 0x1cf627180e11269 0x16a43b3c44711fd)) (q (w 0x18fc4a58b348ef7 0x203e1b781b90f03 0x20be2d18401178d 0x20f652286eb0635) (w 0x54c16f8b0313ad 0x138441e80cf181a 0x235c04383690946 0xb7e44189f90fba))) (q (q (w 0x2d54075852d03e5 0x100c0b7871909b2 0x336410b899f07b6 0x238c41d8c331782) (w 0x198c04385af05be 0x220c4fc87dd12ba 0xb7e29f83b711ae 0xcdc182888912ed)) (q (w 0x4a40918899103e 0x1814134816d19da 0xbc214842502a6 0x72416f80030066) (w 0x21c2d783690f72 0x27e43ee895d0cc6 0x14fc1db88d71106 0x85c0b783f285bf))))) (q (q (q (q (w 0x10a4213803302da 0x198c16f89a50936 0x14fc2d7895d010e 0x220c4fc87dd076e) (w 0x284c4eb416f91ae 0x1cac067867d02a6 0x128c27084b5107a 0xb7e4fc87dd06d2)) (q (w 0x166444c83050ec9 0x23d44e980cf0ac6 0x238c41d840302a6 0x6344fc87dd05be) (w 0x12cc2a542df90d6 0x26a4494897314de 0xb4c1e287010e0a 0x11d424d87b90392))) (q (q (w 0x220c1b483e90852 0x24a455782489077 0x72456f48899352 0x20ec16f8bc09177) (w 0x1c0445d87b90106 0x1dec31786631112 0x1f741b483b70a7e 0x220c0c6886b13f2)) (q (w 0x26a44948c9485bf 0x20ee2708cfc8ef7 0x244245ec3731855 0xca2483c2210ac6) (w 0xb8c55e43298442 0x25de1b48976926b 0xc544c7c61d1555 0x1d5c392867d0f22)))) (q (q (q (w 0x13524d2c5c1182a 0x1d922c5c58b08de 0xdcc18e4a138ac6 0xd8421c4a4981b2) (w 0xdd42e4863e94df 0x41402e82da86eb 0x1b5c34786710dba 0x1761e283bf0542)) (q (w 0xf120b2c1cb02c9 0x284a16dc36f037a 0x146426c45c98416 0x1e444c7831a8a33) (w 0x30543ab87250cfa 0x274c1d8468f8b82 0x22ec3dc849b1756 0x1b1c3ad801700fa))) (q (q (w 0x82c44482df0e02 0x22b41b4886b031a 0x212216fc8830a06 0x5ba1d8c26704b6) (w 0x258c0f9416f840a 0x4a40aa8c33169a 0x7ce0438851074a 0x10a40f9818b0489)) (q (w 0x96c17c82ed0c0a 0x5bc133826b05c2 0x140c45682df010e 0x235c47185a9131a) (w 0x1f7429f885109c2 0x186462f416f89ce 0x18743118a408317 0xe1c19b893883e7)))))))) (q (q (q (q (q (q (w 0xb7e32b8b8084b7 0x14843298b0d17c9 0xbe6458878085c3 0xb8632982e10c5d) (w 0x1f1236ec0850f49 0x1e060e481c7058e 0x22428c4e70a95 0x10a249ccacb07fe)) (q (w 0x119441749638dba 0x263e672870b085a 0x13c4231844b1691 0x13c6629888288c7) (w 0x26da509ca7505b5 0x14fc0f181a105f2 0x2abe329873294eb 0x170453a869d10e9))) (q (q (w 0x29d64418aaf1102 0x29d2557c87d03f1 0x1654557885316c6 0x29d643b888318a6) (w 0x82437a86b7013d 0x21ec11089070642 0x21f443888750b46 0x192204fc1110b2a)) (q (w 0x27c43646b79462 0x21bc35b837f073a 0x22042e082d705f2 0x2ac2bd82470ca6) (w 0x110459087e7034a 0x2dc0298410813f 0x21d416385a30842 0x18bc43b809f0f4a)))) (q (q (q (w 0x16540fc40538ca6 0x114c02988530c5e 0x118c2a684fb08a2 0x201c5a4887714ea) (w 0x14a428d85210a4a 0x141443e88830ca6 0x1563af805480a7 0xb645098cbd16c5)) (q (w 0x78c3d287e71162 0x170429f89b703da 0x119452c8bce813f 0x18bc44186470c96) (w 0x14c440809f0abe 0x27e232864680a7 0x14a229c11d0efd 0x49c2294053996e))) (q (q (w 0x14e4ea805288a7 0x2e422a6c0eb1981 0x145a4dbc20d01be 0x100c63645178cc2) (w 0x1484518c4d507fe 0x179c4c74a758ca6 0x2abe43a84030b46 0x27ea565c403131d)) (q (w 0xdfc403887b0ec6 0x1984325884318c6 0x21b429080530f8a 0x214c28b85cf05c2) (w 0x201a28bc87516d2 0x1d8e1bf83a313f6 0x28824fdcb6916c5 0x19544e64adf86fa))))) (q (q (q (q (w 0x2c365878c2095f7 0x1704590c5971705 0x2cee2518bcc966f 0x22025aac5a31815) (w 0x7ac05e4b818a06 0x32e41778099058e 0x19244368397121a 0x12042e787a5153a)) (q (w 0x93c2fc85e508ea 0x1e4457e8771182a 0x214c2e088270f1e 0x1924140890c8133) (w 0xf425cdc5cf0b6a 0x2d9a4ddc6491376 0x8843ad876f049e 0x26ec1ce886d01e6))) (q (q (w 0x18c431983591736 0x264527863f0c22 0x31b42b18d010882 0x16542d18b4f10f6) (w 0x257431785c110a6 0x179c32a882710e2 0x26643a89fb10f2 0x6cc1bc872d0f49)) (q (w 0x30b42ad87e70342 0xe74403886d0222 0x93e41383a3121a 0x11bc0268bc91375) (w 0x93c324864b0b9e 0x138425181f910a6 0x21f435e85c10b2e 0x21ec31385e70caa)))) (q (q (q (w 0x21d44fd887906f3 0x266441809910ee 0x1f9c51f81bb1675 0x2625d1c7c509c2) (w 0x220c32a887515ce 0x93c52388068133 0x128c3e28ba3138a 0x41c4cb886c849f)) (q (w 0x21d404c8b80932f 0xde40f488788133 0x176c159888107ae 0x19541d086490bbe) (w 0x195412788788bbf 0xa5c41385df157a 0xf1c3d2424f90ee 0x33dc429872d100e))) (q (q (w 0x1a8c127837703d2 0x195404c8a610e6e 0xa5c41385df157a 0xedc43b87c5132e) (w 0x21e42f987a4849f 0x17042ce81e903ca 0x22041e988530b9e 0x20041ce8847153a)) (q (w 0x189c315887b10da 0x177c55e86550132 0x17ce1db8997104e 0x87c21586970ce5) (w 0x248c4db8b7b1242 0x18c2ce869b0d32 0x1e9444081ab078e 0x144c28888530582)))))) (q (q (q (q (q (w 0xddc4b58b4105ca 0x21b41bf8397100e 0x27343258b3310f2 0x17cc12785050d7a) (w 0x21c43e28297132e 0x195404c83b710fa 0x209c43b85df157a 0x444315855a849f)) (q (w 0xe74403886d0366 0x1af427087a50746 0x78443c872d07a6 0x177c55e824f00a6) (w 0x21dc32a88270946 0x18fc28e863a849f 0xa761ac8abd053a 0xb9610686d51719))) (q (q (w 0x173c2eb80f310f5 0x1a641bf89bf0c92 0x3fc03184d11246 0x73c0f288070f4a) (w 0x21e432a80990342 0x2e5a1e3c24f0a2e 0x2c2c07945118a6a 0x144e49089bf0ec6)) (q (w 0x2d5c05e80970851 0x1e9402d82fb0936 0x144c34c84d10292 0x21d42d4880110f6) (w 0x6bc32a8099078e 0x201c07f851710f2 0x340204bc24f0a22 0x2eb4149859f089a)))) (q (q (q (w 0xbee32a88270bae 0xbec43d8221012d 0x93c28b887909ce 0x19242ed8a20812f) (w 0x91c04b886d073a 0x25e32a824f05f6 0x25e04b8bcb10a5 0x11e4153c9c7054d)) (q (w 0x25c3e281e10c5e 0xa9a04bc655104e 0x31c426c42a783c2 0x18443bb85050dee) (w 0x1cc42fc8a790c3a 0xbbc3d284810366 0x201c04c837f072e 0x165428b887912aa))) (q (q (w 0x18bc0ac80c910da 0x25c440824f0b82 0x209c32a82a70582 0xf4c1598abc85f7) (w 0x78415382fb0c92 0x17d2159c655104e 0x1dc458582fb8b82 0x1e9424085590e8a)) (q (w 0x209c55e83d303ca 0xb0404b88810caa 0x21e415987c509ce 0x1954574824f0a2e) (w 0x15644828434878f 0x214c3d2843589ce 0x1054177880710da 0xf1c1cb83a3073a))))) (q (q (q (q (w 0x25c4408099104e 0x1f14127851710f2 0x26421a42ef8566 0x145c43c80971102) (w 0xe5e15987c5049e 0x318c39f851310f5 0xc7c123865510a2 0x145c43c81af10ea)) (q (w 0xe8e12782b30f8a 0x2e40368b4f0151 0x21d41d18475017a 0xe84127818505de) (w 0xe5c3d2809503ca 0x2cc2036c827121a 0xa74539879312e6 0x2e60d784e71326))) (q (q (w 0xf5405c8a3b0539 0x11f424087a503ca 0x21c403683a308ee 0x195404c882710fa) (w 0x145c43c80971102 0xbbc15987c5049e 0x2e42e882fa80db 0x21ec2e386a30ee2)) (q (w 0x8f44f6874b0e8a 0xb5c24084e710a2 0xf443d28359157a 0x1b4436839d190a) (w 0x209c43e8871035e 0x25c44086550132 0x1f14127851710f2 0x201a036c2ef0566)))) (q (q (q (w 0x93c32a806d12aa 0x1b465e885280db 0x195465e406d8caa 0x24b430d8bcc812f) (w 0x1f1451f84e70173 0x253c23b8546847b 0x1d841ba82c512e6 0x2e6c079804d0ede)) (q (w 0x158c2e086310c66 0xfa127c6290442 0x192446483fb06fe 0x17442e985810866) (w 0x1ae44df8afd0b9e 0x1e543c4878f009a 0x18a41278a4f0e46 0x8f4064886d0442))) (q (q (w 0x340440384410352 0x31b42b185050a6a 0x168c5a785c110f6 0x140c31788810b2a) (w 0x21c404b885310ea 0x195404c882710fa 0x1f9c28b8879097e 0x1954399403f80da)) (q (w 0x128c51f81a2809b 0x2644218297100e 0xfc43b806d0fce 0x1f144cb80530f8a) (w 0x21dc1db887900a6 0x6d807e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,10470203527),(7,119860593524871),(9,119860593524883),(10,80273342496881),(13,144295842228659863863643006526055090692113),(18,87971199107205),(19,1044931881915957381),(20,548888),(22,9408911456361258516642),(28,69122249362666984037601406715074740231),(31,140202162528308),(33,108203214755541699262603271),(35,84929621543246900267909127),(36,549708549720457967030062203028),(37,92915846938711),(38,140203907358772),(40,11274756136),(41,15100747828),(42,1085491217536589974),(46,131654425980221078501317135662060438026595000625074281796369268740),(51,21460868448531279285133316),(52,5903647236803349586055),(54,140200685338676),(70,386578382675321619935310031556661039235089),(71,4665503909531882011917083531722886),(72,15089778950056423038980),(77,1035950524204638342),(78,7933005275836798148755),(79,1153061707239268559),(83,549707643026093256057979797638),(86,980563370873278191964204154912),(88,8560226109437932544153),(92,3984933620768070434836),(93,6198822165229935296552),(95,33234270017183118007939101907753426981),(96,2150098843603384418180325745795078),(97,1531272253495500819),(98,96718234970215894479208465),(99,87971199082632),(106,124824616379946375282081811),(116,215421516141055859897210675204),(119,10470228117),(120,837766848812695697),(121,1612349146650828841),(138,3246996287880144789533),(139,3456776133339973017135969551281424523145158662),(157,1335409),(161,17248559200),(172,77380661164101506740494489),(178,8191345248066774179987),(179,855787295844065437),(181,986374640124461203),(182,127006949040225),(183,139654150758489),(187,486443190145482772),(188,4169432588900238794781),(191,508963386433118249),(192,885524789128048197636),(193,66497856775238581711151237),(195,693275137234939515924220420116),(197,1603349094288883773),(198,92363339276341),(199,262463237744553761983627837444),(200,215420307399721715249061290004),(201,34156176199688194714189870),(202,8560226109437932413073),(203,963862685005815845),(205,1878052727767580698),(207,497711743007846619098311368743),(237,9445881507353287975057),(249,486437141824823325),(251,896316942033502340),(252,761166618121920564),(253,1040449724912705683),(254,66800826284575312567279752),(255,465557787601704166823558955341155445915652),(256,96718234826097957221376017),(265,10773132750418941878276),(267,11544076420),(273,732891939128536606404528775175),(276,255042247670922653255986462727),(278,10846928735012546469897),(279,4828271966373406558448462015237556442082164776),(280,3300664114626761056438986344254592105171714054),(282,15503777959),(285,1044962121572753543),(287,1044962120432017543),(288,8560329690579020873862),(289,1035923583082487942),(290,1035927981531652230),(292,11363464596172608782377),(296,732877430173990796885817081864),(301,11437373174605322559519),(302,240188780625044441053803184160),(303,111225344855152483302383633),(304,215421214167891416914290016281),(305,14905446628856175190060),(306,7932757550916841644097),(310,32038858770779428822024222),(312,3210048753788418170905),(314,552155413660648863493387583520),(315,140202833797318),(317,2150158270771006118244577152696359),(318,1157565306396663958),(319,102266259734690),(322,886454532439260765690788126724),(323,14610321265865221685294),(324,60754426100887966350098484),(326,1878031834496253997),(329,9408924972108614082722),(331,117657945448500),(332,34155733495850321685422111),(333,8191322730618124664967),(335,8302030241949530955840),(337,13208400238713585934383),(339,77380661164105355031191705),(342,1035927981732978822),(343,860289795288826018),(347,9445602261084432236694),(349,122060220391571),(351,594283460661206683532781674650),(353,14905446628855839596585),(355,84121833865232),(359,17281748935912820717339922856696512520),(365,11806208971939439157265),(367,77077913376038260135559344),(368,140202833797303),(370,267426484172766186153988792325),(371,5192928280801425499380662037373073),(373,140752924778598),(376,1878063174000508996),(377,1531272257320755225),(379,9408875411620918272162),(380,47152276415555693814554656),(382,1603343596663513129),(383,1387141124581662756),(384,1035941177416278153),(385,11400551738554248929284),(387,11363464597822077575188),(390,11437373169657520111635),(392,1153027620230111281),(400,11437260579666835849238),(404,767558491468895913001538101270),(405,139648446144533),(421,108202661146027513818218537),(423,1022574139377333904683198504998),(424,1270082716897075218),(426,544751652698575308123723169932),(427,140200686051494),(429,1040449724912951449),(430,3568273057008844520987282489614879135558271005),(433,3984960621472899309609),(434,11363487114170745634861),(437,8560302670631463428232),(443,9408852893622244491421),(444,77077507371963373281009716),(445,93696104730990772742447142),(446,12685009052),(456,11363446581224343412756),(457,869299743725289634),(458,869299742987010207),(460,1842008533156143110),(463,1906764406487333341657515841339414),(466,824253300681728153),(467,9408879909722651959458),(468,1148522919883980959),(469,39549238965584192134406619435800870934),(472,70126184008296385312227464),(473,32702415023542671729326757736682564768141433520132),(474,123709487833241),(480,141302278135904),(485,1157531219388539030),(492,187473980727325),(493,905316444572688534),(494,8276134276314787336632057165553712),(496,8296352314547184466384474482073604),(497,10330568524685056933913),(498,140754601893951),(499,12618126937555850543126),(504,28317776302989068784110057676141660974287203385348),(505,13691822212),(507,108203214796074646000820303),(510,3763487110841554223108),(517,119687567288493311217205314),(518,14905446628856175239223),(519,1035941177416278150),(520,1035945575865442438),(521,1144046262788145329),(526,127558852092039),(533,15053020595190753755202),(535,923326993851793540),(540,2150098843603716459575852614696964),(541,7896030706402270937174),(542,15089828501747556081668),(543,11437445230550093045801),(547,62126769479721),(548,72241878047169870420320452),(553,968358042658701364),(555,262474421489161483201370275844),(556,140200014766233),(557,108203214755541699263078479),(559,14610298723676822274079),(561,122610379268148),(563,93694961046367352297766943),(568,756690502862307349),(569,169880452743188),(572,9408924973208125710498),(579,1085487370991116421),(580,9445818456959444705440),(581,9445746393866841620625),(582,8855450585157538005193),(583,12986944721041146249247),(596,436899197472735252),(597,720660062951161872),(606,102762605773346755779280900),(611,8194885795656482901274490455908384),(612,17181761705),(615,1906764406486890619787100750528520),(619,123709487833235),(622,9408852905719019782279),(623,7261894955399589720454443146010656),(630,2089249140121645640189681982504982),(631,12987016787981636993041),(632,15571099700),(634,1153045214363123867),(639,15034196124),(641,16174883009),(650,13134590744420275560516),(652,123709756727446),(655,11363446580124630491177),(657,1040455223679312073),(659,34156139369260888915189777),(665,968387732626989206),(668,11806425149670295011373),(670,4169432588900238893109),(672,141303351877744),(676,886400735277397600360252645383),(678,1013396238090027155),(684,12987016787981636935697),(685,292183169190859650092543246358),(694,3984789484686924988445),(696,465557791211973076273556290793870771535879),(697,4169459615997909925924),(698,1603343596730744868),(701,15099961385),(705,1035946125218201747),(706,767600205018230451037509443606),(707,1049465721200238742),(709,1044962121573064902),(711,693275741697817789794676277265),(730,279808000370424893023302664236),(731,1860051524471373874),(733,262474118076930293647676858374),(734,5866771764703707406471),(737,29319698144460635835392031),(738,14647106643980540108804),(740,257522660520223598624312205332),(746,1648379043718479918),(752,1080995317645164718),(753,1144046262788145326),(754,1657386792661680169),(758,84628054247701536751951879),(763,111225344837137533896097839),(766,92362802372633),(771,2393557092557860778723448497274888),(772,111225344855152483302244369),(773,1000352269719158943043713048608),(774,8855419053362740609158),(775,77380144848956865694474416),(777,294662374184225098464238010388),(778,217896187330714006963695591444),(784,508939747000229929),(786,15938536383717355175986),(790,1823994134646661126),(806,9445881516149314142367),(812,1148550411634352311),(818,28412966746644428917776404),(819,292173496603566979559526236182),(820,1769950938648330244),(821,77380661375804226412142761),(822,1787965337157812228),(823,130870573697649219320668185),(824,1823994134176776196),(825,1842008532686258180),(826,2150158270771006118234128973406212),(827,1878034033720860692),(828,396349756315967508),(829,1400676112652476457),(830,3547445),(831,103064911087272209536065556),(832,8191322731717166416004),(833,1008926177124515936),(835,3350793),(836,1878060425221439556),(837,720663361822457991),(838,1751958533056086060),(839,4169428064408883724308),(840,14352044320389790793794),(841,1144031963700273247),(842,292183168969494214858817151007),(846,9408920465212263964832),(848,3514649),(849,3547417),(852,2892061),(853,1153027619761283232),(854,3514653),(855,3547421),(856,1491011),(857,140202632290463),(858,1144046262788087982),(859,633902377990421587931786641552),(863,1040449724912836774),(864,3252519),(865,252559716987521837668862312452),(866,12580949705037439074324),(868,2292179711696774630600197338767377),(869,122060220588185),(870,3547433),(871,1080973868241920017),(872,14942340130748496445506),(873,1783483730447679532),(875,1819512527466643500),(876,1842030525603495980),(877,18610368442077862137924355328336510980),(878,905316443028357136),(879,237501759889461),(881,14020912666830654840877),(882,115154169283418501283086356),(885,48382538571796),(886,1603372184637374567),(888,3579091737046694494237),(891,3547447),(893,118210990366855),(894,127006345191593),(899,3547457),(900,3252551),(901,9372026980913873797318),(902,756685010740740136),(903,11363464597822077575193),(904,15532708014095745040434),(905,109960961769604),(906,1080995317645164711),(907,864771401797632064),(908,139647775719556),(911,229251932921885),(914,3481957),(916,824246703410585748),(918,77380661164111952100982929),(920,4501514520123631337520),(922,93696104730988573517619222),(924,1080944183911415920),(925,1153045214430617760),(926,232759023736089629429070028825),(931,8301940164456271118407),(932,3984965142666524524564),(935,77378373722804218773110941),(936,103366404595866019574505497),(937,17181843687),(940,12281241623),(942,140752992075840),(943,16175128801),(946,257521149362949080337843781652),(947,1144046251109949481),(951,2393604140929220610521119093817382),(952,3481969),(953,8855256897381701705751),(956,15237560108916392214578),(957,1878034033720860708),(958,1008886589873487968),(959,80273342496820),(960,617046479626207265),(961,7084373967159050666048),(962,13134568226420125245481),(963,419245489656327940694835022079388746301444),(965,900806792731369495),(966,11806208974138932191257),(971,76774205857309945924624532),(975,127007083274375),(976,2398328960301654081565),(981,508942495779233824),(986,7516979252),(991,1044945627757322376),(992,1787965339506745350),(997,118210788761747),(998,9408708776785840767129),(1004,108203214755541699262930991),(1008,126456051982423),(1009,11879620740),(1015,1785012996066870552301426457100305),(1021,10939588632),(1024,17114734823),(1025,4868352776762076194017333812428969),(1030,711647912471830561),(1031,34156139193597960304959513),(1037,693273021577830168731614085127),(1040,1603338096756564009),(1042,900803498021822473),(1044,1153061707843379407),(1046,1153061707239055519),(1047,1040445877025079497),(1048,96717644530288698296041501),(1049,508937547775549469),(1050,711652310518341665),(1051,208914457567285),(1053,1585320400987365407),(1054,396349756114501652),(1055,208914793111605),(1057,140202833617055),(1060,70126183859670450447646854),(1061,126034501659950163855482900),(1063,693273021577870709375000322056),(1064,1585320400517333017),(1069,59152755425690987526808712696490737700),(1075,1040449723704721505),(1081,122407650373614628820762655),(1087,67963718123630520544414784668303507460),(1091,27038962371691805898128501536506245975899488976900),(1092,1878034033720860713),(1098,732894659248524227467590967313),(1102,7416311779893550694533),(1108,12752183459),(1112,10469515325),(1114,60755274651115357593468980),(1116,1071984270166646953),(1117,96717644530287598515855377),(1118,3246996282932208222237),(1119,1585320400987086873),(1120,2190757758343300619496423199899668),(1122,1391679912071200804),(1124,2150128559605231334346751075393563),(1129,208914457567291),(1135,869283245211238428),(1140,100615380697118),(1144,93089686439286747636670484),(1148,51177427936564980627961963804627206150),(1150,106115154411670),(1152,103366958043227526810714191),(1153,27985395772),(1154,2892057),(1155,267426484357233630739844898852),(1156,12618104422856315822102),(1157,27985117261),(1159,6198831172421740118044),(1160,267426484172766186153988898852),(1161,3416421),(1162,3023205),(1163,12618009843414641926169),(1164,2150190453584585897409895756611588),(1165,1387141674270367769),(1166,140202162643142),(1167,3383639),(1168,3383607),(1169,1785005566613209172068741805162504),(1170,19607897943394122334570776875350802452),(1171,140203706032318),(1172,3416445),(1173,32644576194309887697002527),(1174,4501491996077509509152),(1175,28723593329),(1176,84628017358724685541613588),(1177,11806208975238511108144),(1178,7121294490099111927953),(1179,9445602263832338882705),(1180,8043748802220925706402),(1181,122060220391577),(1182,11806208971939439157273),(1183,3121521),(1184,1040455219181781016),(1185,93089501971846011145134105),(1186,1144001726795407492),(1187,13208400242012188368966),(1188,864738961506115607),(1189,3121473),(1190,7674552683927042113669),(1191,262470492037476332793191841836),(1192,3121461),(1193,999905231423922216),(1194,1153061706769375391),(1195,128104446902359),(1196,2548021),(1197,1148518521434792086),(1198,17181515945),(1199,127554691555352),(1200,140749702610984),(1201,70125372288514443889246224),(1202,140200014766230),(1203,3416405),(1204,127005875314838),(1206,140202162249878),(1207,1044962120432017577),(1208,8560329699926144901289),(1209,3514721),(1210,1144014371111247925),(1211,19647332217233583619997728),(1212,87971199090823),(1213,15384836788193312669716),(1214,127008023060630),(1215,3449173),(1216,123709487833238),(1217,1148536115969646727),(1218,1531272257320951837),(1219,1148549859328319657),(1220,725165861937610782),(1221,2629943),(1222,17181843657),(1223,9372026980913873756358),(1224,67101249760377172994998414),(1226,32038895686789422668677150),(1228,7933005284632488460420),(1229,77380144655277889642840224),(1230,12282150975),(1231,118210990096519),(1232,140202162249881),(1233,25502253107),(1234,4169428064409085190180),(1235,1044947826982305928),(1236,3416373),(1237,229255758225461),(1238,217902232402538453024372981780),(1239,940868586033034647325047635997),(1240,3579060207451256389661),(1241,28317776302989068642133190450579977017154502541316),(1242,3514709),(1244,7895931627206777421888),(1245,633902377990588229915770339516),(1246,292185285142968258385817280553),(1247,3383655),(1248,725163654659670032),(1249,9445881507353287975065),(1250,4353868498393568108569),(1252,1603340847884345380),(1253,9445746390018014355616),(1254,1153061707239137463),(1255,9408924951217222000800),(1256,186922882973773),(1257,1035946124077498521),(1258,17248821300),(1259,1143998428126150710),(1260,32038895686789422534418462),(1261,4501257784704677158937),(1262,3121509),(1263,4501275800752655581220),(1264,4501275800752655466516),(1265,11843079942089057124372),(1266,864776894657568821),(1267,905311496300576913),(1268,141301607047254),(1269,26599393549769103206694932),(1270,3984933617468998909984),(1271,2109519168511405015395448205246472),(1272,11806641322452408827960),(1273,7416352313389977116820),(1274,17248616641),(1275,97019543903250137147949064),(1276,53330676457497),(1277,123708548587577),(1278,118209782268057),(1279,84121766518805),(1280,761196308493181061),(1281,140753662836760),(1282,19647332235247982129446937),(1283,17114734824),(1284,1603349094557614116),(1285,905320293467455641),(1286,29319476643902018849783828),(1287,4501442454831938109472),(1288,4501442451532866355232),(1289,32643395476571337148047377),(1290,968361891083747475),(1291,93696104744503220824875046),(1292,12986944728738331893789),(1293,77380144655275139454468253),(1294,240188780625044442153583312928),(1295,93998336303003415255498774),(1296,1035932380182200488),(1297,122060220588179),(1298,292183169190859650092543557664),(1299,104464745152564),(1300,1080983771162443888),(1301,12617996333166656798775),(1302,131953610039350),(1303,160950945671164982053786877972),(1304,9445881515600565166281),(1305,186922883014676),(1306,154487289954324),(1307,36876222287734175758221344),(1308,9371851300941021257782),(1310,9445602257235269116061),(1311,10470227989),(1312,4501491991128901591069),(1313,1711554781283581972),(1314,169880452562964),(1316,11363446580123690835993),(1317,11363446580124630458388),(1318,26599393549780649756663828),(1319,25502367857),(1320,9445818439364976550033),(1321,16107765869),(1322,824246703410585736),(1323,48382874132505),(1324,15638257716),(1325,500914421643819640010504582637496452988972),(1326,1387138925356941337),(1327,13356163207),(1328,12618104422856248205334),(1329,864783493337776153),(1330,141304358568000),(1331,549498534073352212),(1332,65428190330900),(1333,226506643800084),(1334,59379533897748),(1335,17613609734229285804612571495567343620),(1336,1711563578450518093),(1337,14610298737421724516418),(1338,1148549861476065481),(1339,229254080528444),(1340,279807093712985205292776423456),(1341,279807093712985201994241540128),(1342,140203706007647),(1343,118210789040275),(1344,2531609),(1345,10920981434131632431142),(1346,100059920670745),(1347,105565330546713),(1348,11363446580124630417433),(1349,900799097895395409),(1350,5679292592765584805315171336822809),(1351,864776896871931929),(1352,26598877040935039339249684),(1353,3481897),(1354,17281748935912820717348933904443293704),(1355,12986944728738331598873),(1356,1785067471473744751977227037753366),(1357,707149264069992584),(1358,1153061708312879287),(1359,141300197670966),(1360,304568916554973916234814586902),(1361,77378373745326065200660625),(1362,17248952372),(1363,4353854988144777281556),(1364,15237542083521692524599),(1365,208915397484604),(1366,2393485284176568275008929151631392),(1367,1144041313374445620),(1368,11363487114170745634845),(1369,76774205852805246517166228),(1370,11437373172956055117849),(1371,125732639067887431091535894),(1372,34155733468816079336177681),(1373,905316444572688532),(1374,869298643609600157),(1375,716158662683574420),(1376,77379554490088414483415196),(1377,396347557091360797),(1378,963854442091814998),(1379,93696104744499372399837215),(1380,77077249176143169047486504),(1381,9372026980913873871049),(1382,36875816589983236523024413),(1383,16175079625),(1384,1153061707440439455),(1385,160950341060667709701239373856),(1386,25502294076),(1387,292183169190859650091066851350),(1388,693273021577830168732083888135),(1389,9445746396066401747101),(1390,208915396993053),(1391,8486358061751725260956),(1392,108207679151342560238952546),(1393,58337681405932862709162129),(1394,118210789040281),(1395,17181761737),(1397,9445881511752878506183),(1398,34156139337730741841952785),(1399,1148541614467629206),(1400,9445746396615687774361),(1401,11363487114170879877149),(1402,127558449889344),(1403,15571099841),(1404,27985281084),(1405,140202632290487),(1406,3449189),(1407,34156139364747941895282724),(1408,3984789486886149554208),(1409,29319698144469982288207903),(1410,140203907596478),(1411,3481959),(1412,4169256928723025002513),(1414,60754426109897365769084980),(1415,905311496569036933),(1416,139650191007785),(1417,16040517807),(1418,13208400242012188368934),(1419,140202833797270),(1420,963870386419851397),(1421,77378373754328316653076637),(1422,1080943079768596521),(1423,4169256927623245013024),(1424,1603343596999467076),(1425,229255423000612),(1426,8855301925678172479529),(1427,26598877040935039339233288),(1428,12752183335),(1429,1085491220154228896),(1430,123314603042287727034376258),(1431,1612345296749518889),(1432,12986944727089064181791),(1433,77380661294719090073788573),(1434,96718234826097957221507104),(1435,195720653889604),(1436,108203030288100962167349295),(1437,3579091737048976195604),(1438,7121262956098378498064),(1439,8276094662233603991439555902849056),(1441,93696104730989123407650835),(1442,106115154305174),(1443,106115690315806),(1444,119860593524788),(1445,8264848494286016135264),(1446,108312164221061),(1447,140202162643145),(1448,67707262250732623760662624),(1449,767558490878600102642631122951),(1450,1040449725382860996),(1452,12987016787981637361696),(1453,122609976541214),(1454,756683909819277361),(1455,10478421703199000076314),(1456,869283249304879120),(1457,15100870713),(1458,25502244924),(1459,229255758544932),(1460,123708548587689),(1461,968374535937269896),(1462,3113067),(1463,25501859899),(1464,77379554359468629844836509),(1465,855784545857036423),(1466,481942339095797801),(1467,767558489734897463724165423142),(1468,14020966683637904154656),(1470,25501900859),(1471,1657386792259289136),(1473,1603340847951962180),(1474,1071984270166909129),(1475,693273020766173422891324063764),(1476,108312969494662),(1477,111225344855152482161532969),(1479,9445881507353221210272),(1480,17281748935912820717339926705188536328),(1481,767558489734897463723427094553),(1482,123155503587415),(1484,106690950460167170545598472),(1486,130869466852464702311833605),(1487,492749102924242514252317917318),(1488,14021128836867210838052),(1490,118210252169369),(1491,549496335721177165),(1492,125732639139953822296227878),(1494,140203907670238),(1495,67703055884107232242221076),(1496,108202698242201285109932073),(1497,15237433991633413128247),(1498,2393485284176568275008928950255638),(1499,8560226111637156855941),(1500,1044947826981871749),(1501,25502253147),(1502,1035945575865442455),(1503,8560226109437932347527),(1504,1044945627757215876),(1505,594281344819589377503037358216),(1506,1044949476249747589),(1507,1044949476451098822),(1509,17114734761),(1510,3579091737048640651284),(1512,923348437818286213),(1513,999917328266616967),(1514,11806208971939439288352),(1515,96717644530288698027540505),(1516,7261909810680282510471119617310798),(1517,93695551342177711003418671),(1518,767558491468895913001336619015),(1519,140202431144134),(1520,15973810407),(1521,1711434935858372661),(1522,1148544363917926583),(1523,9445746397715132653728),(1524,123158724812887),(1525,140202632290494),(1526,6198813158030546354216),(1527,130857454854241),(1528,1013432522980450344),(1529,124825944730198607066185750),(1530,819740897712709653),(1531,1585320401456857113),(1532,12618036868861905264662),(1533,1144038015041675465),(1534,100066027552789),(1535,8560226109437798326417),(1536,1711427235585761301),(1537,77380661330747888971997352),(1538,9445881510101060608168),(1539,17114661057),(1540,13423050773),(1542,17046929429),(1543,636374026533511809351998939269),(1544,140752991879208),(1545,124825944703176459210506262),(1546,1603343596999467044),(1548,9445818456959444656288),(1549,1148548761293144223),(1550,981897982156013608),(1551,140203907727582),(1552,716156463525953588),(1553,100616656593031),(1554,9408920465212465315952),(1555,693275741697858329887904022548),(1556,48362678100809653972041781),(1558,29319698144469981616922653),(1559,11363464596172608782365),(1560,886434585716887172540965371971),(1561,905316444102901908),(1562,96717644530288698296041503),(1563,1153061707440382111),(1564,2924853),(1565,14430101654),(1566,1013416029299327124),(1568,1013398437112578076),(1569,196270073847861),(1570,1029997546822997900654601773073),(1571,869281050014171284),(1572,76775275534222408760598569),(1573,12986944728738331893791),(1574,1040449725181534344),(1575,17114734793),(1576,108207678930658481849253958),(1577,17114661089),(1578,17181843625),(1579,8486502191234996043975),(1580,16175079593),(1581,96717644530285399425548319),(1582,8892375602350102446216),(1584,1035941177416278183),(1585,1040449724912943272),(1586,9445746397716004708505),(1587,92369177813049),(1588,8560329682331811217544),(1589,15503794311),(1590,9445881515601102094542),(1591,11363487116369903132692),(1593,106690950460167170545598484),(1594,905311496300576903),(1595,905324141154082951),(1596,140202833682601),(1598,1585320401457307680),(1599,8560081978854747472005),(1600,140200686051478),(1601,119687567288493311217147970),(1603,20737564732),(1604,100065759117333),(1605,59243416400319521383055493),(1607,131954817966121),(1608,756690503667785768),(1609,123155503644693),(1610,14020912637693596704804),(1611,93698798068213875686678559),(1612,1153061707239252167),(1613,11363464596172743024681),(1614,720662262310944915),(1615,187473980825653),(1616,92362802389045),(1617,711652309847171095),(1618,13171245515396144726036),(1619,8523332621290513440921),(1620,6863013048721104756898),(1621,6235720160275651002503),(1622,1030000268677015493443380781073),(1623,262463237744585288282276012038),(1624,77077876473529167418736814),(1625,1044931882117308582),(1626,5756068777312087449624),(1627,16175079476),(1628,92369177747511),(1629,702640713217089569),(1630,17181253684),(1631,900803494868099159),(1633,103367511445549738097041439),(1634,292183168969494214858481328150),(1635,1008892088639291413),(1636,140203235606580),(1637,7181353014),(1638,398662333953451403011125076050),(1639,8301904128514037399709),(1640,7121298999746992775313),(1641,16175136993),(1642,1711473419705221227),(1643,2150175607069896720337864199553028),(1644,1044948926493425796),(1645,4390761990389680799776),(1646,125732638950776796537569302),(1647,118210453495967),(1648,141302680043584),(1649,84628386293605060221018134),(1650,130857387499718),(1651,36875816589983236523008025),(1652,1013431426018943123),(1653,4501491973534769365021),(1654,70126184003803232857030790),(1655,70126184003803228830482501),(1656,5152326320672602108958037203271816),(1657,76775091485678565994176533),(1658,831929559901757939104627564577),(1659,77380661308229888955900061),(1660,1400652473152479257),(1661,1878060425221562436),(1662,12986944725439729901599),(1663,8486484173537817460935),(1664,1148540514956050484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19543178a5906f1 0x21dc026888100da 0x197c3a9403f807e 0xfe01f8882809b) (w 0x3152036c26f1965 0x198457340978cbe 0x1d3c49a8aa28133 0x68e62b8bde8193)) (q (w 0x18ea11ec2bf0c9d 0x2c243d2424f87ce 0x155459584991102 0x220c325837f1162) (w 0x1f9c0dc855308c6 0x1f1401f886f09f2 0xa7643c887500a6 0x118c14e809f1691))) (q (q (w 0x21e444185530896 0x127c2d18c6c813f 0x10dc31786470bf6 0x118c225809f0a7e) (w 0x6e0e3801a853b 0x112c27e829d1105 0xe9a14ec09f0a7e 0x31a44418269051e)) (q (w 0x1042159c8270472 0xebc09888030dfa 0x220c47488070ca2 0xfa431b8611138a) (w 0x12c21b84b50ace 0x21f42d784fd0946 0xafe27284bf0a7e 0x166426f8901129d)))) (q (q (q (w 0x2de425184e91216 0x21f443884fd16fa 0xbbe31389290a7e 0xbba17dc5c11715) (w 0x26fc48f874b0e0e 0x214c09f8c670e7e 0x1d044b38929057e 0x152c225829d10da)) (q (w 0x27c0e3847509ca 0x220a177c03f10de 0xbea1bac463175a 0x21ec1ba88810b3a) (w 0x112c15f885305de 0x24a44b3886d053a 0x152c3a287710e82 0x27c0e3847509ca))) (q (q (w 0x13f215fc03f10de 0xafc43a42ef886e 0xbee22582ee857f 0x22d21bac09f0a7e) (w 0x128427f83798106 0x27c29f844b093e 0xafc3e28375154a 0x5215fc29d10da)) (q (w 0x264407580ed0142 0x1f1458681cd029e 0xfc43781c70f02 0xdd60e686511102) (w 0x25405783a90339 0x170431f835902f6 0x259c49484b7019e 0x7341ba854b0e82))))) (q (q (q (q (w 0x13842518b03100e 0x22042798463104e 0x220c328849f0942 0xfc43782bf1692) (w 0x14fc225829d08ea 0x27c29f84ff013e 0x27c29f844b05de 0x1f1449d8806812b)) (q (w 0x114a057c1c7036a 0x21443e281df161e 0x14fc3c9897309fe 0x136401f886f015e) (w 0xafe1f585b4839b 0x26fc489857d1706 0x158c2cb86ff0e02 0xb54134885286eb))) (q (q (w 0x193c1bf83c30582 0x16042be82190b9e 0x2e0c15f85ee872f 0x1d6c4df89130ed6) (w 0x24540c542bf8b2e 0x16d41dc83eb0bf2 0xdd415f857d072e 0x158c31f861106da)) (q (w 0x2df42e08a4f0b2e 0x21bc44186511102 0x12840e68871007e 0x100c43d88830ca2) (w 0x13541fa84170832 0x2d2427480af10ea 0xa7404a887705f6 0xfc437809f0a7e)))) (q (q (q (w 0x25623a84630896 0x1dfa04fc04317b9 0x12640ed41cd825a 0xa765c4842483b7) (w 0xafe2af80950ab9 0x271217dc12f0669 0x33ec3b643a38946 0x4ce09981cc874f)) (q (w 0x17c20e6c2bd0bc5 0x2f0215ec597074e 0xe9e04384030b4e 0x1f2c26d80cb02f9) (w 0x7ec201829c82fb 0xd4c14882ae853b 0x136c20d8300855f 0x3643f943019876))) (q (q (w 0x3f433643a98fa2 0xe0c34640f781ee 0x187c3b240fd8712 0xf1e25c86230707) (w 0x1ce211fc407047d 0x4ec42643d5802a 0xd244fb8b348277 0x105658e8b2487f7)) (q (w 0x6c63d881b11029 0x105e56180e50dd5 0x22f220ccac30fe1 0x106e3fe88e10946) (w 0x253a219c2d305b5 0xefc31f82a1088a 0xa865bc8b7d078a 0x1a221ac1f10915)))))) (q (q (q (q (q (w 0x31443274069823e 0x287c190411f8c32 0x1136251810709c6 0x24ea21dc1290875) (w 0x77c0c144538a5a 0xd8e19c83628307 0x23c2231c62b16a5 0x189c1fb449f8686)) (q (w 0x12e6204858a87ef 0xa1220bc373082d 0xce46244285860a 0x13ce19d8a8c89a3) (w 0x20ba1f0c62b07c1 0x138459d44fd885a 0x14462cc85c889ff 0x1fba289c6291379))) (q (q (w 0x16b460742d385a6 0x14762cc89068a2f 0x27a2a9c36f1425 0x36c5d7409f8c52) (w 0x2360d2808c8aab 0x45a056cb6d0159 0x18ac11741178052 0x8be5b682a0834b)) (q (w 0x2f405b82b10151 0x2de2d98cd48153 0x1ffc25b83730d89 0x22f2150c883181a) (w 0xa4c16f41f383e6 0xac632b89c28527 0x287216fc6310c75 0xcdc182828d04c6)))) (q (q (q (w 0x8c074867106d2 0x44c0858967096a 0x31f45e6855b0e82 0xc5a011c4e10946) (w 0xb2074c3050676 0x42e13982790bc2 0x250a139cb7704a5 0x49c3be427986e6)) (q (w 0x13e4632428d823a 0x316455588d48acf 0xc5c105861d10ba 0xda44d48929063a) (w 0x138c2518a348afb 0x26d425e458b81c2 0x93422e8a5d0dd2 0x247c19387510996))) (q (q (w 0xc1431584a31242 0x162c0a380611036 0x138c070810711a2 0x1843708a4a80c3) (w 0x21d4030c30501c2 0x182c20683c2897b 0x2b64498862d0586 0x1036351870709c6)) (q (w 0x33721a0c3410979 0x222c2be862b060a 0x2b4461b889f06fe 0x12f643a86531086) (w 0x111c053849d11a9 0x210c024889f0016 0x112c280843709ea 0x12f42af855d01ea))))) (q (q (q (q (w 0x39446b85290ca6 0x75c5b1885d10ea 0x2ac2024c7f10f9e 0x235a053c7950cfa) (w 0x1f3c02488cb1342 0x21a428988f28093 0x14d436541d7912e 0x1574225855e893b)) (q (w 0x12f619b8a2e8897 0x297c19a85870485 0x221c54444f589a6 0x1a6c34f89a91526) (w 0x315c26a45018282 0x161e66c84108afb 0x2ef225ec3050979 0x5540fe84d308d2))) (q (q (w 0x1264041855f0ac2 0x2f1a0fecae703da 0xa12228c41f08a2 0x1bbc4d48a4b01ba) (w 0xa163798b071526 0x194c0ed4469864e 0x23f413784f483b7 0x1fc63f44f589b6)) (q (w 0x17262eb8bee8b4f 0x175e21e8b9d0e55 0x19f40a3824d14b9 0x24241cf87370d46) (w 0x18ac251810701c2 0xfb4181439f860a 0x94c16b81808bb7 0x5a411e418184aa)))) (q (q (q (w 0xb44104851c847b 0x1b5c14385d5071e 0x19b43ec87690df2 0x15fc33986690ce2) (w 0x26fc1a7830d0642 0x158c110862b1242 0xa1e1ce86b684a7 0x192a190c34713d5)) (q (w 0x100c0ca434f8a5e 0x1a60e98068832b 0x2f1413586031709 0x21221c7c5ad1092) (w 0xe3e2d6838f0806 0x2c5a297c12718e9 0x328428845ad823a 0x2b622eac0e5060a))) (q (q (w 0xe6421e805f008e 0x175c506404781be 0xa941548047096e 0x1b444a782c317ae) (w 0x13941a481c70856 0x11e283850b0946 0x220c328882d10d9 0x201c2828881081a)) (q (w 0x22fc5fb8b5916fa 0x259c4da87410f26 0x71c438887d0e56 0x13944e884e50692) (w 0x332202fc8770946 0x29cc480887b0bca 0x58448f87710336 0xaac3a0873f0e8a))))))) (q (q (q (q (q (q (w 0x2f5c2a288830712 0x1b5c16186a50816 0x2de456c862d0cda 0x21c443e87070d46) (w 0x36c02f8349038e 0x139425b80df01a6 0x36e43b8b7d0946 0x2f5c4a782ab0bc9)) (q (w 0x2eb4382888116f2 0xb0c56c887b0d42 0x10ac368866d10fe 0x142c283840b1106) (w 0x1d2c3bb8bf70a0a 0x21f45be80db0e6e 0x17c1a481c710e2 0x139425b80df01a6))) (q (q (w 0x2fda06dc8770946 0x1a8c4b98ad919ae 0x37c06d87950f26 0x21c443e84b701a6) (w 0x128c2728349038e 0x51206dc05f10ee 0x141c262842b0732 0x2fdc5be80470a16)) (q (w 0x1d043c98b7915b2 0x259c4da87070d46 0x21f402f80db0e56 0x13941a481c710e2) (w 0x281c441404790ee 0xdb42e68b0080bf 0x16a402f40db8596 0x2cfa02fc8751102)))) (q (q (q (w 0x13940b0c5450a0e 0x2cb42758a4e8337 0x21c443e8bf710a2 0x25cc3808929038e) (w 0x125c15842a98e0a 0x12040d9854a8557 0xb1c29782888563 0xb6416d428990ea)) (q (w 0xd26573887485b7 0x173c2f2893f149d 0x2d8c43c85a317de 0xfc43782d5048e) (w 0x21d42b1887b0c32 0x13844b98cfc8713 0x179443b88070eea 0x2fbc2e7835b08b2))) (q (q (w 0xd2433188750b46 0xb545b188790bce 0xcf4436824718ce 0x2c521a4c03f10de) (w 0xfac1adc6110b6a 0x293c5be82090496 0x2d9c4df8b831776 0x1db43b589131252)) (q (w 0x2d7a1ccc5c10b3a 0x4a440381531192 0x16043138877093a 0x92c1f4842107ea) (w 0x2bf460a8b830412 0x1e243c786af137e 0x22c40e0863f0f2a 0xb1c44183790fce))))) (q (q (q (q (w 0x174423a847d0f4a 0x17942fc86090ba6 0x1674438887d0732 0xb545b188790b82) (w 0x21ec1c4833d10da 0xfc4378c670692 0x279a125c875048e 0x70417c434983d6)) (q (w 0x101c5df42f98fce 0x17042ce86888713 0xb4c32983e48733 0x1e940808883099e) (w 0x6840e881e7100e 0x16c1fa88770f8a 0xd7c1b6827a83a3 0x10f41fd8a9505a6))) (q (q (w 0xb5423d81c30856 0x33a434e888284f7 0x9ec3d280790efe 0x10a4203805b03a2) (w 0x11c43c84fd083e 0xfa41f68b5510ee 0x179c438887d0732 0x11d443a85a30496)) (q (w 0x29c42e08bbb0f8a 0x1e62ce89131252 0x139c43c8a75155d 0x7463e285e7052e) (w 0x21ec43a85a317c1 0x1db416a85e50b9e 0x74440787e700f2 0x21d42e0824b0f8a)))) (q (q (q (w 0xf9c497407990f6 0xbc425a872f136a 0xfa407a84e10946 0x10a45cf887707ea) (w 0xb1c1c48195084e 0x21e424082f90f4a 0x209c23a807900a6 0x168c2e0824b0b3a)) (q (w 0x308203cc87b10ea 0x53c40380950306 0x6d43d280cf0852 0x149c25b81a10f02) (w 0x17e43b6896714f6 0x1f40cf8256829f 0x1094436805b00e2 0x21dc2018ae503f6))) (q (q (w 0x62c1f4814f09c2 0xbe431f861b06b2 0x92c02988790e62 0x1ddc36688750b46) (w 0x17e43b689291226 0x53e2e0859d05aa 0x21e20c5c1c710a1 0x25cc3e2818b09e2)) (q (w 0x167416a85f90eea 0x168c03c814f0b82 0x21ba03cc87b10ea 0x1b6203cc079007e) (w 0x16741ee85e50ba6 0x21b20a7c6330c62 0xbe45d8819586f2 0x1e42b1824b160e)))))) (q (q (q (q (q (w 0xfa421083f50f4a 0x21d423a825f058e 0xfc43785c11716 0x67e02988790b3a) (w 0x2c3c063805707a9 0xdb40a741d182aa 0x67c3c88a4f0c7e 0x11dc16a807910fa)) (q (w 0xfc43785c11716 0x67e02988790b3a 0x95c106803d00c9 0x158c110851d1762) (w 0x2eec2158687032a 0x1c9436689bf0f22 0x67c5c187570e9a 0x11dc23e87a510ea))) (q (q (w 0x21c443e8b8b04be 0xb5409f80790b3a 0x21bc029887905f2 0xf612585c1007e) (w 0x2cbc233809f04a5 0x554436887701ea 0xb1c0ef83790512 0x158c438887d0f4a)) (q (w 0x1dac4df87770dee 0x186c4d18c15041a 0x92c17c8875149e 0x16742e080791226) (w 0x1db4494805310f2 0x65601f886f007a 0x173c22e84c117b1 0x1414384864f023e)))) (q (q (q (w 0xdfc3ec8a79015a 0x149c24080c50392 0x293c4418611032a 0x14c43c82d50ac6) (w 0x1c1c125803f10de 0x1dac4df89290eee 0x170403c803d0eda 0x21cc530403d8b3a)) (q (w 0x9b436b86d301ee 0x110c1e283c306be 0xafc294880680a7 0x2eea056c1a1035a) (w 0xd7c397894f1252 0x14e22183c500a6 0x234c2218bbb129d 0x14c380892901ef))) (q (q (w 0x174c10e857e80a7 0x1f1414b884e823f 0x1d1c2c0419590ee 0x16c031824d0f4a) (w 0xf0c1af826d032a 0x1ddc38386a3078a 0x21f402985f915fe 0x1f142e0824b10e2)) (q (w 0xfdc16a8875007a 0x158c43b8627023e 0x3da029c59d00f2 0x179410485d10ba6) (w 0x24a43b58c151716 0x16743ad89bf1226 0x2cc207bc2d50b82 0x1dc44b983dd09ce))))) (q (q (q (q (w 0x71c16a87910f26 0x2c7c1b685b4832b 0x234c0e38bbb08fa 0x4045f9419f8b82) (w 0x201c37f86270946 0x14a41e18877052e 0x191c1bf85050a42 0x173c32980ad0c92)) (q (w 0x1e401e87c505aa 0xfc43788830496 0x2f940568052841b 0xfa444185770ca6) (w 0x3cc43685730412 0x158c17282bd01ee 0x21f4438859d0b82 0xf43e2820d00f2))) (q (q (w 0xfc43782d50496 0x21b4594876e80a7 0x158c15e80f701e6 0x21f4438859d0b82) (w 0x1c1c5eb837f00f2 0x92c16a85e50eee 0xfc437803d0f8a 0x293a056c05310f2)) (q (w 0x1db449480ad0c22 0xfc43782d50bca 0x299c2f6862c815b 0x654252826d09ce) (w 0x1dc45c1814f07ba 0x1e3c3c886a315fa 0xb542e0859d0f2a 0x3ce36b86d9038e)))) (q (q (q (w 0x3cc0cf82750c9d 0x1b641548bd706fe 0x2b42e785d10ba6 0x71c58f835f06da) (w 0x21c443e805310f2 0x1e401e87c505aa 0x220c2ce824b0b82 0x1ed401ec03f10de)) (q (w 0xfc43784bf008e 0x248c033844c80a7 0x15c2033c62b020e 0x1cfc37b86a3123e) (w 0x1b6431681610e96 0x2c1444087ab04c6 0x220c1bf8381070a 0x141427284a313d6))) (q (q (w 0x71c29f85550046 0xfc4378a85020e 0x21c443e886d0c56 0x58401d8b9880f3) (w 0x139436986d90cda 0xd7c1858bb4815b 0xff460986fe81e7 0xb24113822517ae)) (q (w 0x34c06f8067015a 0x8c4f587ab0a16 0x139429f84a30aaa 0x18ac0e380f30036) (w 0x21b45428053020e 0x21f4438803f10de 0x14e2cb81f88037 0x220465e803d10a5)))))))) (q (q (q (q (q (q (q (w 0x169445c4067996e 0x19e4ea8066815b 0x19ba07bc47512c5 0x24b43a5861d0c22) (w 0x53e0da84e717ee 0x165c1158b671751 0x21ec1fa86290ac6 0x19b462684270426)) (q (w 0x1a4453980850d76 0x14243d280df01a6 0x2ae430a87ab0a1e 0x21f419f84e7029e) (w 0x17042d7824710e2 0x19c43c81b50882 0x34e01f886f070e 0xa3c137824504d1))) (q (q (w 0xec420283ef042e 0x21c62684270852 0x4cc26c40df8b5e 0x53e03f8bb68267) (w 0x4ce09985351105 0x1f140698807029e 0x34e2d7831f01be 0x2ce41b6850f129d)) (q (w 0x2c2453c8b7d1776 0x1db43b58929137e 0x21ec2b185970c12 0x1704438887d0806) (w 0xb6403388790392 0x37e01f886f070e 0xcfc0be85530fcd 0x1cc3e281f504ca)))) (q (q (q (w 0x201c06f89a7010e 0x17042d780670266 0x113c04a84750882 0x34c24887a505b2) (w 0x212206fc03f10de 0x1db44898c15040a 0x313443d85970c12 0xb6406f800300fe)) (q (w 0x21e406984910f4a 0xc7c01f886f00ce 0x18fa069c5c10b5e 0x1e441cb85f90772) (w 0x1c94380875b0eda 0xec41028c1516ce 0x165c2b185c108ea 0x21bc057887b1106))) (q (q (w 0x2be0338879007e 0x2bc21480331091 0x21ec31488831a02 0x16bc18f83f50806) (w 0x2be03f800301a6 0x2206fc5771091 0x2fbc4c785dd17be 0x109401980df10f6)) (q (w 0x21e4001807f015e 0x179c2d7831f00ce 0x340438540af81a6 0x16bc20184b909aa) (w 0x340444140df8bce 0x10a406286dc829f 0x1eac07983f306ea 0x1f1427b833f012a))))) (q (q (q (q (w 0x136408e80cb01ea 0x101449c826509d2 0x18a40a784d507ea 0x6d41c380df10f6) (w 0x34c0578133100e 0x21e443888270b82 0x16bc01f886f00ce 0x2be5e58882812b)) (q (w 0x21d404ac0951102 0x198c302826a8197 0x13542128d010066 0x19c01f8bc5134e) (w 0x32a2069c07f0b5e 0x42c07882690b4e 0x149c3d28bb91a02 0x2f2c44085c10b2e))) (q (q (w 0x21ec06983ff1106 0x16bc03f895d12e2 0x21e401f886f104e 0x21d4065886d00ce) (w 0x191428b86628197 0x30cc3658333005e 0x257427387c50252 0x32c43a809510da)) (q (w 0x32e0338879007e 0x288c19986451105 0x257437d877f025e 0x21d4065809510da) (w 0xf601e805e812b 0xbba02fc09510a6 0x11c4374095885a 0x19c43c805f007e)))) (q (q (q (w 0x1b641688bd48197 0x62c2ac80f681a7 0x21dc272803f10de 0x214c2d783e900be) (w 0x37e03388790196 0x41c062899d10d9 0x2140a487a501ea 0xfc43781c700b6)) (q (w 0x316033887909ca 0xebc1598b7319d9 0x1d44441880710da 0x139421283f5122e) (w 0x32c42985af07d2 0x21dc251806710f2 0x2b2078c91f00be 0x165c2fa887b0b9e))) (q (q (w 0x2a1c24082d90b82 0x3c404280c50f4a 0x1d1438386a30ee2 0x21e406f874b0e7e) (w 0x7e401f886f00ce 0x32c429805f10ee 0x2bc42940c590fa 0x21d406288810196)) (q (w 0x198c3218a26818b 0x6a056c0ad0472 0x21dc033887900f2 0x257203cc88100be) (w 0x21ea056c31f015a 0x2bf403c80ad166e 0x22040628067007e 0x1e6065885310ea)))))) (q (q (q (q (q (w 0x34a029c87d00a5 0x21b4542801b070a 0x234c029887b015a 0x32c42988750b82) (w 0x1d0c0cd878f0e06 0x21f443881c71102 0x21bc02f887700f2 0x2bc0338879007e)) (q (w 0x6c02388528037 0x19c43c803f10de 0x33340a9401b80be 0xfd45d940479576) (w 0x11c06787bf14d6 0x18ac2d784a309c2 0xa3c017821680a7 0x1efc0b6826904ce))) (q (q (w 0x12043d240798b5e 0x22c40d081d313da 0x201c03c89f31576 0x21ec056886d1606) (w 0x313c44085c10b2e 0x138401f886f1106 0x1f14251806710f2 0x17c43b81f90036)) (q (w 0xf4429808710fa 0x6e00d87c510ea 0x28943a0861b1205 0x152a01ec50d19fa) (w 0xa1a01fc36f045e 0x196c1bb805f8192 0xfe0e0803e80cf 0x31b2056c403194d)))) (q (q (q (w 0x1b3413940af886e 0x1222062c21b0dee 0x168414940cb8a4a 0x5fc00d40d3892e) (w 0x212402c842481bf 0x14f410283e904ce 0x16bc00d8369134a 0x37c2cb885f010e)) (q (w 0x3c618f85770ac6 0x1e5455d870713e1 0x217c043863f00f2 0x194c1b4862111b2) (w 0x236c2d1862f0036 0x3c647185c101e2 0x27cc31f80a70fe5 0xe1c46c881300f2))) (q (q (w 0xc1447180f118f2 0x6c1b48087066e 0x27e400d40a78b82 0x261430d8a1081e3) (w 0x152c3a0896706e6 0x23fc28188d681e7 0x42e1ce87cc81ef 0x197c31785ab01ee)) (q (w 0x176c18d413391aa 0x1fc460483730baa 0x21d415383050416 0x4cc44580f708f2) (w 0x18bc46785ab10ba 0x235441c865f009a 0x17840f0837c8267 0xd2423786b71376))))) (q (q (q (q (w 0xdfc07a89270c96 0x88433d81d7064e 0x225c1828ca10c52 0x21a4085801b11e6) (w 0x18bc4ae85950b46 0x4ce09985030caa 0x263c1e6816d04d1 0x16bc281807902ae)) (q (w 0x3de09980f6829f 0xf52099c0710d15 0x2d1440e417d8232 0x106a0c5c0f50202) (w 0x12fc3ed830509c6 0x30945f38a28832b 0x300a0cdc4fb09f2 0x65444b839d15ce))) (q (q (w 0x3dc47f869d0336 0x2da433089fb0036 0x29d447f419591aa 0x65646a819511c2) (w 0x14420cdc52b015d 0x67e1828a4b0bb6 0x20740ebc5350d65 0x18a411082851726)) (q (w 0x225a0fac33b060a 0x15dc43481f5180a 0x2b9c47941f991fe 0x2a9a0fcc95d03f2) (w 0x189c1cd839d0d26 0x62c4798a2101c2 0x139431785a30d56 0x29320c5c1f911c2)))) (q (q (q (w 0x225c18280e10946 0x139443485fd0316 0x25743ed81f911c2 0x23540ca854111d6) (w 0x25720c5c01b01ee 0x38433c41958cbe 0x16dc0c389d883f3 0x2ad41b883270996)) (q (w 0xc1407481070c56 0x19f435186f70946 0x28cc390891f0e56 0x884234418781c2) (w 0x83637286368413 0x2264109c0e1033d 0x246c1b889b2842f 0x1a6c34c89a91242))) (q (q (w 0xe341c584a707da 0x18544f58a9119c6 0x38418281af01fe 0x876281818a8437) (w 0x67c467880111ad 0x105c3f8422581c2 0x17f4112888b1436 0x20e432f809710ba)) (q (w 0x139c0c5801b043a 0x89628187ce843b 0x265431a80c50c49 0xc9c18181110492) (w 0x19ec28985cd01ce 0x158c2cc8363033e 0xc14251820b0442 0xe7456f422b8c56))))))) (q (q (q (q (q (q (w 0x286c4cd822f8cb2 0xd6441e42458cbe 0x3dc10e82248497 0x13c62e421d8316) (w 0x13e24b89cb0136 0x21ac47184e3073d 0x141419d804f1002 0x125c2b084511656)) (q (w 0x85c47a409b8b52 0x26c201852110d6 0x125c595856108a2 0x26e2d4833b063e) (w 0x2004070819f11c9 0x197c04d88ed10c2 0x217204dc1950676 0x2004467819f18b2))) (q (q (w 0x26c46688d701c2 0x62c10e82250676 0x8ba04dc0f70036 0x222c50d899b139e) (w 0x85e32f883911ae 0x6541ce88a90489 0x14840278450832b 0x125c59580d30ac2)) (q (w 0x197c0ca888f1056 0x2b3c476404f8b52 0x62c04d8217009e 0x82c524404f843a) (w 0x246204dc85d0bfa 0x140417f82550186 0xb344d489671526 0x2e441f6869b0d3e)))) (q (q (q (w 0x3842738b270b1e 0x1fc452887ad104a 0x139c0fc841706b2 0x30e10588d1115e) (w 0x1a8412a87590281 0x34e37386e91526 0x7c43f888250136 0x82c2fe81a103d2)) (q (w 0x30c466409b90ba 0x3840cf888b0136 0x13431788cf0b2a 0x17f442e865f0342) (w 0x25e07b804f012e 0x17f442f818710a9 0x128c27183208137 0x62e2c583e28187))) (q (q (w 0x140c04b41958342 0x217c271809a812f 0x188c4bd4217876e 0x3846718a0d0d36) (w 0x8ae650822a843b 0x892117cc050f8d 0x6c04bc0f7012e 0x1edc0ec881c844b)) (q (w 0x17f4190858f0202 0x1cac351898710d2 0x3842518a3311fe 0x1f6c02784e50342) (w 0x76600d80f7044a 0x207406c81010185 0x7a40ee88690ffa 0x6840ec88eb16d2))))) (q (q (q (q (w 0x8943ed88d5009e 0x34a061c01b01ee 0x165406c8a4900c6 0x7c431787fd0f6e) (w 0x34e0d0866103d2 0x76631784f509b1 0x3d410e41dd8796 0x34c47581dd03e3)) (q (w 0x68443485fd0416 0x34c4c388fe81a7 0x1f6c02780c311c2 0x30e00d80f7044a) (w 0x225a069c54112b9 0x1f6c00d80c3032a 0x13e112804f01ee 0xc1419d86290411))) (q (q (w 0x23cc0fa88fe832b 0x21a402788e118c6 0x6c061889701a6 0x3dc11288d50fb6) (w 0x30e29584d8809f 0xf52069c5c50999 0x14bc1ed8025013a 0x4bc1ea409d8252)) (q (w 0x38400d4137826e 0x197c32a85e283bb 0x24cc4a58be283eb 0x8764fc87c68413) (w 0x9162a2877b0e81 0x28ca126c9f90fb5 0x1ffa129c4e501c2 0x138c0f942578de2)))) (q (q (q (w 0x190c31742658fca 0x25bc2c6846b039a 0x73611c85a50662 0x9be0e68a9f0991) (w 0x2fbc26a86410cc5 0x9bc2d2840312ba 0x2702139c1cd111e 0x261441d81a109de)) (q (w 0x25fc4b9807902ae 0x1f1c3c78793010e 0x170400d89f9106e 0x9cc44684a309c2) (w 0x9bc4478885112e 0x9be0e6888b039a 0x2262139c4e314ad 0x222c0e6826f18f2))) (q (q (w 0x102448e41cd839a 0x9d624a856084df 0x221413dc4470035 0x17f433f428590aa) (w 0x215400d8c8904a6 0x223c631888d027e 0xa142e0888b0132 0x225c0e688550b3a)) (q (w 0x78458789d6850b 0x33c5fe8c470caa 0x82c2238749110a 0x222c2d1862f0036) (w 0x1704251859d09c2 0x221404c888a850f 0xa1c447801b088e 0x1f1c44b81cd10aa)))))) (q (q (q (q (q (w 0x318c4454285850a 0xa160e68285111a 0xa1e0948b1710d5 0x111c43586531821) (w 0x2c3c42e4289839a 0xa26144801a851f 0x73444f810b11ad 0x1532149c2850512)) (q (w 0xa5e58787170f06 0x8fc1b98c410fd6 0x26442b801b0c42 0x2d8c14282930b46) (w 0xa244a08289039a 0x100c53a898e847f 0x21742d1827310be 0x29fc00a4289888e))) (q (q (w 0x12642018389178a 0x7a406442938b46 0xaa644f87ad0cc2 0x10a402d881b0461) (w 0x167407083c707d2 0xa4c45084e30416 0x26445387a90932 0x1b1c44a82a90b46)) (q (w 0x82c33f884b0d36 0xa1409d85770b3a 0x8c607081cd16c6 0xaa642b809910b9) (w 0x170414483610462 0xaa2118c23f039a 0xa245b182310c42 0x19a118c23f039a)))) (q (q (q (w 0x215c435806783d2 0x8c400d42898276 0xaa622387ea8463 0x1b94159c8c50c79) (w 0x17042ce820b1492 0x217215ec37310ae 0xafe5b180991066 0x21745ae829310bd)) (q (w 0x2d8c20b87a109c6 0xafc15e84470372 0x2643f8429396c6 0x77414987e50552) (w 0x73411f82310036 0x194c47f41dd850a 0xc7211fcae70463 0x8fc46a429388e6))) (q (q (w 0x13c45541dd83ba 0x6c47589f9047f 0x116447f42bf83ba 0x312c4448740858f) (w 0xb36286836909c2 0x22ac0c682c7103a 0x23ac15f87db009e 0xa140ee801b10d2)) (q (w 0x2b94126418d839a 0x6c47588d50806 0x634470828503ba 0x2b2a0c6c04f1156) (w 0x111c44f42bf8b46 0x83430d8748858f 0x139c07085c105a3 0xb6610582d38b3a))))) (q (q (q (q (w 0x13543178641057d 0xb962d1840317de 0xa12177c1cd10ba 0xb943e742f190ce) (w 0xa14178812905f3 0x17f410581f08617 0x6c177830b039a 0x6bc40841f185e2)) (q (w 0xbc409a82e503e2 0x3220f8c30b050a 0x1eb43f881e513ea 0x170431086c906e6) (w 0x17f413d820b113e 0x63414281cd0276 0x195402f42ef991e 0x1d2460481e111ae))) (q (q (w 0x4ec25184e10b82 0xb1c10588cb0f9e 0x111c450405f991e 0x46c03a8014858f) (w 0xbc60a8815712f2 0x6340f882ef00bd 0xb1a02fc1cd050a 0x17c2d188e3180e)) (q (w 0x301a177c18d03e2 0x78451c430b8b46 0xc2e18587dd0ffe 0x5b43c184751789) (w 0x190c19883330bde 0x22b43178bef0b9e 0x384072830b0f92 0x13845b387490eda)))) (q (q (q (w 0x82c2ce85a30946 0x17c2e0844705de 0x1e8a02fc285031a 0x19542ac8805126e) (w 0xd6443587410746 0x7e4531896714d2 0x1384028825301c2 0x168c35a898e82db)) (q (w 0x215c495880485df 0x2c4c177865508b2 0x5b43e1862f17de 0x1704270885d0b46) (w 0x73409d805f10be 0x6c0f8818d050a 0x228c08588ec80bf 0x7c600d8861088e))) (q (q (w 0xace1b982b31491 0x1fd40f283c10191 0x1b1c44a87b10566 0x324c2fe884b0dca) (w 0x170445181f10fa6 0x82c2ce813b088e 0x63414288610036 0x17e0e681dd00be)) (q (w 0x6364c6865111d9 0x73604181d314a9 0x77602f880111d9 0x220f8c75f00bd) (w 0x19e2142c4fb09f2 0x2b3c46b42ef86d2 0x7760f881dc8617 0x22620f8c3690035))))))))) (q (q (q (q (q (q (q (q (w 0x17a1a4c05f1002 0x27e4456435f8ea6 0xdd62f3822486db 0xd240ee812910cd) (w 0xde653187c286ef 0x22b400d89f903b9 0x17c1af865f0ca2 0xe260908abe86fb)) (q (w 0x19e4150881f019e 0xda41a1820b059a 0x275a150c4a30036 0x21ac11c8969004e) (w 0x2fbc47186010542 0xd241be87dd06ee 0x22b40ee816f0b3e 0x17c1af865f0ca2))) (q (q (w 0x27e44ba818680bf 0x13220eec7dd063e 0x7443df42398cc2 0x1f740f180871576) (w 0x128c45e87ff14ae 0xcdc46b83050b4a 0x197402f8239115a 0x263c11a8cf08543)) (q (w 0xa8427187dd010e 0x18bc46b85a50cba 0x22f43ff42a18b4a 0x22b434981cb066e) (w 0x1e40a780471576 0x13840ee895d010e 0xc1446b82a111da 0x128c02f862b0036)))) (q (q (q (w 0x295c456404791c6 0x1ee424c855f0cc2 0x62c0a381a100c6 0x23b428288d70b16) (w 0x41c07081dd073e 0x6c47187dd09c6 0xc7c023886b1622 0xe4402f414f80be)) (q (w 0x128c27084b68317 0x22b43af876683bb 0x26d40ee88ed15ee 0x238c2d1818b0dd2) (w 0x11c4358b110036 0x62e46b805f063e 0x207c0ff80f51565 0x1dec2e186ef0e5e))) (q (q (w 0x7fe270830506d2 0x2d9c07a83f5156d 0x13c623898f0b3a 0x15dc0ff88ad009a) (w 0xc7c58884a30c56 0x168c07380d700be 0x303427088d70416 0x238c0a7818b019e)) (q (w 0x7fe00d804710d6 0x17c182824910d5 0x207c0f187968493 0x924370892104b6) (w 0x168c57b88ad06d2 0x21ac588801b11c6 0x23b446b805f063e 0x62c0678c0d03fe))))) (q (q (q (q (w 0xdb2023c047029e 0x6c15f85e7012e 0xe3a04bc04711ae 0xe9c3cf82e5053a) (w 0xc7c04b87dd010e 0x11c46b85a300be 0x207c07f8140812f 0x1ba426b81c30d42)) (q (w 0x246c07087190f72 0x1f7402d8073010a 0x2f14213833706d2 0x8e45fd88ad194e) (w 0x6c04b88ed0a46 0x235c20185a300be 0x17c18f8c63008e 0x15d2023c04711ae))) (q (q (w 0x1ce1058a4b1872 0x25e2e083731741 0x53e02f833b0035 0x139402f81870035) (w 0x58402e418b829e 0x2d941e282830db2 0x1a844b986ff062a 0x1bd449089a91252)) (q (w 0x3440e384e50dde 0x93a02ec36901ba 0x1a6c34c8929123e 0x1b0c01d80450292) (w 0xe141c0805d064e 0xc7c358836904c2 0x71c27281070c56 0x15dc06e80d1060a)))) (q (q (q (w 0x62c0a7805f048e 0x26a41b480e8808b 0x41c0228c270d36 0x1160c584e500be) (w 0x132202ec1590831 0x200446a40dd8caa 0x5f40a8414992ba 0x72c06789791402)) (q (w 0xcdc1b4841b0cf2 0x207402f801b060a 0x194445587db1606 0x12fc27084a30292) (w 0x19c20a4c0dd00be 0xd9413181130042 0xc9c1868315062e 0x1ac437b867d142e))) (q (q (w 0x18ac19b8305063e 0x37606e80468043 0x5da0a7caf711b1 0x19f43bc831b0aca) (w 0xdcc31d87950f12 0x2004023416181ca 0x18bc3af823082ef 0x5dc475417d8b4a)) (q (w 0x6845da417d82fa 0x205455d8111070e 0x62e3fa8b511696 0xc1419b836903e6) (w 0x1704466801b0f3e 0x128c02f862b0fa6 0x7ce08c80148387 0x37446c81c31145)))))) (q (q (q (q (q (w 0x15b40c541c382fa 0xc1419b83690b82 0x70c5f4801b0f3e 0x1f4c46c88a30c56) (w 0x5f60be80dd00be 0x314a0c5c3871769 0x5f60be80470b4a 0x200447080a71195)) (q (w 0x29e02f88a1008e 0x32ac50081f302a1 0x70e3f888110396 0x2aec0d08aed1381) (w 0x19e406785c10386 0xcdc1b48b031586 0x70e27084a3060a 0x1fac3d4848101e5))) (q (q (w 0x684405898903a6 0x1e402981570a1a 0x70c44f85c1010e 0x14fc02f86630292) (w 0x13842d2862f0036 0x5dc0be80dd014e 0x1e63e0840a80a7 0x12c053c5690969)) (q (w 0x19f42db897f062a 0x20fc3ca87890f1e 0xcdc1b480470292 0x128c02f862b060a) (w 0x10408b404b8036 0x25fc0538314822f 0x20dc3ca878f0cfa 0x12a053c3690b82)))) (q (q (q (w 0x3743e4853f172a 0x12e0be80530fa2 0xc8a029ca750f9d 0x6d41828325022e) (w 0xcdc38386f7077e 0x6841b48ad281bb 0xb04102802f02ae 0xf5403d802704ce)) (q (w 0x135426c8235023a 0x11c4008be10c82 0x18bc02f8337060a 0x1b2013c5a50476) (w 0x1b635a84130b12 0x200400d802705f1 0x1f4a08bc04b008e 0x9c400811700a6))) (q (q (w 0x9e025801b008e 0x1f4c3e7804d05c9 0x12c01387c90472 0x17fc056889e80a7) (w 0x14c5f7862f009a 0x14e01385a50096 0x2994056c06d0e15 0x18bc5f7805305ca)) (q (w 0x12c2d284b9004e 0x194c15f889e80a7 0x9c31788a30ebe 0x9e02580530b4a) (w 0x13432a82bf1199 0x18bc02980270472 0x2332013c5a50096 0x17c18f8c6315ee))))) (q (q (q (q (w 0x318c466404b804e 0x9da029c05f063e 0x1984023852115d6 0x12e013804b00a6) (w 0x2332029c655008d 0x45e029862f0b46 0x118c28f82ff195d 0x1d5c37b867d018a)) (q (w 0xc7c358878500e6 0x18ac10583050b82 0x33a4059856080e7 0xa9c58c813d0112) (w 0x55c0238cf71052 0x33c6048c3d12f2 0x7bc2f3813b063e 0x22604c805f0cc2))) (q (q (w 0x33dc1e98c971021 0x1fc431e804706b2 0x1c942b7861919d6 0x1b9442586e70dde) (w 0x82c46580891496 0x179c09d85c116c6 0xc1431785950132 0x7bc02f86610036)) (q (w 0x2643e7809910ba 0x13c01381170096 0x2263af87d28097 0x224059c27b0fb5) (w 0x12c01387c30f92 0x3163af88aa8113 0x207208bc6530eb9 0x192c2948805088e)))) (q (q (q (w 0x200408b83870036 0x4f61bf805f0ca6 0x20040a4c27b11d5 0x4f40bec8a310c2) (w 0x4f6013804b008e 0x11c013804b02f9 0x7b458e83ba82fb 0x11842c941c38342)) (q (w 0x29d446a41d38bba 0x1220f6c62b11c2 0x6f43b987b703b6 0x159c28c87fd11c2) (w 0x157c22581d31452 0x194c02f8027063e 0x3d4044817d1002 0x14a43b988e08093))) (q (q (w 0x126446a41bd8a42 0x157c02483bb163a 0x285c1928219037a 0x248438081c303da) (w 0xc7c64d86e11352 0x194c1b4830516c6 0x4f401380471002 0x126044817d00be)) (q (w 0x9c024817710d1 0xa1423840498036 0xa6c245855d0e1a 0x217c06785210b5a) (w 0x68433e81a5062e 0x28dc3ca8b5d0592 0xc7c3588aab0412 0x21941b4830516c6))))))) (q (q (q (q (q (q (w 0x10406041a58b82 0xc9418a83170592 0x19f41de8539142e 0xc7c35887070dee) (w 0x18cc36f8369060a 0x21942e081a50c22 0x194c00d8b630aee 0x6c1b4862100be)) (q (w 0x2d8c09e8049008e 0x106044817d004e 0x12c020811702f9 0x10e40c04041808e) (w 0x1b1c01c83ed01ae 0x1cc3a4837106c2 0x1704105862116ce 0x18ac18f86b10b3a))) (q (q (w 0x29ba024c4a309c2 0x12e18f86b106e2 0x22ac453804910ad 0x9c65088a10082) (w 0x318a044c01b00be 0x9c060c05f063e 0x2260bb8089113e 0x14ca08bc5c9008d)) (q (w 0x2a2c2fc413d8246 0x784153872d0582 0xd641b9876d0fe2 0x294c10586211646) (w 0xc7c631813b10ba 0x165402f8ca1009e 0x11c32a801b0c5e 0x5f60208027009a)))) (q (q (q (w 0x1220d2c62b1985 0x10402f88751942 0x9c42e88d1009e 0x18ba0bec17d1196) (w 0x2240be85a300a6 0x35c073804a80a7 0x30402487d08097 0x1f5c02f801b1972)) (q (w 0x13c3e780270f86 0x12602080530f92 0x9c024827b0f85 0x14c0bb87da80a7) (w 0x226270841a80a7 0x6c182820b12ed 0x167c08b804082fb 0x45c13d88e0822f))) (q (q (w 0x45e024802710be 0x1c0406788bb0955 0x13840e5877b148a 0x21a4044820b1936) (w 0xda46508305030a 0x33c29384aa837b 0x105c33c80a7121e 0x170422384a309c2)) (q (w 0xc146508369037a 0x104013805f0036 0x61408b80530092 0x29e5048be280a7) (w 0x1dcc1c381b50ccd 0x6f6315831f103a 0xe1c0da81111769 0xda40de8447100a))))) (q (q (q (q (w 0x6c31583051942 0x104024811700a6 0x142029c05f004e 0x5dc0294117867a) (w 0x207413d880480a7 0x11a0bbc049004e 0x14e0bb80531342 0x9c02980b30f85)) (q (w 0x26ac38040538092 0x6d41c38369077e 0x17c01381170036 0x2ce020804900a6) (w 0x6d4059817d10d1 0x9c08b8053070e 0x2004024804100be 0x10742124027808e))) (q (q (w 0x324442b4041880e 0x14e007860c8093 0x2ce27d8ce909f2 0x9d2029c01300a5) (w 0x122c029411783ce 0x45e0f3811715b6 0x26b20bbc6cf0f6d 0x24920bec2110706)) (q (w 0x9cc45141bd8676 0xdb401341c391b2 0x27e445041d38036 0x70c00d8027008a) (w 0x2f1a022c01b004e 0x7b62d18ce50bfe 0x7d42648c6b0481 0x164415c805f063e)))) (q (q (q (w 0x1020f9cce50b46 0x1282020c00307e6 0x1194042862f03da 0x1041208ce5178e) (w 0x7b62d1805f063e 0x25f426a852d0271 0x2f040028009008a 0x11940f9824103da)) (q (w 0x17c18f8ce5178e 0x168c0208027027e 0x128c27183aa8083 0xc145f788d9020e) (w 0x9c02f801b0676 0xa9401d85ba8273 0x19f439a81471496 0xd8439b86f70d46))) (q (q (w 0x9c42668a9906e2 0x41c07084a309c6 0xc1446c88e70c56 0x27e40c3403b8676) (w 0x132432a806c830f 0xcec272818680db 0xfd4201803b03db 0x15dc02f80270036)) (q (w 0x7fe2ce82d083eb 0x1704036809b032e 0x139c450804f0bce 0xec0fa80e113f2) (w 0xfd420084030272 0xcec18f85770082 0x168c013805f0036 0x10632080468077)))))) (q (q (q (q (q (w 0x179c5f786550159 0x10b42d1804f0992 0x4b4217406d8076 0x80c03f88010a76) (w 0x100c62682e509aa 0x1e7c02286bf12fa 0x1b401d8431085a 0x1140e1801a808b)) (q (w 0x7d40f9406d804e 0x10b446c806d025b 0x1352022c0450076 0x100c5c2862f0082) (w 0x70a020c5a3008a 0x9c02f831f18c6 0x4b2022c0410036 0x236401dc03b085a))) (q (q (w 0x17c18f804518c6 0xb4c42f40458082 0x17c19d803b032e 0x13c020801b004e) (w 0xee02080c1008a 0x9c00d89f90089 0x215c16c88aa80db 0xec0e9880100da)) (q (w 0x6c19d8041008a 0x6f201dc02700be 0x1a740d0866507ca 0x11c3298829053e) (w 0x41c31580e10bce 0xc1425188bd0fd6 0x17c19d84e30076 0x2284062801b004e)))) (q (q (q (w 0x9cc47040418076 0x6c01380471002 0x6c1398026808b 0x1ebc0ed804680db) (w 0x1c043c682011026 0x114036891b1352 0x6c19d804106d2 0x10601d802700be)) (q (w 0x12e413b8c590e15 0xc7c020840318c6 0x10601d85a300be 0x102022c6e50565) (w 0x276a01dc03b0132 0x6400086a706a2 0x5cc07f80f90206 0x1ab40a5814502ea))) (q (q (w 0x9e41b986e90d42 0xcec182831f0d62 0x6ec00d80d900be 0x10601384e7004e) (w 0x33aa04cc9811021 0x1484400858514a6 0x248401d80470ca6 0xcec18282790dc2)) (q (w 0x306013805f0036 0x30407a80ff0131 0x10401d88cb119a 0x2b2020c02700be) (w 0x31cc42840998972 0x27e444f40ad89ce 0x30601d801b004e 0x19f43928795014d))))) (q (q (q (q (w 0x29e1b483150dce 0x2174070820b03fd 0xcec02785c109ce 0xec013805f0036) (w 0x2fbc32a8098818b 0x3142d284c9009a 0x163c4828558809b 0x13602680c08133)) (q (w 0x1eb421a80b3022d 0x82c42586c7112a 0x179c42e8c8f14a6 0x1fc402786610472) (w 0x17c00d833b119a 0x6c070803b004e 0xec3f840c1804e 0x227c1b48a04818b))) (q (q (w 0x192c2ae837f0342 0x148413788010166 0x6c18280470ca6 0x31401d802700be) (w 0xec46640478182 0x106020804d008e 0x232a023c84b1959 0x3a2020c03b0082)) (q (w 0x102026c63912a2 0x17c00d833b030e 0x1394013803b119a 0x2a0407440c1919a) (w 0x182062c33b028a 0xd0402f40618676 0x17e020803b004e 0x227a036c06d0081)))) (q (q (q (w 0x17c42e806d0472 0xec01380c10076 0x2e3c05940278082 0x255a01dc6530d3a) (w 0x10662985af11a2 0x17e26a8c990af9 0x17a036c3370ccd 0x10446580b38a42)) (q (w 0x314c2d78653004e 0x10b42328ac08083 0x3060578c6d0c8e 0x6a074c04111ad) (w 0x45e45685c1106e 0x1f743dc83450401 0xfa42148087010a 0x17042a7801b1642))) (q (q (w 0x23d4456895d06de 0x2bf45b485af004e 0x45c3ca878f0e0e 0x23fc02080e916d2) (w 0x45e02087ff0082 0x2ffa096c04111fd 0x80459087b907d2 0x1e543c7870715fa)) (q (w 0x17041a281398c7e 0x25742a788f50036 0x16bc020812d004e 0x21c0e880b0830f) (w 0x25742a785510fba 0x10407485af030e 0x227a058c1f1022e 0x22b20c3c88b199e)))))))) (q (q (q (q (q (w 0x2c40c381bd96d2 0x2c608b813b0082 0x1f7208bc0410379 0x19f448d831719e6) (w 0xda41828ad50f2a 0x10408b801b066e 0x10446b80b1025a 0xbc34040b198b2)) (q (w 0x9c04e852f1092 0x21c0638abb0b5e 0x158c2cb853c805f 0x10a41f4801b022f) (w 0x9c47a85af0aae 0x23fc0438b69115a 0x33b2096c95d18b2 0x15c3df40318062))) (q (q (w 0x31c1ed85af0e32 0x15e0968abb010e 0xbc02b80030061 0x3164043812d1576) (w 0x104013895f0fba 0xbe07485af0162 0x4e2018c5c115f1 0x1c0410087b90932)) (q (w 0x17041b483450062 0x22b462c801b11fe 0x16bc020802711ea 0x10601780e916d2) (w 0x282a02bc3450035 0x138425a40b18582 0x78c01d412d8946 0x9c2d8862e8273)))) (q (q (q (w 0x20140d688568277 0x6f601380b2830f 0x6420e1cbf112a5 0x74e1b980e506fe) (w 0x7f40f787e50d6e 0x217c10b87c30272 0x2014330837500a2 0xc7c42e801b0386)) (q (w 0x2d3c2908c6c8273 0xa2413287c28387 0x4e425188550216 0x14400d81c310be) (w 0x21742e08027076e 0x21ac1ba88690cc2 0x26c0eb886a8273 0x2b8a04dc3b7063e))) (q (q (w 0x26c42a839b02ce 0x208c02881f906b2 0x1f94402801b0f46 0x21840dd81af038a) (w 0xb8c153409b8272 0x6cc43587a30caa 0x2af43868119100a 0x105c3f28c471046)) (q (w 0xd6433c80cf12f2 0x14409c88610036 0x59e04d81a10f86 0x55c0b3807d10b9) (w 0x6841ac8679019e 0x14404d87c30036 0x70e0d0828e82cf 0x3ac00a813310b9))))) (q (q (q (w 0x70c0d080bb02a2 0x21a400d84170fca 0x26c3e1805106ea 0x70e32a872c8137) (w 0x6cc3d181db90d6 0x6840b3809b100a 0x26e09c88611046 0x6a0b3c82303b5)) (q (w 0x76e1ac805103f2 0x4ec0418c290035 0x76c3e1886b0caa 0xdd4028816706b2) (w 0xc41b08a5a82cf 0x170448586e31776 0x195431785950036 0x9c431805110b2))) (q (w 0x1d04494874b0cfa 0x26c2a587450ee2 0xdd4434813910c2 0x59c3d1848110d6) (w 0x4e4430837510d2 0x2cf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,10470203527),(7,119860593524871),(9,119860593524883),(10,80273342496881),(13,52),(16,1072088113765385341526052610086),(17,19608263113434276790551551802494681116),(18,87971199107205),(19,231),(20,548888),(22,9408911456361258516642),(23,15100878872),(24,27985322044),(28,69122249362666984037601406715074740231),(29,9408920465210988560541),(30,2393564520198096554077485457997855),(31,517287690242252261502970989846579351322653),(32,1843369),(33,108203214755541699262603271),(34,267426482623226166565629272084),(35,18777536198207586173545302207884328977),(36,864783497901350952),(37,32038784970291785010307093),(38,36876222265212328860655636),(39,1581168),(40,11274756136),(41,131956026753228),(42,1085491217536589974),(43,4362543129),(46,348491516926366447448535961332828187566130),(47,9445881510103007027400),(48,7379089472891528749081),(51,77077876451004021784985757),(52,716156463324733575),(54,35665710034614559919308822),(57,2292174759936248608249066692190249),(60,2150175607069896720337866548486150),(68,4868308190365454517045042256191538),(70,47189743978921096183509524786616369169),(71,4665503909531882011917083531722886),(72,15089778950056423038980),(74,15034196175),(75,114861087454134188852412445),(76,279803768576500777978368786449),(77,869287092965146657),(78,8855405539813670256793),(79,7261870192367526728186649626689543),(83,32644834345127084965642276),(84,515045321926098099812703469702),(86,29319402856925724011577364),(87,9445881515601102094555),(88,905316444841123889),(89,9445881510103208353992),(91,208920095178859),(92,3984933620768070434836),(93,6198822165229935296552),(95,33234270017183118007939101907753426981),(96,77380661375804228559945884),(97,140202431144086),(98,217895582830901704302031716372),(99,87971199082632),(100,77378373722796522057474193),(101,9445881516150522241184),(105,65969876167091347913620484526631739396),(106,124824616379946375282081811),(109,292764765124894752),(110,589388667587609923115991503005209543770133),(111,62129319632937),(116,15101132969),(119,10470228117),(120,6510092313),(121,3579064711050883760157),(123,12953264240),(126,14352044306644888551455),(133,1148524020133855385),(138,3246996287880144789533),(139,508963387305631797),(143,886400735609443500039457857577),(150,186923486994500),(153,905311496703254663),(155,1080982120351064196),(156,123708011511848),(157,140753596121256),(158,968387732626989209),(161,17248559200),(164,1080987062314213417),(167,1044952774246924374),(172,77380661164101506740494489),(176,36876591416281428572651549),(178,8191345248066774179987),(179,869287097797378088),(181,986374640124461203),(182,3407845940142348432162397148741657),(183,139654150758489),(187,8855337954478413062225),(188,4169432588900238794781),(190,257518127048400043764906885125),(191,508963386433118249),(192,402913099889340863134405753897575757430788),(193,8117414155484079988869),(195,7084306415905969283097),(197,2393485283571957786742675072081942),(198,132506185179232),(199,262463237744553761983627837444),(200,215420307399721715249061290004),(201,34156176199688194714189870),(202,3800277006303482814486),(203,963862685005815845),(205,9445881515601102069975),(207,3800281511003427250196),(209,77077507502626044510847176),(210,12618009843965538787359),(216,8264852992934283845665),(222,1153061707440644296),(225,9408708775684919787665),(230,905324141086974097),(232,72542965664299679036416136),(233,57729417872299187813736477),(235,140202162528415),(236,9445701345774329462934),(238,186923486994452),(246,436896996302168089),(251,896316942033502340),(252,396349756315967513),(253,1040449724912705683),(254,1153045213155106961),(256,96718234826097957221376017),(262,36876222463371262220861460),(265,3800281511003427250201),(269,17614360272526277862646854836791009305),(270,6715299443304313569333),(273,732891939128536606404528775175),(274,16174817392),(276,255042247670922653255986462727),(277,415979893534528687579047829545),(278,10846928735012546469897),(279,633902377621486694361893093400),(286,5172608729671458909241187981582493),(287,16107044928),(289,1035923583082487942),(290,240188780625021920856441651232),(293,851228711641710612),(294,8855121764103106338869),(296,732877430173990796885817081864),(297,1531277205458821145),(299,76772545366580796781404192),(301,11437373174605322559519),(302,240188780625044441053803184160),(303,111225344855152483302383633),(305,14905446628856175190060),(310,32038858770779428822024222),(313,47833118318617),(316,11363446580124630360089),(317,7583834153),(318,1157565306396663958),(319,102266259734690),(323,8302003207705772367912),(326,8265109703064537825376),(329,26599393567796697734873108),(331,4564039870752610138754081379893312),(332,34155733495850321685422111),(337,13208400238713585934383),(339,77380661164105355031191705),(340,7084252347972301692956),(341,9408924968810615922841),(342,1035927981732978822),(343,105016045478050),(344,12987016787981636984849),(345,940867074691193601961245253657),(347,9445602261084432236694),(349,122060220391571),(350,3894638625908836448755665497956372),(353,14905446628855839596585),(355,7896071216804321992745),(358,29319661151888348610371615),(359,17281748935912820717339922856696512520),(364,4169401040612096286745),(365,11806425149669892136977),(367,25502113852),(368,140202833797303),(371,5192928280801425499380662037373073),(373,140752924778598),(375,396352505095036948),(376,6752228991040647995505),(377,1531272257320755225),(379,9408875411620918272162),(381,118209782268051),(382,1603343596663513129),(384,1049465171444154505),(385,11400551738554248929284),(387,11363464597822077575188),(389,17047625953),(392,1153027620230111281),(400,217902231849068565272125947924),(404,767558491468895913001538101270),(405,139648446144533),(421,108202661146027513818218537),(423,1153061707037786271),(426,544751652698575308123723169932),(427,140200686051494),(429,487304788603388880635069062198890726785062),(430,3568273057008844520987282489614879135558271005),(433,486445388296265769),(434,11363487114170745634861),(437,8560302670631463428232),(442,1974465),(444,864783497633136680),(445,93696104730990772742447142),(452,824246153520554132),(457,869299743725289634),(458,869299742987010207),(463,232759326963668714167600488473),(465,531478088182390809),(466,824253300681728153),(468,7895909108658213396501),(472,70126184008296385312227464),(473,32702415023542671729326757736682564768141433520132),(474,123709487833241),(490,131951194325124),(492,187473980727325),(496,1012738318761402366118972284932),(504,28317776302989068784110057676141660974287203385348),(507,13208377720715449393231),(510,3763487110841554223108),(517,119687567288493311217205314),(519,1035941177416278150),(520,1035945575865442438),(522,1080969473349263401),(523,48382270152733),(524,7379400239407960596530),(533,15053020595190753755202),(535,923326993851793540),(537,11806208971938969395217),(541,824242854582845526),(543,11437445230550093045801),(547,62126769479721),(548,72241878047169870420320452),(549,1153045214564819104),(553,120410952949913),(555,262474421489161483201370275844),(556,140200014766233),(557,108203214755541699263078479),(559,14610298723676822274079),(579,1085487370991116421),(582,8855450585157538005193),(583,12986944721041146249247),(591,11363487112520672714772),(596,436899197472735252),(606,19647332235249081842401300),(611,8194885795656482901274490455908384),(616,9371981876736066756649),(622,9408852905719019782279),(623,7261894955399589720454443146010656),(630,2089249140121645640189681982504982),(633,693273021577825671729526317081),(639,436900846740176916),(649,31435871618513509623963689),(650,13134590744420275560516),(657,1040455223679312073),(659,34156139369260888915189777),(663,968384431541919879),(670,4169432588900238893109),(676,886400735277397600360252645383),(684,12987016787981636935697),(685,292183169190859650092543246358),(694,3984789484686924988445),(701,15099961385),(705,1035946125218201747),(707,574473699359156085214063673476),(730,279808000370424893023302664236),(734,5866771764703707406471),(738,14647106643980540108804),(752,1080995317645164718),(763,111225344837137533896097839),(771,2393557092557860778723448497274888),(772,111225344855152483302244369),(775,77380144848956865694474416),(777,294662374184225098464238010388),(784,508939747000229929),(786,15938536383717355175986),(806,9445881516149314142367),(820,1769950938648330244),(821,77380661375804226412142761),(824,1823994134176776196),(826,2150158270771006118234128973406212),(827,1878034033720860692),(828,396349756315967508),(829,1400676112652476457),(830,3547445),(831,103064911087272209536065556),(833,1008926177124515936),(839,4169428064408883724308),(841,1144031963700273247),(842,292183168969494214858817151007),(849,3547417),(852,2892061),(853,1153027619761283232),(854,3514653),(855,3547421),(856,1491011),(857,140202632290463),(859,633902377990421587931786641552),(864,3252519),(869,122060220588185),(870,3547433),(872,14942340130748496445506),(873,1783483730447679532),(875,1819512527466643500),(876,1842030525603495980),(877,18610368442077862137924355328336510980),(882,115154169283418501283086356),(886,1603372184637374567),(888,3579091737046694494237),(893,118210990366855),(899,3547457),(902,756685010740740136),(903,11363464597822077575193),(904,15532708014095745040434),(905,109960961769604),(906,1080995317645164711),(908,139647775719556),(911,229251932921885),(914,3481957),(916,824246703410585748),(922,93696104730988573517619222),(925,1153045214430617760),(926,232759023736089629429070028825),(932,3984965142666524524564),(935,77378373722804218773110941),(946,257521149362949080337843781652),(947,1144046251109949481),(951,2393604140929220610521119093817382),(952,3481969),(957,1878034033720860708),(963,419245489656327940694835022079388746301444),(965,900806792731369495),(971,76774205857309945924624532),(981,508942495779233824),(991,1044945627757322376),(992,1787965339506745350),(1008,126456051982423),(1009,11879620740),(1021,10939588632),(1030,711647912471830561),(1040,1603338096756564009),(1048,96717644530288698296041501),(1049,508937547775549469),(1050,711652310518341665),(1051,208914457567285),(1053,1585320400987365407),(1054,396349756114501652),(1055,208914793111605),(1057,140202833617055),(1061,126034501659950163855482900),(1069,59152755425690987526808712696490737700),(1087,67963718123630520544414784668303507460),(1092,1878034033720860713),(1098,732894659248524227467590967313),(1102,7416311779893550694533),(1117,96717644530287598515855377),(1120,2190757758343300619496423199899668),(1122,1391679912071200804),(1135,869283245211238428),(1148,51177427936564980627961963804627206150),(1152,103366958043227526810714191),(1156,12618104422856315822102),(1159,6198831172421740118044),(1160,267426484172766186153988898852),(1161,3416421),(1164,2150190453584585897409895756611588),(1166,140202162643142),(1167,3383639),(1168,3383607),(1172,3416445),(1174,4501491996077509509152),(1182,11806208971939439157273),(1186,1144001726795407492),(1187,13208400242012188368966),(1188,864738961506115607),(1190,7674552683927042113669),(1191,262470492037476332793191841836),(1194,1153061706769375391),(1196,2548021),(1197,1148518521434792086),(1198,17181515945),(1200,140749702610984),(1202,140200014766230),(1203,3416405),(1206,140202162249878),(1209,3514721),(1210,1144014371111247925),(1211,19647332217233583619997728),(1212,87971199090823),(1215,3449173),(1217,1148536115969646727),(1218,1531272257320951837),(1221,2629943),(1222,17181843657),(1226,32038895686789422668677150),(1228,7933005284632488460420),(1231,118210990096519),(1232,140202162249881),(1234,4169428064409085190180),(1235,1044947826982305928),(1236,3416373),(1239,940868586033034647325047635997),(1240,3579060207451256389661),(1241,28317776302989068642133190450579977017154502541316),(1242,3514709),(1244,7895931627206777421888),(1247,3383655),(1252,1603340847884345380),(1254,1153061707239137463),(1257,1035946124077498521),(1262,3121509),(1263,4501275800752655581220),(1264,4501275800752655466516),(1265,11843079942089057124372),(1266,864776894657568821),(1268,141301607047254),(1269,26599393549769103206694932),(1270,3984933617468998909984),(1271,2109519168511405015395448205246472),(1276,53330676457497),(1277,123708548587577),(1278,118209782268057),(1279,84121766518805),(1281,140753662836760),(1283,17114734824),(1287,4501442454831938109472),(1290,968361891083747475),(1292,12986944728738331893789),(1294,240188780625044442153583312928),(1297,122060220588179),(1301,12617996333166656798775),(1302,131953610039350),(1303,160950945671164982053786877972),(1304,9445881515600565166281),(1308,9371851300941021257782),(1310,9445602257235269116061),(1311,10470227989),(1312,4501491991128901591069),(1313,1711554781283581972),(1316,11363446580123690835993),(1317,11363446580124630458388),(1319,25502367857),(1321,16107765869),(1323,48382874132505),(1327,13356163207),(1329,864783493337776153),(1331,549498534073352212),(1332,65428190330900),(1333,226506643800084),(1334,59379533897748),(1337,14610298737421724516418),(1338,1148549861476065481),(1339,229254080528444),(1340,279807093712985205292776423456),(1341,279807093712985201994241540128),(1342,140203706007647),(1345,10920981434131632431142),(1349,900799097895395409),(1351,864776896871931929),(1353,3481897),(1355,12986944728738331598873),(1357,707149264069992584),(1358,1153061708312879287),(1360,304568916554973916234814586902),(1363,4353854988144777281556),(1364,15237542083521692524599),(1366,2393485284176568275008929151631392),(1374,869298643609600157),(1378,963854442091814998),(1379,93696104744499372399837215),(1380,77077249176143169047486504),(1382,36875816589983236523024413),(1383,16175079625),(1386,25502294076),(1387,292183169190859650091066851350),(1390,208915396993053),(1392,108207679151342560238952546),(1399,1148541614467629206),(1400,9445746396615687774361),(1401,11363487114170879877149),(1402,127558449889344),(1405,140202632290487),(1406,3449189),(1415,905311496569036933),(1417,16040517807),(1421,77378373754328316653076637),(1422,1080943079768596521),(1425,229255423000612),(1430,123314603042287727034376258),(1433,77380661294719090073788573),(1435,195720653889604),(1436,108203030288100962167349295),(1438,7121262956098378498064),(1441,93696104730989123407650835),(1443,106115690315806),(1445,8264848494286016135264),(1446,108312164221061),(1447,140202162643145),(1453,122609976541214),(1454,756683909819277361),(1456,869283249304879120),(1457,15100870713),(1459,229255758544932),(1461,968374535937269896),(1462,3113067),(1463,25501859899),(1464,77379554359468629844836509),(1466,481942339095797801),(1470,25501900859),(1471,1657386792259289136),(1475,693273020766173422891324063764),(1482,123155503587415),(1490,118210252169369),(1491,549496335721177165),(1496,108202698242201285109932073),(1498,2393485284176568275008928950255638),(1501,25502253147),(1504,1044945627757215876),(1505,594281344819589377503037358216),(1509,17114734761),(1512,923348437818286213),(1513,999917328266616967),(1517,93695551342177711003418671),(1521,1711434935858372661),(1524,123158724812887),(1525,140202632290494),(1526,6198813158030546354216),(1530,819740897712709653),(1532,12618036868861905264662),(1536,1711427235585761301),(1540,13423050773),(1546,1603343596999467044),(1548,9445818456959444656288),(1549,1148548761293144223),(1550,981897982156013608),(1551,140203907727582),(1553,100616656593031),(1558,29319698144469981616922653),(1559,11363464596172608782365),(1560,886434585716887172540965371971),(1562,96717644530288698296041503),(1564,2924853),(1565,14430101654),(1568,1013398437112578076),(1569,196270073847861),(1570,1029997546822997900654601773073),(1575,17114734793),(1581,96717644530285399425548319),(1582,8892375602350102446216),(1584,1035941177416278183),(1590,9445881515601102094542),(1591,11363487116369903132692),(1595,905324141154082951),(1600,140200686051478),(1601,119687567288493311217147970),(1603,20737564732),(1605,59243416400319521383055493),(1609,123155503644693),(1610,14020912637693596704804),(1613,11363464596172743024681),(1614,720662262310944915),(1615,187473980825653),(1616,92362802389045),(1617,711652309847171095),(1618,13171245515396144726036),(1623,262463237744585288282276012038),(1624,77077876473529167418736814),(1626,5756068777312087449624),(1629,702640713217089569),(1631,900803494868099159),(1634,292183168969494214858481328150),(1635,1008892088639291413),(1637,7181353014),(1640,7121298999746992775313),(1641,16175136993),(1644,1044948926493425796),(1645,4390761990389680799776),(1647,118210453495967),(1648,141302680043584),(1651,36875816589983236523008025),(1654,70126184003803232857030790),(1655,70126184003803228830482501),(1658,831929559901757939104627564577),(1660,1400652473152479257),(1663,8486484173537817460935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217c42a80f503b1 0x5b410d8481015a 0x1f0c40287a301c2 0x1f940f081cf03ca) (w 0x195400d85c1082e 0x208c432805110b2 0x4e4430802710c6 0x59c04d837510d2)) (q (w 0x139c430409b90d6 0x1c32056c09b0272 0x31c0ab80a90056 0x1e8c0f580830a5e) (w 0xdd443484750902 0xae3e1813910c2 0xb0438f82a70fc9 0xac2a38a790e82))) (q (q (w 0x75c5a78c6d0a0a 0x217443586550036 0x4e4430882300a2 0x218c2cb80ad0f86) (w 0xdd443485c1004e 0xac270885e8057 0xae04d813910c2 0x2c3c04180c70e19)) (q (w 0x6a40d987e50f46 0x217c4aa852f100a 0x21ac32a813b09c2 0x2b43e1802b0342) (w 0x4e443083750136 0xfb410887648057 0x11dc28585428137 0x2b629b8ac88153)))) (q (q (q (w 0x28ba09cc3ff0279 0x69c09ec01b060a 0x33c02887e50092 0x59e0158857070e) (w 0x2bbc2af844b19fd 0x78c290865309ba 0x5b609380c3004e 0x1c040b68c3510c1)) (q (w 0x64418b885f1352 0x2fb400d830506d2 0x21ac067805102ce 0x59e0158857070e) (w 0x6c1b48cf90e69 0x215c01388630c52 0x59c3e180ff0056 0x59e0158857070e))) (q (q (w 0x4f61c380510279 0x5b64358c4f10b9 0x646273802b14c5 0x2d7442a81df05e1) (w 0x14450e825d070e 0x75e0158857036a 0x215431483050315 0x141426c86cb01ea)) (q (w 0x268440281b503ae 0x105c33c87e5019e 0x218c028801b06d2 0x21a40158857004e) (w 0x75e01887008317 0x1f0c0b6818b10d5 0x1b400d418b8322 0x21541bf8ba483b3))))) (q (q (q (q (w 0x12cc380813d077e 0x6c1b4853d0062 0x21ac4d08805036a 0x218c02885970ac6) (w 0x21a40158857004e 0x5b40c8818b0f86 0x62e5e8885c827b 0x10440c580bb02a1)) (q (w 0x68421680270b7a 0x7043f281b5100a 0xac42b81c90f46 0x8a43e0418b827a) (w 0x156c42a840b060a 0x14442c80f50242 0x1384251862710ca 0x1e611480788323))) (q (q (w 0x128c31383050046 0x6440a8402389c2 0x115a0edc805121e 0x143401e8a0f0c62) (w 0x19e406b80e703b6 0x14400d8369082e 0x1104015885710ca 0x138401388630c4e)) (q (w 0xf60c5813d10be 0x215401b808f12b5 0x243c01181910f82 0x21641b484170cf2) (w 0x9c431886500a2 0x2014270802b10ae 0xac01e8378806f 0xf609e885f09c2)))) (q (q (q (w 0x217c01584e114c5 0x62e177801a811f 0x217c270803d019e 0xac42b8051027a) (w 0x215c028818a807b 0x62e27080cf0056 0x4e622981391839 0x20140b389d310a9)) (q (w 0x217c013885d0272 0x1f0a09cc03d0316 0xac42b813901e2 0x11f42e389ec81e3) (w 0x10dc29581a28273 0x62e3188a0e82cf 0x974122828308bd 0x6461b481b5143a))) (q (q (w 0x642056c0ad10d5 0x128c662810f0f82 0x2012087c4e105de 0x14442c810f015a) (w 0x189c015885710ca 0x6c282802710c6 0x2b609e885f007a 0x2014286810f0035)) (q (w 0x215c432805110b2 0x9c43186270056 0x1f0c034870c821f 0x215c0e487a3038e) (w 0x2d20c8c10f0056 0x1d4049818306aa 0x29404a81650322 0x217c056810f0a7e)))))) (q (q (q (q (q (w 0x1f940d080f1027a 0x1f0c0e487a30382 0x2560158857038e 0x2960ce82af0169) (w 0x21ac1a786510479 0x9c411827f06a6 0x17fc11e40b58fca 0x1b6a0b2c64f069e)) (q (w 0x215456a822917b6 0x5941bf83af077a 0x2df431d886b0c3a 0x26d438086ef0f26) (w 0x2f41f4812d14ee 0xa0414a8291006a 0x6c17780d7016a 0x5ec1ac80a50146))) (q (q (w 0x14400b80750126 0x215c01388631046 0x1f940b487a30056 0x217c27084a3021e) (w 0x284066870c80eb 0x68403a80bb0332 0x71c3e181c90f46 0x7043f28c1d02d2)) (q (w 0x217c087802b10ae 0x4f4078803d012a 0x2ec0b54093815a 0x2ac2de80750e1a) (w 0x43c0c28171121e 0x11fc4f6407590be 0xda417780230b96 0x1ca43d188550036)))) (q (q (q (w 0x216448784e100ea 0x9c431886500a2 0x43c0c2802b10ae 0x1f0a011c17110be) (w 0x30740118075811e 0x23e2ec8c1e8047 0x29ca04ac47d13d9 0x4e401b840b0316)) (q (w 0x23c434801b06d2 0xac42b886510b2 0x138422a810f030a 0x8c42f807510d6) (w 0x3c409e80ad0126 0x19443264023807a 0x1442708416806f 0x4f401187e510be))) (q (q (w 0xebc1a740238036 0x3e400c8670807b 0x5140a581750206 0x1c1c35186af098e) (w 0x1e5452140198372 0x62413640758e56 0xefc5c382c9069a 0x1c1c3d58019127a)) (q (w 0x6e435781730d46 0x1abc0ba401986de 0xc14617407580ea 0x2e0058978811f) (w 0xc72049c2b71635 0x33c18b40a1840e 0x16ac33588e28147 0x238a052c661004e))))) (q (q (q (q (w 0x23640a780a50216 0x6c1b1822e814b 0x1043e180270faa 0x9ec3e440ab8ca6) (w 0x1043e185c10156 0x30e452440ab8fb6 0x2d6242848c815b 0x2ee32980270181)) (q (w 0x2f6402873d10bd 0x38415481b90579 0x20740d688aa8183 0x2072060c1870182) (w 0xda422388e10e7a 0x22ac15e87ea819b 0x33405e40f181c2 0x148406080f106d2))) (q (q (w 0x6c05d85050a52 0x2ac05dc04116c6 0x3841058046817b 0x1ea42cb85c10036) (w 0x9c42b88a51156 0x27ba023c04116c6 0x1edc105859900c6 0xda420a844711e6)) (q (w 0x75c10040c181c2 0xda406088690f46 0xec0f380470036 0x9c0208b63017a) (w 0x2c4c2f040478156 0x138c25182f28157 0x18746438316817b 0x8b42a440c186d2)))) (q (q (q (w 0x1b4c02186c10282 0xc5c38788f90c2e 0x1345f187950cfa 0x17041e282c90182) (w 0x2694107856301c2 0xc43ad869b0e02 0x2ba021c3690b2e 0x157c60c80b50a46)) (q (w 0x83c4d240af8a42 0x43419340cd86e2 0x3ac21740f1843e 0xd9c5da40f981da) (w 0xbc42f4103860a 0x223401388db033e 0x43e09f853f014a 0x6c08789fb1195))) (q (q (w 0x22844dc8157019e 0xbc5b1410f8a7e 0x4fc0174139827e 0x506163801a827b) (w 0x2b3c4654145876e 0x43c0a288e10297 0x43e562813d10be 0x1c9412a801d1041)) (q (w 0x326c37383031526 0x762cc822106d2 0x10ec163805511c1 0x217c0cb801d111a) (w 0xedc087802711b6 0x15609c801b027a 0x17341c5838d195d 0x19ec28980f1033e))))))) (q (q (q (q (q (q (w 0x4f442f8b6306c6 0x6c18288431026 0x22342ca862911c6 0x15445080a5029e) (w 0x9c46d88b311ba 0x28c54d40558a7e 0x232c33e87af010e 0x1db43f9879504be)) (q (w 0x165c018856d0c7e 0xda401388db0b82 0xc1419b805511b2 0x2f2c47040558036) (w 0x15645088e300aa 0x45c4708bcb11c5 0x6c6118ced07d2 0x236c46585af010e))) (q (q (w 0x15444688a1004e 0x28e11288e080ab 0x1544f4895d1195 0x6c0bf888c80ab) (w 0x236c1ba88e10216 0x50402a885f004e 0x2ab202ac05510be 0x313c46540a586d2)) (q (w 0x156471805511c2 0x1fa2051c0a31141 0xb142fb40f186e6 0x4e61b98676821f) (w 0xdcc06c81070189 0x1aa40b940c58376 0x8c430413d8a8a 0x29dc2b5877a8047)))) (q (q (q (w 0x5064948369106e 0x21aa0a2c03b10d5 0x2174567802b008e 0x78c0a2414f827e) (w 0x2174567814f0f86 0x194c0fe41458046 0x1e8c3e1885d10d6 0x1c1c4bf82db017a)) (q (w 0x12431f87950f1e 0x170401588570046 0x1f94028816d10d2 0x19f4047414f828a) (w 0x170431f87950036 0x5143f280510092 0xa1c42a40498056 0x21a40a7885f0092))) (q (q (w 0x51405d886a8093 0x8c02487c30056 0x84c467402382da 0x9c19d80e910ba) (w 0x12612688aa8057 0x8a028c5c111d5 0x1fec422408f84d6 0x3a654581768177)) (q (w 0x5163d982b1102d 0x53e31f80a9135d 0x22643ff8c2d103d 0x4ce0ea813282cb) (w 0x602037c06f0045 0x1b1c01c804b01ae 0x13845b386210e92 0xfb42e0820b0946))))) (q (q (q (q (w 0x74c3fb404b80e6 0x210c01d86b7102e 0x12c47281ef03fa 0x16543f088911942) (w 0x179c011862f0216 0x23bc07b88cf05d6 0x1954013801b027e 0x3c404687e88097)) (q (w 0xec3d3880917ea 0x47c0f781fd1086 0x26fc447889307ee 0x1d5c3a683630d5e) (w 0xa42b182fd0b82 0x189c32a801b027e 0x4ec08585e70096 0x18bc2ca85e70046))) (q (q (w 0x257446640738caa 0x195409f8073005e 0xf6425b407381ee 0x56460487f114a6) (w 0x4fc01380bb12ba 0x3dc2f386550036 0x37e06f8022811b 0x28b431f89dd05f9)) (q (w 0x8c07b85e701be 0xb0448841698036 0x3c448c82a70ac6 0x2ec0148893145a) (w 0xdc432a813f004e 0xc3c06f801b06c2 0x35c07381690626 0x8c2cd85e70036)))) (q (q (q (w 0x3dc046810b0096 0x37e251807309c2 0x42e393872505f9 0x23401180df096e) (w 0x6c07b807309c2 0x1ffa025c04b0946 0x12c46b40739472 0x37c025807281bf)) (q (w 0x1cc0f087fe80e7 0x188401140738096 0xbf41058ca481bf 0x1044fd802302d3) (w 0x9c47688f511ae 0x1cc07283730096 0x3da0b5c0f70036 0x26144da879315aa))) (q (q (w 0x1cc1b9816b09c2 0xcaa039c4a30036 0x32720b5c0cf0f2e 0x5b65878719128a) (w 0x2b740a786191671 0x1e4c0b687ff06e6 0x259c4da89bf0e82 0x4cc0b581dd0e42)) (q (w 0xa400d84e103aa 0x20c3dc4133827e 0x156c06781b302ae 0x207c0f08111154e) (w 0x128c25f869302ca 0x20e270862b063e 0x235c04185970265 0x9c47a80730096)))))) (q (q (q (q (q (w 0x8a041c0f70096 0x9c47a80410456 0x6c1db88ed11f6 0x12e04180730096) (w 0x2aa431880bf06b5 0x1e241078161137e 0x18fc34784ad07d6 0x1fc417b837302f2)) (q (w 0x5642b185971812 0x235c52986290caa 0x179c01380bb119e 0xa407b801b060a) (w 0x7442124073827e 0x12ec3ff83e903c2 0x18fc30d8373061e 0x1c944da8791149e))) (q (q (w 0x17041028c150eaa 0x21c32a8ce10762 0x9c1db85af12ba 0x12c02a85e70036) (w 0x14145668b5a8107 0x56402f861b0fe2 0x235c0398655011a 0x32840208083119a)) (q (w 0x4fc01380bb0036 0xc7c07b804b00aa 0x1cc32a805c8083 0xc1401380bb11ae) (w 0x17609f80410036 0x2c3c29780c707a9 0x26941b987ff03c2 0x195467083b1040a)))) (q (q (q (w 0x1742d7895d010e 0x154013801b076e 0xc7c07b85e70096 0x5fc47a405d8082) (w 0xf5407c8a1480bf 0x2ec0f08b0f0a5e 0x1fda039c13f004e 0x14c039817f1066)) (q (w 0x17c32a819b169e 0x12c02a80270036 0x195409d405f8bce 0x3dc2f3805f11ae) (w 0x10602e80230082 0x17608e8301018d 0x17e46b809d1131 0x1ce1b980e50d1d))) (q (q (w 0x22444b087e90416 0x2c00a80250252 0x17402080f70036 0x12c02a86550c5e) (w 0x2c3c00a400b804e 0x2c0ac813b0a5e 0x2ec32a862f00ba 0x12c02a813f004e)) (q (w 0x10402f80f70bce 0x12c02a80f70bce 0x4a464088d68017 0x2c430440159116) (w 0x81410587710046 0xdcc31f80730f22 0x23b43ff85c10b2e 0x4a464088f50f72))))) (q (q (q (q (w 0x5407b80270036 0x2c0f781e103d6 0x5602580550082 0x2264105865512c1) (w 0x22440788bf50d1e 0x10400581e1002a 0x2e013801b01ee 0x160a00ac67b087d)) (q (w 0x37a012c027023a 0x18fa017c02f16c6 0x99c011404186e6 0x20540d687d28097) (w 0x4a409a805d906a 0x7040da87de80bf 0x20e40681b080e7 0x14e295853100a5))) (q (q (w 0x1f3a046c4970169 0x9c67040b189ce 0x2ee2cb83f6816b 0x69205bc5b9016d) (w 0xce464d40bf89c2 0x3c619b8af281bf 0x47a064c1e50191 0xce40cf40f78b36)) (q (w 0x43e2cd810e8223 0xe7a08ec3390a25 0x139c0fc411f8672 0x26e073809a8267) (w 0x40a09ac0e10641 0xcdc0524103866e 0x4ee1a182cc814b 0x8a0a7c34705b1)))) (q (q (q (w 0xba401141598b56 0x596176802282c3 0x8a0b5c2150045 0xbd4011416d85ba) (w 0x5ee2d7802282ef 0x8a040c0810045 0x21c0114085810a 0x1ee03d8022810f)) (q (w 0x8a03bc0770045 0x8cc011406b80d6 0x1fe03f80228303 0x8a0c1c2370045) (w 0x91c121402384d2 0x62612385b0830f 0x334a0c8c0870849 0xe0421f419782b2))) (q (q (w 0x173449089bf0696 0xda406f83630dc2 0x18bc32887188333 0x16a4389419b87aa) (w 0x2af20cdc3d50336 0x5ac02541818302 0x676105861282d7 0x12dc311861f1181)) (q (w 0x22920cfc20b0cfe 0x68e01387d50016 0xb5421f898b18b5 0x123a0d2c387066e) (w 0xda463741ad88ee 0xcdc4f184c68363 0x19f43c98c94838f 0x66a0e4c72b136a)))))))) (q (q (q (q (q (q (q (w 0x26009800f0012 0xc62007c78b0f9d 0x66a009c0d10612 0xeb40c340d18232) (w 0x66c0fd82fb0666 0x54c03e808700e2 0xcf427640718252 0xe1c04181d883a3)) (q (w 0xa34447894d0c52 0x1b2c230846d01ea 0x2394298891d1876 0x205400588a3004e) (w 0x6840ec40839342 0x1ec314838702ae 0x49c146888f01f2 0x239442080f50252))) (q (q (w 0x49e00588a3004e 0x223a0e9c3870979 0x6841b481d313fa 0x54c0aa80cf0036) (w 0x136c2078c6100de 0x205400588a3024e 0x59c04186831342 0x297c2074127804e)) (q (w 0x59e013812909b6 0x10fc3798a931505 0x6c01388e50442 0x49c0b3888f070e) (w 0x205400588a30106 0x540ac40839342 0x9c47283870c5e 0x59a00ac00b1146)))) (q (q (q (w 0x223c093c1291876 0x23ac00d8651002a 0x564d088150106 0x6a041c9a11029) (w 0x223c08ec387023a 0x166400588a30252 0x3b40a9802711ca 0x166408e407d80fa)) (q (w 0x474038888e823b 0x136c341840501f2 0x2d3c03e828d0186 0x228c01388e51082) (w 0x2d2a03ec0830016 0x1b2061c153133e 0x2c3c31483870342 0x3d4094828d111e))) (q (q (w 0x1f4043801b0186 0x2c45180150106 0x13200ac02711ca 0x10c02f888f0182) (w 0x23ac1a283690b82 0x194400d80e11146 0x239c45b862f0caa 0x1f4c0bd802711ca)) (q (w 0x654472404d802a 0x205202fc7d3004e 0x1b61bf83871836 0x3d400a805f0035) (w 0x2d3c38a405f809a 0x19542f38a9d06ae 0x23aa03ec027009e 0x20e31785a9088e))))) (q (q (q (q (w 0x30603e88a30036 0x228c06086510291 0x13402f888f00fa 0x18bc041817a809b) (w 0x228c13e805f8036 0x14d402e408380fa 0x22dc00d84d90086 0xcfc01388e511ce)) (q (w 0x23ac3e98083111e 0x742060c05f0ca2 0x1f4c40a805d01fe 0x1dbc2e7806d12da) (w 0x170406082d50442 0x17c32888eb0b2e 0x20c44786290ac6 0x5ea02ec02711ca))) (q (q (w 0x170400d862f06c6 0x174451804f0caa 0x9c4728083111e 0x564668015009a) (w 0x13600a8b9511b1 0x33ba02ec4b3022d 0x2bf44478b370306 0x2b543ca878f0042)) (q (w 0x1a3c102804b0432 0x111c043817b00ba 0x236401388e511ce 0x17600588a306d2) (w 0x6c02e8c4f11d5 0x136026801500bb 0x26fc19384c31761 0x1b611086271242)))) (q (q (q (w 0x5446c804d17d1 0x37c03686e0802b 0x1362cc8563060a 0x2722036c1290105) (w 0x1b9c3928c4f00a2 0x2c451820b093e 0x5446687f501ca 0x14600d802711ca)) (q (w 0x3940d88459111d 0x18fc3ca867d0036 0x170400a87f506de 0x3060ac8a068107) (w 0x20c475405180a2 0x2332028c81500a2 0x69c0e9888f00da 0x543fa80e500a2))) (q (q (w 0x543fa836f0036 0x236402e8be880a3 0x2c451405180a2 0x111c021405180a2) (w 0x23ac328805e8087 0x22dc0dc83450086 0x23343e987f511ce 0x5ea02ec02711ca)) (q (w 0x1f4317888f0222 0x6c02e88a30caa 0x2364466802711ca 0x540288b95198e) (w 0x8a028c8ed002b 0xad40c3405d8432 0x4bc17d805f8666 0x17e02f833480db)))))) (q (q (q (q (q (w 0x20e04782ad0095 0xe940ac8165011d 0x173c53e89088187 0x17043a6876f123e) (w 0x313c4758597166e 0x86419682c111da 0x12c04780830ac6 0xfa45a6803301ea)) (q (w 0x12fc028800319da 0x21c01388e50c4e 0x2f02019c8cd02f6 0x21c01381830b0e) (w 0x21c5e040f982f6 0x3e4041805902f6 0x5ec04380270096 0x1643f1802281f3))) (q (q (w 0x9c5e08cd90822 0xcc07c817b010e 0x23aa019c4bf119a 0x228c00d8447031a) (w 0xce46680330016 0x3e6092811b0335 0xdea07fc361060d 0x44616582c304c6)) (q (w 0x15e01980570fa5 0x46e251820b0525 0x4762e6820f0add 0x1be037807b0335) (w 0x2203dc03311b1 0x340cd412f89f6 0x66a003c011000e 0xcbc44e80eb0306)))) (q (q (q (w 0x21c1d78121029a 0xfac28a400d8396 0x29cc2e3863e8023 0x24a4521412185be) (w 0x164041414992ce 0x5dc668404b8096 0x1640c0802280b3 0x23a02cc177010a)) (q (w 0x2dc2041c177010a 0x5960f483d702da 0x1f4a0b3cb431365 0x874447407b80f6) (w 0x60e24980088303 0x4660ab811900dd 0x2dba0c3c7c10f0d 0xda44ef418d86c2))) (q (q (w 0x4be27c812e832b 0x1ae035807707a9 0x279203bc1370665 0x6a440541d186d2) (w 0x1c62039c0730fd6 0x1c620eac0eb01da 0x48c0aa406d80da 0xfb40be41238396)) (q (w 0x134c03f89a682fb 0x5ec317827d026e 0x3294410405380a6 0xb0404741378416) (w 0x75e22388f2811f 0x2c3c29780c70335 0xdc405040c7810e 0x18bc03e81888143))))) (q (q (q (q (w 0x18ba03ec655004e 0xe7403b41d982f6 0x1d3c0b0839280ef 0x62431741db800e) (w 0xd8c44241e1804e 0x67e2e0819e83cf 0xe520f5c15f0ce9 0x1c51e41ef800e)) (q (w 0x7ce0038abc83e3 0xb9a0fac0070e9d 0x1c59941f9800e 0xb6003802c83f7) (w 0x7da064c0070191 0x1c0e141f7800e 0x19e00380668387 0x2662049c0070125))) (q (q (w 0x1c0b241ff800e 0x166003805882cb 0x30a101c00716e1 0xfa408b4007800e) (w 0xc1419c8a4a8187 0x2be32d80ae840f 0x1ba0f7c1ef07a5 0x5560aa815101d6)) (q (w 0xe1c1df81410e01 0x8261b481b5066e 0x43c2a385090325 0xb5c2408609035a) (w 0x81a087c59b0366 0x64e105820d118a 0x7c40e7816103dd 0x3ce0dd80f282c3)))) (q (q (q (w 0xf4407482c114f5 0x86c445839d0192 0x19e41ac81611022 0x227c46888af0832) (w 0x2354536859713f2 0x1ac01a41b381c2 0xfa4545808b040a 0x5e40798075107a)) (q (w 0x38407787f106e6 0x1600288d50f9e 0x3a44f6831114f5 0xe7403b80050192) (w 0x227c0d9833b1116 0x23542cb87cf13f2 0x255440840058ac6 0x19545298005035e))) (q (q (w 0x235c05889f9113e 0x1601388cf0f9e 0x227c03e817f1115 0x1446b80b114ae) (w 0x9c3e788cf11aa 0x7a40ed8164800b 0x1ae32980b2806b 0x1401388cd11ae)) (q (w 0x1de4ff8bb4800b 0x6c43f880cf1535 0x7ac0b9408b81e2 0x20443f881ad02ea) (w 0x25940d081df019e 0x222c0948b6b02a6 0x8443d683eb0116 0x25cc08e8c1504be))))))) (q (q (q (q (q (q (w 0x19f43578afd0ee2 0x1e3c3c88793119a 0x45c41b802f0f2a 0x158c46b8a5306d2) (w 0x233c46a889f0b2e 0x2c013806f11a2 0x1409f8029004a 0x62413e862e804b)) (q (w 0x2042037c0270252 0x9c46781a51342 0x222c005889f11aa 0x1ac466406f80de) (w 0x1401288d700de 0x9c47a4005804e 0x2ce44ca8166804b 0x1ae5358921137e))) (q (q (w 0x3342e0836102fa 0x139c09985970ac6 0x1f7447d897501c2 0x1ac43148305030a) (w 0x139c10d406f863e 0x1f7447d8975103e 0x9418f86b100de 0xf24011406f91da)) (q (w 0x160403f82190662 0x135451183f503fe 0x26fc0d780b90a0a 0x337c5348a6b103e) (w 0x139c2cb85630b82 0x943ee889901c2 0x8e037817b03b2 0x23b2037c66303b1)))) (q (q (q (w 0x762011c06f0046 0x8c456808b8cc2 0x8c1db806e8047 0x2141b5406f800a) (w 0x45c10087b907d2 0x23d407086770e02 0x1bc1b4802f068a 0x140bd80270046)) (q (w 0x1704035402391fe 0x229c31485970ac6 0xf5432a80b5002e 0x14d44c182bb1462) (w 0x1ae18f86b1030a 0x202a037c65503b1 0xd841b8806b0436 0xcec07084e70266))) (q (q (w 0x1f2445288a71146 0x8c0378a75004e 0xc7c3588305000a 0x27e400a8a5680d7) (w 0x2aa4369401594ea 0x19f40d881870962 0x1e543c48bdb013e 0x26c41b86ef0eb6)) (q (w 0x170408b80cd0062 0x18a41b485970ac6 0x9c00a87d70faa 0xcdc18f86b1060a) (w 0xc6002802300d6 0x173c10c816b0059 0x29a44df89470b02 0x158c2e08a6b00fe))))) (q (q (q (q (w 0x139c1fa83d50b2e 0x13545e98a2301c2 0x2294451888500a6 0x5ec53a80270f92) (w 0x814047402d80de 0x1dc423a856f16fe 0x1e3c3c8842915fa 0x45c03f883707d2)) (q (w 0xf542cb85630b82 0x1f1c0298bd31446 0x5ec01380150faa 0x140118031005a) (w 0x22ac12688ea802b 0x8c53a806f002a 0x16540cf4015800a 0x16742e081928047))) (q (q (w 0xb611f833901c2 0x9c016817f0fa9 0x63a016c23f002a 0x28407f801301ee) (w 0x1b3433e89bf0446 0x1d5c3a6819d002e 0xbf42e0856300da 0x166c07086fb0416)) (q (w 0xd1c47a88c71132 0x12fc665823f004e 0x54002802d0fba 0x5e22380488027) (w 0x4e00a87670025 0x1f1a016c14f047d 0x1f543e4807d02fe 0x1fda018c23f004e)))) (q (q (q (w 0x3840f486e50566 0x2cf2024c8e5015e 0x19f405788951492 0xd8c3ab888f0d9a) (w 0x82c1a3804905fa 0x2292024c5c10b3a 0x9c2e0804903ce 0x228a024c031047e)) (q (w 0xb4024807d008e 0xedc00b402d8062 0x111c0164017805a 0xc402388ea8063) (w 0x4c01683b7002e 0xba009c005002a 0x198c45688ff06d2 0x560ec800b027e))) (q (q (w 0xfa4102804b0321 0x17040438b37182a 0xb0402e8580802f 0x2cb45e18b7f07ea) (w 0xdc406386d903be 0x10431f8bbb0fd6 0x1db43c88b39031a 0x1d344898725137e)) (q (w 0xa44428629002e 0x228c4538087027e 0x8fc2e085630b2e 0xc602986ca805b) (w 0x4fc013802d0345 0x5ec5a78a750016 0x74a016c0150062 0xe1c19b830500ee)))))) (q (q (q (q (q (w 0x30d2024c1b50c52 0x224440b8337070e 0x1e3c3838afd002e 0xda42e088370f2a) (w 0x5c2e08c4280a7 0x225a00bc05311ca 0x23cc475881d0092 0xc40168369002e)) (q (w 0x5ec00a8a751342 0x22b200ac027010e 0x77c3d440178016 0x63431f81d1021e) (w 0xa459187410eda 0x1704105859b027e 0xb617e87250f22 0x274170880b1146))) (q (q (w 0x5c0bf88851342 0x2c09f823f0346 0x9c0eb4031802a 0x5422380308093) (w 0x23fc002801300a7 0x1d6c319834a80d7 0xc41a1801c80db 0x123a00ec0150416)) (q (w 0x137c392885b08b6 0x18443188633078a 0x1c043a0875b0dce 0xda4444831d13c2) (w 0x27440e80cf0342 0x7444b89a100e2 0xc41a1813f0052 0x158c00a85990416)))) (q (q (q (w 0x7453a88ea803b 0xc4035804900a6 0x160028013002a 0x4e0028375113d) (w 0x6f200ac027119d 0x334c028401d8ca2 0xc64fc815914ae 0x2332009c9f90025)) (q (w 0x1446b8013003a 0x13c45640138f9e 0x228a00ec0050bce 0x14452b4049959e) (w 0x964160860e80a7 0x31744e4805b0b7e 0x1b9c1f48a930e4a 0x1664070831d026e))) (q (q (w 0x14c32e88f50416 0xd1401889f906d2 0x4c2d48027003a 0x1b5a00ec7dd000a) (w 0x1894113820f0c66 0x3744bb810d0ce2 0x35c07384af014a 0x74c1048387176a)) (q (w 0x6d401483050c52 0x72018c56306d2 0x1400985a9140e 0x664005889e8027) (w 0x222c00a88d70182 0x48c195401d824e 0x5bc01882ef103e 0x12fc19b88f511f6))))) (q (q (q (q (w 0x74043813f004e 0x75412b4031802e 0x1b2c0a981a10a0a 0x226409486fb16d6) (w 0x74043803102de 0x4a44cf805e8063 0x1b40ca4053804e 0x13442e6820b1112)) (q (w 0x9c182836911ea 0x226401880170686 0x5e00e803100a6 0x23b2018c00b0091) (w 0x207a024c017032e 0x18a433d83b5158e 0x9c47a88ed0442 0x12400e80170062))) (q (q (w 0x7402480531132 0x14009801d189e 0x4e550892c800b 0x26d43c985c10081) (w 0x138c07084b7002f 0x128c520401d8946 0x5840b681f28063 0x336c56b404983e2)) (q (w 0x13619c804c80a7 0x1d043c980a90241 0x13840968a77136a 0x40c1b2826280bf) (w 0x1b4438085c51352 0xc140e0835d0816 0x1ae2858507066e 0x1ac36880e3038d)))) (q (q (q (w 0x142c2838367060a 0xb242e286d280d7 0x283c12e80530c66 0x18c4388406d8f56) (w 0x841fe8b2d0af2 0x1e543c7811307c2 0x242451580a90a86 0x17043978741106e)) (q (w 0xda425183050282 0x138417780e701ae 0x138414c4021866e 0x1c665f88ca80df) (w 0x1de28684591039 0x1f628684590fbd 0x232c03880c50f9d 0x294c04a806a810b))) (q (q (w 0x23541b988d1115e 0x9c46786270382 0x4e2035c00b113e 0x2864036874101c6) (w 0x232c46888af00d6 0xcdc0e088d506e6 0x14042800b113e 0x1fc400288cb17d2)) (q (w 0x1d043ca803e80d7 0xd1409c80190e02 0x143440886b3113e 0x22bc28285070a16) (w 0x6606c88d511a2 0xc6c0ba801f0001 0x58c33e86af0d4e 0x18cc07d81050202))))))))) (q (q (q (q (q (q (q (w 0x14c09e874b0c3a 0x6454b818b19ce 0x1c43e780d90376 0xdcc00288cb115e) (w 0x143422c88108003 0x24a452980408033 0x227c0e085450e82 0x400c8be90016)) (q (w 0x232c3f8806b1116 0x646688d7000a 0x1f44446833b0265 0x66002837300aa) (w 0x228201fc00511c5 0x1f42029c00515f6 0x1ae002805513f2 0x14c28284e70de1))) (q (q (w 0x6ec00c803f00d6 0x6600280550fa2 0xfe3eb800b114d 0x14e456800b0fb9) (w 0x1ae3e3800b1109 0x1cc3e481cd0f51 0x7600e823e80db 0x2cb400f828b0121)) (q (w 0x1d441e848108fa 0x138407289b10952 0xfe01f801f86e6 0x76358823f003a) (w 0x138400f81151125 0x222038c6b10946 0x1c444b8305066e 0x7600c801d000a)))) (q (q (q (w 0x8fc072801703b9 0x5e00c801d0382 0x2a744e6846f0155 0x17a41ef8c30803b) (w 0x7c30886190bd6 0x1e4c5b68add0082 0x26c40a489b50eb6 0x139406c837304a6)) (q (w 0x1064fc8027047e 0x104014803f047d 0x26d43c980b6807f 0xa407281dd003e) (w 0x1dc27f401f876e 0x1c60ec866301ca 0x2e9c222861d014d 0x151c38d845b0906))) (q (q (w 0x73440e850d01fa 0x20c41e288bb163a 0x222438087410eb6 0xd0c105859901b6) (w 0x1f6c313856300e2 0xedc00f88f311ee 0x40138041007e 0x6600b83730032)) (q (w 0xf5c29b82e31961 0xe745f58cb50f7a 0x14c036800b0caa 0x6ec0e081bf0352) (w 0x9c00b80190342 0x2d1c5f540178002 0x13fc1d187ff0a0a 0x9c3fb862701c2))))) (q (q (q (q (w 0x664fc87eb03da 0xbbc01083eb00f1 0x1fb408b84a309c2 0xcdc18286270ff2) (w 0x9c3fb800b0fd6 0x1eec00287f3003f 0x116403787de807f 0xaa40ec866300fa)) (q (w 0x2c3f5803f0fd2 0x1fcc00080190f76 0x6600b87fd000a 0xfe00581ed0f75) (w 0x3841e782050495 0x1eec0bd81770106 0xd640e140418016 0x1041a381330ffe))) (q (q (w 0x1e6c01f87e90736 0x13940d781c50fbe 0xfe0d0800b0f76 0x32ec0e6801f0fd1) (w 0x2a3c3f580730f76 0x1fcc3fe8019007e 0x5e0008005002e 0x6634d89670179)) (q (w 0xc9c0bd817700b9 0x9e437089210652 0x51c0db805b0f62 0xcec083801909e6) (w 0x189c06c8051060a 0x66451802711ca 0xcc42b1859715c1 0x50c4df839d153a)))) (q (q (q (w 0x189c05e872111da 0x64447802711ca 0x15c20b40199146 0x14446c87f50032) (w 0x400b807b11d6 0x144654001800a 0x3c06a887e802f 0x18c4421842b1022)) (q (w 0x25c01880110422 0x294c2b185970176 0x22bc46888cf11ae 0x247c4df87250f26) (w 0x2f43908727136a 0x4fc01384a309c6 0x411f8017113e 0x6602a87d0801f))) (q (q (w 0x7e44f800b0f9d 0x6e4021400f801e 0x233c46888af068a 0xc600788d5004e) (w 0x3c0008367005d 0xbf2007c8d50062 0x68a018c20b015a 0x106035803f82fe)) (q (w 0x15e0bd808b15e9 0x166c2e0820b0089 0x1541d488db0fa2 0x15c2bd8027000a) (w 0x138c011862e808b 0x15ec01388a50cc2 0x8e2bd803101b2 0x8c0d180e502d1)))))) (q (q (q (q (q (w 0x8fc02b857b008a 0x8e1b98001001e 0x23d446388fb0085 0x9c01781b9068a) (w 0x5ec317865306e6 0x5ec317865311fe 0xc60118001001e 0x11601884470045)) (q (w 0x1c040fe84330f6d 0x127c27189a90fb6 0x39447f86530236 0xc42bd804511c2) (w 0x1400783730046 0x22c3f8400f8002 0x15ec2cd819e8047 0x1eec51f84e30046))) (q (q (w 0x1fdc00287f30016 0x9cc0174023804e 0x1fac1b480050fe6 0x3c3fe80010046) (w 0x72c08c81548003 0x8e1d081f2801f 0x2044018c6550091 0x8c1eb404591ae)) (q (w 0x16e1cd8bea8047 0x1f243de865503f5 0x1ae007881e80bb 0x176282850d00b9) (w 0x1b6405800b0f79 0x233444f83a30089 0x9c00b88cf0c4e 0x782022c01f0002)))) (q (q (q (w 0x11444f88d70caa 0x1c64fc88d8808b 0x1ce02289f91199 0x5340348c8b01a1) (w 0x20ec06782051022 0x2040ef81dd182a 0x1eb44bf8afd12e6 0x149c3c7879307d2)) (q (w 0x1f3c2708837022e 0x400a85c10b2e 0x1cc00c807b008a 0x560228447000a) (w 0x86c47180311025 0x237445980010676 0x14273802711b6 0x238c32a801c8063))) (q (q (w 0x140138031111a 0x7940e188e28063 0x26409987af06b2 0x139c0708031068e) (w 0x400288d91142 0x3243a081448063 0x224405a89670092 0x9c45281ed04a6)) (q (w 0x1643dc404589ca 0x5dc3ce40599132 0x16432a804907ae 0x1660bd8b4716c2) (w 0x16d44a782a30be1 0x165c5dd811d0022 0x16444d85c10ac6 0x24042ac8b6d031a))))) (q (q (q (q (w 0x1c943b887410f26 0x259c4da891f137e 0x94c1d187210e4e 0x11431384a303da) (w 0xc427280150002 0x8c0e14011829e 0x6840d587b102ee 0x50c024881511da)) (q (w 0x14419d810713d6 0x8e251813f1926 0x223c47681430039 0x181a011c0270046) (w 0x16c049850501ea 0x1440b8881511be 0xe7401388e50c4e 0x4040d58134808b))) (q (q (w 0x3243d88063008a 0x5fc44788ed0286 0x324c2518023068e 0x4447280511146) (w 0x4013813f0062 0x24a46008b228023 0x328c05f8aa70e5e 0x1f1a011c50d09c2)) (q (w 0x17042cb8023003a 0x2c32a804900da 0x760d18627004e 0x68407a850d0025) (w 0x3c0ab815300da 0x12a009c1a30c4e 0x3b43a481f7040a 0x4c06780eb0f7e)))) (q (q (q (w 0x1f2404385c10b2e 0x4013817b003a 0x68c02984e10946 0xbf2009c0050032) (w 0x1742a187411226 0x1f1c06487990902 0x40058655007e 0x1400c805309c2)) (q (w 0x42c0ee400b8346 0x3e40a8401d8346 0xe24036802d161e 0x74067803f110a) (w 0x68c009800b0f92 0x14008807b0032 0x66a005c0150002 0x1c2008c9650256))) (q (q (w 0x4e005800504e6 0x20ec067800f102d 0x1e4c4bf897303ba 0x9c2e088370f1e) (w 0x7601387d5088e 0x464b281310021 0x7744da8793107d 0x1403d80190016)) (q (w 0x320c01040238026 0xcdc11487c100be 0x13842518369060a 0x2bf437640218c4e) (w 0xfa43c787991916 0x165c08b88370a4e 0x1ef4008807f0b82 0x33c27087dd0302))))))) (q (q (q (q (q (q (w 0x400e80230042 0xa4002807b0032 0xb600a800b0026 0x202409280c319d9) (w 0xb4043800f02a6 0x84067817b004e 0x64000801d0046 0x4c014800500f6)) (q (w 0x1ba00ac0150016 0x33c007401d8a1a 0x16e43eb881914ce 0x128c00080150b66) (w 0x1ec00c801d09c2 0x111c0058013000a 0x4e11f800b8016 0x207200ac00b11a9))) (q (q (w 0x1d0444b883b001a 0x13841778149066e 0x3d4662400d86d2 0x33c0078153103a) (w 0x7640438663001a 0x23cc3138001002a 0x238427084a3004e 0x4c12683b7000a)) (q (w 0x942006c00b11d6 0x22ec1f8811100ca 0x1c0437786c70d0a 0x8840a086710cd2) (w 0x128c31383050452 0xd0c4fc836909c2 0x207200ac0e701ae 0x5444b83890276)))) (q (q (q (w 0x341a182ef019e 0x23ac2708013049a 0x23cc46188f711c2 0x401380050016) (w 0x3633080348017 0x227c006802b1115 0x360058001003e 0x2a009c0471159)) (q (w 0x222a006c00d00ae 0x56006801700c2 0x5444f806711ad 0x5600f800b0002) (w 0x22840f4803b11c5 0x540058001000a 0x157c27c808c803b 0x198408f85050aba))) (q (q (w 0x9c452889103d2 0xec44c402189c6 0x840bf888503d2 0x82c4258c448043) (w 0xb043d985950b82 0x19840fa80c90c5e 0x15ec01388a503d2 0x40403182ce8047)) (q (w 0xe6c40f87b90416 0x32416086ab0406 0x7a4330806703ea 0x166c27180e10af6) (w 0x38401080230026 0x540068001027e 0x14a009c01d0016 0x31dc14b401d80ce))))) (q (q (q (q (w 0x10400e87c91882 0x5c400680150026 0x10a006c00b0002 0x4471803b0342) (w 0x9c46d88dd1166 0x1402a87d1068a 0x4e0058017001a 0xbc00982730019)) (q (w 0x3600683690016 0x144708273047d 0xec46a4013801a 0x4c3ed81e311fe) (w 0x6000800b001a 0x400285e70145 0x2c0a580708017 0x2005c0050002))) (q (q (w 0xebc405400d86ea 0x2fe4282850d0c96 0x2214456891f1292 0x228c25b81ed0e42) (w 0x2c27180e10946 0x4e013800d114a 0x340098acf113d 0x197c456400d8002)) (q (w 0x36000800d0ca2 0x2420883ef0845 0x121c01b800300fe 0x9c01e83af0022) (w 0x9cc006400382b2 0x141c0c540098016 0x37c4ac825a8017 0x2400c8027102e)))) (q (q (q (w 0x2b3c3e7400d800a 0x60a008c0010012 0x146c32e8af10e76 0x4bc0f1865d0aba) (w 0x1f72009c1e30196 0x33d42a140158012 0x5e38e840b0a8a 0xfac2e58c9f0259)) (q (w 0xfe406987c6803b 0x5c3de87c10006 0x1d0407389011076 0xa40a082ef0e5e) (w 0x189c3e787d70946 0x5432880270faa 0x179c02787c9003a 0x1400480190002))) (q (q (w 0x42407384568043 0x1434662869509fe 0x20d43de800b8016 0x8419b81810006) (w 0x1f5c251807b003a 0x9c3ea86270f9e 0x179c02787c906d2 0x194400280090032)) (q (w 0x1f3c5678001002a 0x5a001c0090002 0x1d0401c89010f82 0x128c00e81410e5e) (w 0x46c2cc820b0c4e 0xda400183430fae 0x42f3804f0f92 0x9c3ea80050032)))))) (q (q (q (q (q (w 0x1ea001c0090052 0x1400480030022 0x7c62780528007 0x1aa008c0090002) (w 0x1d04067832b1076 0x207a00ac14105de 0x8143a080071076 0x21c1b4883d0292)) (q (w 0x235c00a83371132 0x6400180010066 0x1e00880050012 0x3c07a8cc5103d) (w 0x1c067832b02a6 0x4425188d7010e 0x9431380030066 0x1e00280090032))) (q (q (w 0xe43e08b75002d 0x3e31385991202 0xbbc3978741004a 0x1c1a1820b0282) (w 0x7425180290bce 0xc00080330022 0x1e00280090032 0x11641fc80d31115)) (q (w 0x20ec00b88110f82 0x1cbc3a080e71202 0xa42f3814105de 0xcc008801d0946) (w 0x764467862711a2 0xc00080070ca2 0x140048019004e 0x20440da800a802b)))) (q (q (q (w 0x5419b888b08b2 0x76446788d10c4e 0x741b484a3004e 0x6400180330022) (w 0x1c32880050012 0x11240fc400b8002 0x205c3d985a90936 0x3c3288027119e)) (q (w 0x1d0409688bb07d2 0xbbc0e487010e5e 0xd0c105813b0282 0xda400e80070016) (w 0x42f380330022 0x2400c84a30052 0x7a003c003000a 0x432e8009131a))) (q (q (w 0xc2c003400b800e 0x1974009400f8002 0x15ec604811a8027 0x640058369032e) (w 0x3c00980050012 0x26340008003000e 0xe00080070cba 0x1400484e10031)) (q (w 0xc2c03d40078006 0x2400c800109c2 0x280a005c003000a 0x400586510012) (w 0x233c155800c801f 0x441b480c1004e 0x14004800700f6 0x134000800f0016))))) (q (q (q (w 0x304008801906d2 0x2c00280090006 0x313c46740038002 0x115c1d9400d804e) (w 0x5cc0af815b02ba 0x1ab4408811d034e 0x1ba422c89bf0e4a 0xfb41f586e10dce)) (q (w 0x30244458137093e 0xd0c01488d10fe2 0x1ec009801106d2 0x2400c8627000e) (w 0x342cc8563000a 0x3c00580030182 0x40058c4f0002 0x36))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h42 h46 h50 h62 h63 h64 h92 h108 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),Z1797,Z2894⟩,⟨⟨Z184,(R Z4046 u90 90),Z184,Z184⟩,Z1076,Z2031,Z3341⟩,⟨Z519,Z1231,(R (R Z2380 u106 106) u126 126),Z3615⟩,⟨Z722,Z1554,Z2618,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R Z1866 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z331,Z4069,Z331,Z331⟩,(R u21 Z1131 21),Z2061,Z3437⟩,⟨Z544,Z1362,Z2414,Z3707⟩,⟨Z777,Z1588,Z2679,Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,Z983,Z1905,Z3245⟩,⟨⟨(R u1 Z408 1),Z4094,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2175,Z3501⟩,⟨Z586,Z1402,Z2444,Z3759⟩,⟨Z793,(R Z1630 u64 64),(R u62 (R u50 Z2764 50) 62),Z3921⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,Z1034,(R u101 Z1985 101),(R u124 Z3309 124)⟩,⟨⟨(R u42 Z475 42),Z4129,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1215,(R u42 Z2224 42),Z3563⟩,⟨(R Z639 u5 5),(R u62 Z1507 62),(R Z2487 u108 108),Z3791⟩,⟨Z815,(R u37 (R u1 Z1677 1) 37),Z2855,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z896 50),Z1808,Z2907⟩,⟨⟨Z190,Z4052,Z190,Z190⟩,(R u21 Z1081 21),Z2045,Z3372⟩,⟨Z525,(R u57 Z1245 57),Z2386,Z3620⟩,⟨Z736,Z1561,Z2639,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3985,(R u65 Z65 65),(R u65 Z65 65)⟩,Z955,(R Z1870 u108 108),(R u57 Z3014 57)⟩,⟨⟨(R Z352 u69 69),Z4074,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z3452⟩,⟨Z548,Z1366,Z2418,Z3713⟩,⟨Z781,Z1595,(R u124 Z2690 124),Z3903⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,Z990,(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),(R Z4102 u63 63),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,Z2192,Z3510⟩,⟨Z590,Z1411,(R Z2460 u64 64),Z3763⟩,⟨Z797,Z1641,(R u62 Z2768 62),Z3925⟩⟩,⟨⟨⟨Z172,Z4030,Z172,Z172⟩,(R Z1040 u92 92),(R u101 Z1995 101),Z3319⟩,⟨⟨Z480,Z4136,Z480,Z480⟩,Z1219,Z2276,Z3569⟩,⟨Z648,(R u62 Z1513 62),(R u50 Z2557 50),Z3825⟩,⟨Z819,Z1712,Z2862,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3969 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z903 50),Z1817,(R u57 Z2919 57)⟩,⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1104 85),Z2050,Z3410⟩,⟨Z531,Z1302,Z2395,Z3661⟩,⟨Z749,(R Z1579 u63 63),(R (R Z2644 u113 113) u123 123),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z962,(R u101 Z1891 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z386,(R Z4080 u36 36),Z386,Z386⟩,(R u85 Z1158 85),(R u42 Z2126 42),Z3460⟩,⟨Z555,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2425,Z3719⟩,⟨Z785,Z1599,(R Z2696 u114 114),Z3909⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u63 63),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1010,(R u101 Z1936 101),(R u124 Z3295 124)⟩,⟨⟨Z462,(R Z4108 u36 36),Z462,Z462⟩,Z1197,Z2196,Z3519⟩,⟨(R (R Z614 u92 92) u108 108),(R u21 Z1467 21),Z2471,Z3778⟩,⟨Z807,(R Z1654 u92 92),Z2812,Z3930⟩⟩,⟨⟨⟨Z176,(R Z4036 u90 90),Z176,Z176⟩,(R u85 Z1061 85),(R u101 Z1999 101),Z3325⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4149,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1223,(R u101 Z2304 101),Z3575⟩,⟨Z671,(R u62 Z1518 62),(R (R u50 Z2565 50) u58 58),Z3829⟩,⟨Z823,(R (R Z1762 u106 106) u114 114),(R Z2881 u64 64),(R Z3949 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3975,(R u1 Z36 1),(R u1 Z36 1)⟩,Z936,Z1851,(R u57 Z2923 57)⟩,⟨⟨Z289,(R Z4064 u63 63),Z289,Z289⟩,(R u85 Z1109 85),Z2055,Z3432⟩,⟨Z539,(R Z1312 u58 58),Z2409,Z3670⟩,⟨Z772,Z1584,(R u50 Z2651 50),Z3895⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,Z971,(R u101 Z1896 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z403,Z4086,Z403,Z403⟩,(R u85 Z1168 85),(R (R u42 Z2141 42) u58 58),Z3467⟩,⟨Z559,Z1396,Z2430,Z3735⟩,⟨Z789,Z1617,(R u37 (R u21 Z2720 21) 37),(R Z3917 u63 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1015,(R u37 Z1960 37),Z3299⟩,⟨⟨Z471,Z4124,Z471,Z471⟩,Z1202,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3525⟩,⟨Z618,Z1500,(R Z2482 u108 108),Z3784⟩,⟨Z811,(R Z1658 u92 92),Z2840,Z3935⟩⟩,⟨⟨⟨Z180,(R Z4041 u90 90),Z180,Z180⟩,(R u85 Z1066 85),Z2020,Z3333⟩,⟨⟨Z515,Z4155,Z515,Z515⟩,Z1227,Z2359,Z3608⟩,⟨Z716,Z1540,Z2610,Z3833⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R Z2885 u64 64),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3962,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),Z1799,Z2895⟩,⟨⟨Z185,(R (R Z4049 u63 63) u90 90),Z185,Z185⟩,(R u21 Z1077 21),(R Z2034 u36 36),Z3351⟩,⟨Z520,Z1232,(R (R Z2381 u106 106) u126 126),Z3616⟩,⟨Z723,Z1556,Z2626,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,Z1867,(R u57 Z2928 57)⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,(R u21 Z1133 21),(R u57 (R u42 Z2067 42) 57),Z3439⟩,⟨Z545,Z1363,Z2415,Z3708⟩,⟨Z778,Z1589,(R u124 Z2681 124),Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,Z985,(R u37 Z1906 37),Z3246⟩,⟨⟨(R u1 Z421 1),Z4095,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1187,Z2179,Z3505⟩,⟨Z587,Z1405,(R (R Z2456 u46 46) u64 64),Z3760⟩,⟨Z794,(R Z1631 u64 64),(R u50 Z2765 50),Z3922⟩⟩,⟨⟨⟨Z158,Z4027,Z158,Z158⟩,(R Z1036 u92 92),(R u101 Z1986 101),(R Z3314 u126 126)⟩,⟨⟨Z476,(R Z4132 u63 63),Z476,Z476⟩,Z1216,(R u42 Z2227 42),Z3564⟩,⟨(R Z644 u5 5),(R u62 Z1510 62),(R u57 (R u50 Z2490 50) 57),Z3792⟩,⟨Z816,(R u37 (R u1 Z1678 1) 37),Z2856,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z898 50),Z1811,Z2908⟩,⟨⟨Z247,(R Z4053 u36 36),Z247,Z247⟩,(R u21 Z1082 21),Z2046,Z3380⟩,⟨Z528,(R u57 Z1248 57),Z2387,Z3644⟩,⟨Z743,Z1565,(R (R Z2641 u113 113) u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,(R u37 (R Z1888 u5 5) 37),(R u57 Z3015 57)⟩,⟨⟨Z353,Z4075,Z353,Z353⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z3454⟩,⟨Z550,Z1367,Z2420,Z3715⟩,⟨Z782,Z1596,(R u124 Z2691 124),Z3905⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,Z991,(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4104 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,Z2193,Z3512⟩,⟨Z591,(R u21 Z1449 21),(R (R Z2461 u46 46) u64 64),Z3764⟩,⟨Z804,Z1642,(R u62 (R u50 Z2770 50) 62),Z3926⟩⟩,⟨⟨⟨Z173,(R Z4033 u63 63),Z173,Z173⟩,(R Z1041 u92 92),(R u101 Z1996 101),Z3321⟩,⟨⟨Z486,Z4137,Z486,Z486⟩,Z1220,(R u37 Z2290 37),Z3570⟩,⟨Z651,Z1514,(R u50 Z2560 50),Z3826⟩,⟨Z820,(R u50 (R u42 Z1729 42) 50),Z2871,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,Z1847,(R u57 Z2920 57)⟩,⟨⟨Z284,Z4059,Z284,Z284⟩,(R u85 Z1105 85),Z2051,Z3412⟩,⟨Z532,Z1305,Z2400,Z3663⟩,⟨Z760,Z1580,(R (R Z2646 u113 113) u123 123),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,(R u101 Z1892 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z398,Z4083,Z398,Z398⟩,(R u85 Z1159 85),(R u42 Z2132 42),Z3462⟩,⟨Z556,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2426,Z3721⟩,⟨Z786,Z1603,(R u37 (R u21 Z2710 21) 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4017 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1011,(R u101 Z1940 101),(R u124 Z3296 124)⟩,⟨⟨(R u42 Z463 42),(R Z4109 u36 36),(R u42 Z463 42),(R u42 Z463 42)⟩,Z1199,Z2214,Z3521⟩,⟨(R (R Z615 u92 92) u108 108),(R u85 Z1475 85),Z2475,Z3780⟩,⟨Z808,(R Z1655 u92 92),Z2813,Z3931⟩⟩,⟨⟨⟨Z177,(R Z4037 u90 90),Z177,Z177⟩,(R u85 Z1062 85),(R u101 Z2000 101),Z3327⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4150,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,Z1224,(R u101 Z2311 101),Z3577⟩,⟨(R Z694 u46 46),(R u62 Z1519 62),(R (R u50 Z2566 50) u58 58),Z3830⟩,⟨Z827,(R (R Z1763 u106 106) u114 114),Z2882,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,Z1854,(R u57 Z2924 57)⟩,⟨⟨(R Z298 u69 69),Z4065,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1110 85),Z2056,Z3433⟩,⟨Z541,(R Z1313 u58 58),Z2411,Z3689⟩,⟨Z773,Z1585,Z2654,Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3997,(R u1 Z91 1),(R u1 Z91 1)⟩,Z972,(R u101 Z1898 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z404,Z4089,Z404,Z404⟩,(R u85 Z1169 85),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3488⟩,⟨Z560,Z1397,Z2432,Z3752⟩,⟨Z790,Z1627,(R u101 (R u85 Z2736 85) 101),Z3918⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,Z1021,(R u37 Z1961 37),Z3300⟩,⟨⟨(R u42 Z472 42),Z4126,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1205,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3545⟩,⟨Z619,Z1501,(R Z2483 u108 108),Z3786⟩,⟨Z812,Z1659,Z2841,Z3936⟩⟩,⟨⟨⟨Z181,(R Z4043 u90 90),Z181,Z181⟩,(R u85 Z1068 85),Z2021,Z3337⟩,⟨⟨Z516,(R Z4160 u63 63),Z516,Z516⟩,Z1228,Z2370,Z3610⟩,⟨Z718,(R (R Z1548 u90 90) u126 126),Z2613,Z3835⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),Z2891,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,Z1800,Z2905⟩,⟨⟨Z186,Z4050,Z186,Z186⟩,(R u21 Z1078 21),Z2042,Z3352⟩,⟨Z521,(R u57 Z1239 57),Z2382,Z3618⟩,⟨Z724,Z1558,Z2627,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3983 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z953,(R Z1868 u108 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z335,Z4072,Z335,Z335⟩,(R u21 Z1140 21),(R u57 (R u42 Z2070 42) 57),Z3445⟩,⟨Z546,Z1364,Z2416,Z3710⟩,⟨Z779,Z1591,(R u124 Z2682 124),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,Z988,(R u37 Z1908 37),Z3247⟩,⟨⟨Z429,Z4096,Z429,Z429⟩,Z1189,Z2188,Z3508⟩,⟨Z588,Z1406,(R (R Z2458 u46 46) u64 64),Z3761⟩,⟨Z795,(R Z1632 u64 64),(R u50 Z2766 50),(R Z3923 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4028,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1037 u92 92),(R u101 Z1987 101),Z3317⟩,⟨⟨(R u42 Z478 42),Z4134,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1217,Z2230,Z3566⟩,⟨Z645,Z1511,(R u50 Z2551 50),Z3821⟩,⟨Z817,(R u101 (R u65 Z1692 65) 101),Z2858,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z899 50),Z1813,Z2910⟩,⟨⟨Z261,Z4055,Z261,Z261⟩,(R u21 Z1083 21),Z2048,Z3401⟩,⟨Z529,(R u57 Z1251 57),Z2389,Z3645⟩,⟨Z747,Z1570,(R (R Z2642 u113 113) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,Z957,(R u101 Z1889 101),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨Z372,(R Z4078 u63 63),Z372,Z372⟩,(R u85 Z1156 85),(R u42 Z2119 42),Z3456⟩,⟨Z551,Z1384,Z2421,Z3716⟩,⟨Z783,Z1597,Z2692,(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,Z992,(R u101 Z1934 101),(R Z3261 u125 125)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4105 u36 36),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1194,Z2194,Z3515⟩,⟨(R Z612 u92 92),(R u21 Z1461 21),Z2465,Z3775⟩,⟨Z805,Z1652,(R u62 (R u50 Z2771 50) 62),Z3927⟩⟩,⟨⟨⟨Z174,(R Z4034 u90 90),Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z3322⟩,⟨⟨Z496,(R Z4140 u63 63),Z496,Z496⟩,Z1221,(R u37 Z2296 37),Z3572⟩,⟨(R Z669 u69 69),(R u62 Z1515 62),(R (R u50 Z2562 50) u58 58),Z3827⟩,⟨Z821,(R u50 (R u42 Z1732 42) 50),Z2875,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,Z1848,(R u57 Z2921 57)⟩,⟨⟨Z287,Z4060,Z287,Z287⟩,(R u85 Z1107 85),Z2052,Z3424⟩,⟨Z533,(R Z1310 u58 58),(R Z2406 u63 63),Z3665⟩,⟨Z766,Z1582,Z2647,Z3879⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,Z969,(R u101 Z1894 101),(R u62 Z3167 62)⟩,⟨⟨Z400,Z4084,Z400,Z400⟩,(R u85 Z1166 85),(R (R (R u42 Z2138 42) u46 46) u58 58),Z3463⟩,⟨Z557,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2427,Z3722⟩,⟨Z787,Z1605,(R u37 (R u21 Z2716 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1013,Z1958,(R u124 Z3297 124)⟩,⟨⟨Z465,(R Z4110 u36 36),Z465,Z465⟩,Z1200,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3522⟩,⟨(R (R Z616 u92 92) u108 108),(R u85 Z1481 85),Z2476,Z3782⟩,⟨Z809,Z1656,(R Z2830 u63 63),Z3933⟩⟩,⟨⟨⟨Z178,(R (R Z4038 u36 36) u90 90),Z178,Z178⟩,(R u85 Z1064 85),Z2011,Z3328⟩,⟨⟨Z512,(R Z4153 u63 63),Z512,Z512⟩,Z1225,(R u101 Z2317 101),Z3578⟩,⟨(R Z697 u46 46),(R u62 Z1520 62),(R (R u50 Z2567 50) u58 58),Z3831⟩,⟨Z828,Z1765,(R Z2883 u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3977,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,Z1863,(R u57 Z2925 57)⟩,⟨⟨Z308,Z4066,Z308,Z308⟩,Z1129,Z2057,Z3434⟩,⟨Z542,(R Z1314 u58 58),Z2412,Z3691⟩,⟨Z774,Z1586,(R u50 Z2660 50),Z3897⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R u1 Z92 1),(R u1 Z92 1)⟩,Z980,(R u101 Z1901 101),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z405,Z4090,Z405,Z405⟩,(R u85 Z1170 85),(R (R (R u42 Z2143 42) u46 46) u58 58),Z3491⟩,⟨Z564,Z1399,Z2434,Z3756⟩,⟨Z791,(R Z1628 u64 64),(R u101 (R u85 Z2742 85) 101),Z3919⟩⟩,⟨⟨⟨Z146,(R Z4022 u36 36),Z146,Z146⟩,Z1022,(R u37 Z1969 37),(R u124 Z3307 124)⟩,⟨⟨Z473,Z4127,Z473,Z473⟩,Z1213,(R (R Z2221 u108 108) u123 123),Z3546⟩,⟨Z621,Z1503,(R Z2484 u108 108),Z3787⟩,⟨Z813,(R u37 (R u1 Z1666 1) 37),Z2849,(R Z3939 u63 63)⟩⟩,⟨⟨⟨Z182,(R Z4044 u90 90),Z182,Z182⟩,(R u85 Z1073 85),Z2025,Z3339⟩,⟨⟨Z517,(R Z4161 u63 63),Z517,Z517⟩,Z1229,(R (R Z2376 u106 106) u126 126),Z3613⟩,⟨Z719,(R (R Z1551 u90 90) u126 126),Z2615,Z3837⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),Z2892,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3964 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z1801,Z2906⟩,⟨⟨Z187,Z4051,Z187,Z187⟩,(R u21 Z1080 21),Z2043,Z3359⟩,⟨Z522,(R u57 Z1242 57),Z2383,Z3619⟩,⟨Z734,Z1559,Z2630,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3984 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R Z1869 u108 108),(R u57 Z3013 57)⟩,⟨⟨(R Z349 u69 69),Z4073,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),(R u57 (R u42 Z2074 42) 57),Z3446⟩,⟨Z547,Z1365,Z2417,Z3712⟩,⟨Z780,Z1592,Z2683,Z3902⟩⟩,⟨⟨⟨Z113,Z4006,Z113,Z113⟩,Z989,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),(R Z4101 u63 63),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,Z2191,Z3509⟩,⟨Z589,Z1408,(R (R Z2459 u46 46) u64 64),Z3762⟩,⟨Z796,Z1640,(R u62 Z2767 62),Z3924⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4029,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1039 u92 92),(R u101 Z1988 101),Z3318⟩,⟨⟨(R u42 Z479 42),Z4135,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1218,(R u42 Z2236 42),Z3568⟩,⟨Z647,Z1512,(R u50 Z2553 50),Z3823⟩,⟨Z818,(R u101 (R u65 Z1698 65) 101),Z2859,(R Z3944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u50 Z901 50),Z1814,Z2911⟩,⟨⟨Z262,Z4056,Z262,Z262⟩,(R u85 Z1103 85),Z2049,Z3408⟩,⟨Z530,Z1300,Z2391,Z3651⟩,⟨Z748,(R Z1577 u63 63),(R Z2643 u113 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,Z959,(R u101 Z1890 101),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z383,(R Z4079 u36 36),Z383,Z383⟩,(R u85 Z1157 85),(R u42 Z2121 42),Z3458⟩,⟨Z554,(R (R Z1388 u89 89) u92 92),Z2424,Z3718⟩,⟨Z784,Z1598,(R u124 Z2693 124),Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4015 u63 63),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1000,(R u101 Z1935 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z459,(R Z4107 u36 36),Z459,Z459⟩,Z1195,Z2195,Z3517⟩,⟨(R Z613 u108 108),(R u21 Z1462 21),Z2469,Z3776⟩,⟨Z806,(R Z1653 u92 92),Z2806,(R Z3928 u36 36)⟩⟩,⟨⟨⟨Z175,(R Z4035 u90 90),Z175,Z175⟩,(R u85 Z1060 85),(R u101 Z1998 101),Z3323⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4148,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,Z1222,(R Z2299 u46 46),Z3574⟩,⟨(R Z670 u69 69),(R u62 Z1516 62),(R (R u50 Z2563 50) u58 58),Z3828⟩,⟨Z822,Z1751,(R Z2880 u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,(R (R Z934 u90 90) u114 114),Z1850,(R u57 Z2922 57)⟩,⟨⟨Z288,Z4061,Z288,Z288⟩,(R u85 Z1108 85),Z2054,Z3427⟩,⟨Z534,(R Z1311 u58 58),(R Z2408 u63 63),Z3668⟩,⟨Z767,Z1583,(R u50 Z2648 50),Z3881⟩⟩,⟨⟨⟨Z88,(R Z3993 u36 36),Z88,Z88⟩,Z970,(R u101 Z1895 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z401,Z4085,Z401,Z401⟩,(R u85 Z1167 85),(R (R (R u42 Z2140 42) u46 46) u58 58),Z3465⟩,⟨Z558,Z1395,Z2428,Z3724⟩,⟨Z788,Z1606,(R u37 (R u21 Z2719 21) 37),Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1014,(R u37 Z1959 37),Z3298⟩,⟨⟨(R u42 Z469 42),(R (R Z4113 u36 36) u63 63),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1201,(R (R Z2218 u105 105) u108 108),Z3524⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1496 u89 89) u125 125),Z2481,Z3783⟩,⟨Z810,(R Z1657 u92 92),Z2837,Z3934⟩⟩,⟨⟨⟨Z179,(R Z4040 u90 90),Z179,Z179⟩,(R u85 Z1065 85),Z2019,Z3331⟩,⟨⟨Z513,Z4154,Z513,Z513⟩,Z1226,(R (R Z2325 u105 105) u125 125),Z3579⟩,⟨Z715,Z1529,Z2594,Z3832⟩,⟨Z830,Z1782,(R Z2884 u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3980 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,Z944,(R Z1865 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z309,(R Z4067 u36 36),Z309,Z309⟩,(R u21 Z1130 21),Z2058,Z3436⟩,⟨Z543,Z1341,Z2413,Z3696⟩,⟨Z775,Z1587,(R u124 Z2678 124),Z3898⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3999,(R u1 Z99 1),(R u1 Z99 1)⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,(R u85 Z1171 85),Z2170,Z3500⟩,⟨Z565,Z1400,Z2435,Z3758⟩,⟨Z792,(R Z1629 u64 64),Z2753,Z3920⟩⟩,⟨⟨⟨Z149,Z4024,Z149,Z149⟩,Z1025,(R u37 Z1970 37),(R u124 Z3308 124)⟩,⟨⟨(R u42 Z474 42),Z4128,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1214,(R (R Z2222 u105 105) u123 123),Z3547⟩,⟨Z622,(R u62 Z1504 62),(R Z2486 u108 108),Z3789⟩,⟨Z814,(R u37 (R u1 Z1672 1) 37),Z2850,Z3940⟩⟩,⟨⟨⟨Z183,(R Z4045 u90 90),Z183,Z183⟩,(R u85 (R Z1075 u69 69) 85),Z2026,Z3340⟩,⟨⟨Z518,(R Z4164 u63 63),Z518,Z518⟩,Z1230,(R (R Z2378 u106 106) u126 126),Z3614⟩,⟨Z720,Z1553,Z2616,Z3841⟩,⟨(R u21 (R u1 Z849 1) 21),Z1796,Z2893,(R Z3960 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
