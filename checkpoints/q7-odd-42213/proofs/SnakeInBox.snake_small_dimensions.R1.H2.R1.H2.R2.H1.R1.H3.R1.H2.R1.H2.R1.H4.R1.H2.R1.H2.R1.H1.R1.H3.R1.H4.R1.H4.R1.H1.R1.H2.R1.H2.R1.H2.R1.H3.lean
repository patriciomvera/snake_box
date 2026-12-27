import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2741951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683715) (lf 57349) (lf 57349)) (lf 1417379) (lf 1044949476249747652) (lf 8389615707)) (node (lf 918828892453707908) (lf 132503030800529) (lf 6107586579) (lf 3277117)) (node (lf 87421711769747) (lf 4228358203) (lf 1153045214430625952) (lf 10603487262)) (node (lf 1351717) (lf 140200686117039) (lf 139104396091621) (lf 131952670539816))) (node (node (node (lf 1089541) (lf 1736811) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 1794243) (lf 139104060407996)) (node (lf 7674638247921714299016) (lf 4279914871868140847124) (lf 14967070875) (lf 3293515)) (node (lf 86322065875085) (lf 33538661785629) (lf 1892455) (lf 131951999451166)) (node (lf 125906229502117) (lf 106115557105825) (lf 69826438291503) (lf 138550545711156))) (node (node (node (lf 2617319431) (lf 1925344) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 1695823) (lf 141304358772929)) (node (lf 117110136283283) (lf 12416639127) (lf 123709890863261) (lf 3219847)) (node (lf 122606218076311) (lf 139101174472877) (lf 7584161893) (lf 1638563)) (node (lf 96218610196615) (lf 1614019) (lf 508967238012370992) (lf 12885450816))) (node (node (node (lf 2751602697) (lf 17046683755) (lf 2751602697) (lf 2751602697)) (lf 62125695639569) (lf 62127843434513) (lf 3178789)) (node (lf 118208171532435) (lf 4362543157) (lf 123710025162911) (lf 10469269532)) (node (lf 106113677910173) (lf 69823350956063) (lf 893035) (lf 16912449571)) (node (lf 101716168319113) (lf 1468216364241534982) (lf 1007667) (lf 1736899)))) (node (node (node (node (lf 548883) (lf 1835208) (lf 548883) (lf 548883)) (lf 1532079) (lf 1044949476249731208) (lf 2072701)) (node (lf 96217938927759) (lf 3691421747) (lf 14765695124) (lf 3350935)) (node (lf 120407060603027) (lf 12685107355) (lf 59930162274341) (lf 100066161770526)) (node (lf 55528894308389) (lf 9371806279240076607646) (lf 139104396091565) (lf 105565196386356))) (node (node (node (lf 4630814725) (lf 17047388286) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 6241787981) (lf 69827243532351)) (node (lf 5570207763) (lf 846777897163456660) (lf 68725718491165) (lf 3178845)) (node (lf 8117414157133615939732) (lf 95507501207548606221221916) (lf 495453140528414790) (lf 11275624488)) (node (lf 8412526040113556504708) (lf 141300197695649) (lf 132507192058031) (lf 13087719478))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 6375989319) (lf 141303419248833)) (node (lf 117110136283269) (lf 35737953558581) (lf 139103053717661) (lf 105562780467216)) (node (lf 8191210140627843104910) (lf 139100905971869) (lf 128108608659657) (lf 1753251)) (node (lf 127004935774343) (lf 117111747322053) (lf 141303419363561) (lf 14362869824))) (node (node (node (lf 110510650499205) (lf 139654889193596) (lf 110510650499205) (lf 110510650499205)) (lf 91882494582086001678942224) (lf 114912858284177) (lf 3227943)) (node (lf 819742003734659206) (lf 4362543145) (lf 122610245099679) (lf 100066027552796)) (node (lf 123705863938193) (lf 69823216672799) (lf 1941739) (lf 98967321215016)) (node (lf 128105521160329) (lf 127008023060679) (lf 958565) (lf 1835203)))) (node (node (node (node (lf 1335429) (lf 1925320) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 563017031415988284)) (node (lf 783713206245908614) (lf 3691405331) (lf 14967038103) (lf 3342661)) (node (lf 981871590655615122) (lf 33539064504349) (lf 4280131069392286416932) (lf 13423067166)) (node (lf 88253503491431971867082756) (lf 2398355985748246003744) (lf 9298226494919463764140) (lf 14228553780))) (node (node (node (lf 13221568645) (lf 1753195) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 7315628109) (lf 69827176415294)) (node (lf 84672462880915) (lf 103366241058964) (lf 123709890977949) (lf 3318163)) (node (lf 52229017165847) (lf 139101174472891) (lf 1071984270166769830) (lf 12215148598)) (node (lf 30239321546759) (lf 9445602264933595480224) (lf 131407143362735) (lf 15033876534))) (node (node (node (lf 13355835527) (lf 139653278580836) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 14027448519) (lf 3227907)) (node (lf 954862087519248516) (lf 35737953558569) (lf 69825364451359) (lf 14362476560)) (node (lf 35736342749213) (lf 1564735) (lf 132506789388489) (lf 15302156388)) (node (lf 8486322024707295297670) (lf 117111478853765) (lf 9445818464107210014896) (lf 12885778496))) (node (node (lf 900799099506311300) (lf 132504104607919) (lf 132505178579145) (lf 3260715)) (node (lf 2214780949) (lf 106115288719541) (lf 9371950412022486253726) (lf 13423050780)) (node (lf 1008894837821505680) (lf 96114251522628260181950494) (lf 62129722662989) (lf 13423149096)) (node (lf 8560118005452542083208) (lf 8486430125394151096454) (lf 7852564533) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 1753300) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 1925325) (lf 139104127525053)) (node (lf 2951695233922430500872) (lf 2213861519564692815892) (lf 6376087635) (lf 3342663)) (node (lf 3394471143134332141588) (lf 35738221977629) (lf 129757943210148) (lf 125354929586206)) (node (lf 125905692598437) (lf 292766964886405152) (lf 62129856897071) (lf 126455917625396))) (node (node (node (lf 13221666949) (lf 17047404670) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 14832738501) (lf 141304359002337)) (node (lf 3557007381) (lf 279253966913945622) (lf 123709890928845) (lf 3285391)) (node (lf 88521357615255) (lf 106115557138605) (lf 57731273498665) (lf 1597475)) (node (lf 56628540137479) (lf 565315) (lf 62129856946257) (lf 15772074038))) (node (node (node (lf 1140924423) (lf 139653412798566) (lf 1140924423) (lf 1140924423)) (lf 62125695672361) (lf 13893165199) (lf 3326211)) (node (lf 3691175943) (lf 3825655849) (lf 140202833862875) (lf 131951059927056)) (node (lf 2214830097) (lf 35738356211759) (lf 1080992019110461640) (lf 1335403)) (node (lf 3837174991453258285064) (lf 125908377182341) (lf 9445818463007429755056) (lf 139650862661696))) (node (node (lf 9887797121271134789636) (lf 132504104607917) (lf 123709085524113) (lf 3309873)) (node (lf 252219172795351048) (lf 105565532897460) (lf 1013431976714698912) (lf 126454307012636)) (node (lf 417827) (lf 106115691372719) (lf 68726792429645) (lf 125355600674856)) (node (lf 385059) (lf 114912455614601) (lf 1892567) (lf 16107044931))))) (node (node (node (node (node (lf 155653) (lf 17047249022) (lf 155653) (lf 155653)) (lf 1532077) (lf 936859236700815496) (lf 8389615675)) (node (lf 1171471) (lf 132504104607889) (lf 1522266157645053970) (lf 3211583)) (node (lf 102815008792731) (lf 4094124083) (lf 6913040483) (lf 10940039198)) (node (lf 29140078370853) (lf 140200686117023) (lf 132507057823949) (lf 138549740404776))) (node (node (node (lf 2483101701) (lf 1925332) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 1925339) (lf 1153060608667254972)) (node (lf 7674638256168252850316) (lf 103916265447573) (lf 122060556427418) (lf 3342667)) (node (lf 103914386186381) (lf 68723570810925) (lf 61029942616103) (lf 138549069316126)) (node (lf 125906229436549) (lf 141300197728433) (lf 110620845065368920025317422) (lf 139650057355316))) (node (node (node (lf 2617434119) (lf 16107962480) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 5436465223) (lf 141304224686305)) (node (lf 99516339626117) (lf 12282290327) (lf 139103322218653) (lf 86871082516496)) (node (lf 7010483411371519295630) (lf 139101174472861) (lf 62129454227497) (lf 1736739)) (node (lf 127005338443943) (lf 1630403) (lf 508966138500743216) (lf 13087801408))) (node (node (node (lf 92918464454791) (lf 17047576702) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446929) (lf 1513254010252525584) (lf 3227941)) (node (lf 100615985488007) (lf 3825639465) (lf 140202833862863) (lf 10940022812)) (node (lf 123705863954589) (lf 69823216705591) (lf 909419) (lf 16912769148)) (node (lf 101716705222793) (lf 118211393167559) (lf 811059) (lf 1753155)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302459492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 647245) (lf 68726792364093)) (node (lf 113810124972175) (lf 3959857203) (lf 14295793812) (lf 3178821)) (node (lf 120407194820755) (lf 1548349) (lf 4280131071041755430980) (lf 105563719991326)) (node (lf 55528088969221) (lf 1581121) (lf 139104127590605) (lf 12080144436))) (node (node (node (lf 9463472261) (lf 1835222) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 7315529805) (lf 69826438225983)) (node (lf 10134659219) (lf 103366442524836) (lf 1567303803656044572) (lf 3211615)) (node (lf 8117414157133615939724) (lf 95509714830349899919622172) (lf 495453140528414758) (lf 12080021539)) (node (lf 1368103) (lf 7121298999747529801888) (lf 140203907735759) (lf 13423263798))) (node (node (node (lf 11208302727) (lf 15772450916) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 7449731143) (lf 1157564759124345024)) (node (lf 810733704834072708) (lf 31339772813353) (lf 139103053652125) (lf 13087408144)) (node (lf 8191210140627843072142) (lf 139100905906333) (lf 128108608659625) (lf 1835043)) (node (lf 100617059360903) (lf 125907840344261) (lf 132507057660081) (lf 15033958464))) (node (node (lf 110512261111941) (lf 91882494649641645491191824) (lf 132506252353743) (lf 3162411)) (node (lf 963857191810515078) (lf 4362543145) (lf 140202699612319) (lf 105563585773596)) (node (lf 123708011454621) (lf 69823216607263) (lf 1958123) (lf 100066832859176)) (node (lf 6789194545579406164104) (lf 118210990497927) (lf 958517) (lf 15301640259)))) (node (node (node (node (lf 1597573) (lf 16107765872) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 1695949) (lf 563017030879117372)) (node (lf 927837190414786694) (lf 92484965266054652776169490) (lf 122060220711062) (lf 3211591)) (node (lf 981886983952629915) (lf 68723570860085) (lf 4280131071041755185188) (lf 14228373534)) (node (lf 88255274378863047984037892) (lf 292768064666533936) (lf 1957999) (lf 14362771508))) (node (node (node (lf 11074117765) (lf 1925334) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 3984911095072614285324) (lf 69826371108926)) (node (lf 1220629) (lf 1499191) (lf 139103053766869) (lf 3342691)) (node (lf 2287540397372235497486) (lf 103916399665309) (lf 1908841) (lf 12885426211)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 9372026984762366017710) (lf 125356540198966))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 14966989007) (lf 3252619)) (node (lf 1237015) (lf 4362543159) (lf 69825364353055) (lf 15033565200)) (node (lf 2214846481) (lf 35738356244535) (lf 132506789388457) (lf 15435874339)) (node (lf 1384489) (lf 125907571875973) (lf 8892402629997261095088) (lf 15772155968))) (node (node (lf 15944059559941) (lf 132503030849681) (lf 132506252353741) (lf 3309867)) (node (lf 188437) (lf 101717107974313) (lf 123709890896033) (lf 14228357148)) (node (lf 1335331) (lf 106115691405495) (lf 62129722662957) (lf 14228455464)) (node (lf 8560118009301034123400) (lf 8486466157489704943750) (lf 2089191) (lf 1925187)))) (node (node (node (node (lf 1335443) (lf 1835220) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 1695939) (lf 140754468831452)) (node (lf 2951695242168969052168) (lf 4279914871868140961828) (lf 6376087579) (lf 3162443)) (node (lf 3394471143134332092428) (lf 68723839311925) (lf 1062977070777794724) (lf 126454441230366)) (node (lf 99517145063557) (lf 106115691421857) (lf 69826572574799) (lf 12080472116))) (node (node (node (lf 13221798021) (lf 15302656100) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 15906480325) (lf 141304359002305)) (node (lf 3556941829) (lf 252231819058266134) (lf 139103322218709) (lf 3342703)) (node (lf 88521357615247) (lf 106115557138589) (lf 7584161895) (lf 1335363)) (node (lf 88858040197222780681601030) (lf 581699) (lf 62129856946225) (lf 131953610063926))) (node (node (node (lf 2751537159) (lf 16107044971) (lf 2751537159) (lf 2751537159)) (lf 62126769446957) (lf 16040845519) (lf 3350935)) (node (lf 30238650327059) (lf 466999) (lf 123710025195679) (lf 138548129792016)) (node (lf 4362346525) (lf 35738356211743) (lf 1080992019110461608) (lf 1925283)) (node (lf 3837174995301750325256) (lf 8412634141899923931268) (lf 1007733) (lf 1638467))) (node (node (lf 86321394720901) (lf 132503030833297) (lf 132505178546321) (lf 3326257)) (node (lf 1269787) (lf 101717040857256) (lf 1153045214564941984) (lf 15771861020)) (node (lf 811043) (lf 106115691372703) (lf 68726792429613) (lf 126455112319016)) (node (lf 483363) (lf 128107132035269) (lf 1892535) (lf 16107724912))))) (node (node (node (node (node (lf 286725) (lf 1736904) (lf 286725) (lf 286725)) (lf 1925293) (lf 1044945627757707400) (lf 8523833435)) (node (lf 87420906365063) (lf 7084346957107568115856) (lf 121510330671253) (lf 3277119)) (node (lf 120407194837147) (lf 8254890043) (lf 106993846205060452603936802) (lf 92369580261406)) (node (lf 55528357437477) (lf 105015911309471) (lf 132507057823917) (lf 139649252048936))) (node (node (node (lf 2483200005) (lf 16107864176) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 1053962173398220994) (lf 2089087)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 1810525) (lf 3293521)) (node (lf 103914654638229) (lf 68723570810909) (lf 61029808365607) (lf 139648580960286)) (node (lf 6641602578041397330052) (lf 141300197728417) (lf 140203907735783) (lf 105565330604086))) (node (node (node (lf 4764917767) (lf 16913268860) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 6376005711) (lf 141304224686273)) (node (lf 117108525670533) (lf 855785096552431766) (lf 139103053717709) (lf 10939924496)) (node (lf 8191075032088930599054) (lf 103915996946589) (lf 7047258153) (lf 1736867)) (node (lf 100616656707719) (lf 1613893) (lf 132507192107241) (lf 13423345728))) (node (node (node (lf 110510650499207) (lf 138554572243056) (lf 110510650499207) (lf 110510650499207)) (lf 91880723694654925561987088) (lf 123709085573321) (lf 3309861)) (node (lf 118208171532423) (lf 3825639465) (lf 123710025097375) (lf 92369446043676)) (node (lf 123705863954577) (lf 69823216705567) (lf 876643) (lf 17046683683)) (node (lf 128105521225897) (lf 127007486189767) (lf 549502932790951986) (lf 1753283)))) (node (node (node (node (lf 1106053) (lf 15436677222) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 630851) (lf 563017031416119388)) (node (lf 113811198697607) (lf 3557187603) (lf 120960574849172) (lf 3195205)) (node (lf 120409073901723) (lf 35738222026805) (lf 4280131071041755430948) (lf 10603749406)) (node (lf 55528894341157) (lf 35738356260913) (lf 8855504637150434525356) (lf 13087703092))) (node (node (node (lf 10000343173) (lf 15302574180) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 6241755205) (lf 69827176546398)) (node (lf 10403094675) (lf 103366442524820) (lf 123709890978005) (lf 3244383)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 468430992672604198) (lf 12080930868)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 140203907735727) (lf 14228570166))) (node (node (node (lf 13355786375) (lf 131956697071716) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 5302181903) (lf 3162371)) (node (lf 954848892909928580) (lf 3825655861) (lf 9298167940976811278492) (lf 13422952464)) (node (lf 1318945) (lf 7084401006900703232156) (lf 132506789404873) (lf 1835171)) (node (lf 8486322024707362447522) (lf 112713432342661) (lf 141303419314353) (lf 125357211287616))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 123709085573265) (lf 3195179)) (node (lf 963870386419851410) (lf 532537) (lf 122609976598687) (lf 10469531676)) (node (lf 123708011454609) (lf 96111964126363120197550110) (lf 1941613) (lf 11274838056)) (node (lf 8560118009301034123428) (lf 127007083520135) (lf 8389566565) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 16913072252) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 1679555) (lf 4612235521360850026556)) (node (lf 927837191354310790) (lf 1482805) (lf 1794139) (lf 3227975)) (node (lf 981886983818403986) (lf 68723570860061) (lf 130307766132933) (lf 14362591262)) (node (lf 99517413531813) (lf 292768064666533920) (lf 69826572574823) (lf 15033860148))) (node (node (node (lf 13221601413) (lf 16107880560) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 14832771277) (lf 1153061708313116862)) (node (lf 1946329107) (lf 34638307581975) (lf 121510733455517) (lf 3342701)) (node (lf 3468267126628559306774) (lf 139100906021045) (lf 62129454243941) (lf 12886237248)) (node (lf 56627600613383) (lf 9445602263833815416992) (lf 9372022478413690945710) (lf 126456051843126))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 14966972615) (lf 3293443)) (node (lf 3691175955) (lf 4362543159) (lf 1576312102422429726) (lf 126453501706256)) (node (lf 4362346527) (lf 35738356244511) (lf 128108474212521) (lf 15436374118)) (node (lf 26940786663461) (lf 125908377247941) (lf 9445818464107209818288) (lf 131954281152576))) (node (node (lf 42333143965709) (lf 106114751766697) (lf 123709085556881) (lf 3326251)) (node (lf 270359) (lf 106115288719529) (lf 141302345474209) (lf 14362574876)) (node (lf 303139) (lf 106115691405471) (lf 68727060930637) (lf 14362673192)) (node (lf 8560118009301034107016) (lf 114912455614661) (lf 2089175) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 15302557796) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 1794255) (lf 140754468831420)) (node (lf 6493974569610265067656) (lf 4279914871868140961812) (lf 14967087323) (lf 3195211)) (node (lf 88521223397525) (lf 68723839311917) (lf 127558718357668) (lf 10604077086)) (node (lf 125906229469349) (lf 106115691323553) (lf 69826572574767) (lf 15772057652))) (node (node (node (lf 1105927) (lf 15436873830) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 13758931085) (lf 141304358904033)) (node (lf 99516339626131) (lf 279253966913847318) (lf 123709890928797) (lf 3252619)) (node (lf 105014166282395) (lf 139101174472885) (lf 62129454243881) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 680003) (lf 508967238281003088) (lf 138550679928886))) (node (node (node (lf 1140924421) (lf 16108052592) (lf 1140924421) (lf 1140924421)) (lf 35737416572945) (lf 8781650092566125265038) (lf 3244301)) (node (lf 10256632915856606773254) (lf 35737953542185) (lf 123710025162959) (lf 139647641436176)) (node (lf 35736342732817) (lf 69823350956087) (lf 1080992019110232232) (lf 16107044899)) (node (lf 3837174995301750308872) (lf 8412670172895966150788) (lf 958515) (lf 1638595))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 132506252353681) (lf 3227955)) (node (lf 32437673631771) (lf 105565532897448) (lf 9445746397716005126304) (lf 131951865233436)) (node (lf 1351843) (lf 140200686117047) (lf 110016824881924623630434348) (lf 11275165736)) (node (lf 10994736881380318609442) (lf 114912455598217) (lf 1761463) (lf 16912449603))))) (node (node (node (node (node (lf 286727) (lf 1753288) (lf 286727) (lf 286727)) (lf 1433763) (lf 1044949476249747592) (lf 8523833403)) (node (lf 113809185431687) (lf 8855301943827497320616) (lf 14765695172) (lf 3326271)) (node (lf 102814874558611) (lf 8254906427) (lf 1876069) (lf 98966650126366)) (node (lf 29139809902597) (lf 105015642808479) (lf 139104396091597) (lf 100067638165556))) (node (node (node (lf 4630683653) (lf 16913170556) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 1679437) (lf 69827243663423)) (node (lf 1204243) (lf 103915996881045) (lf 68725718605853) (lf 3227987)) (node (lf 103914386137229) (lf 68723570745373) (lf 61029808136231) (lf 11274616867)) (node (lf 8412490009117514285188) (lf 106115288670369) (lf 132507192058063) (lf 12214362166))) (node (node (node (lf 4765048839) (lf 17047486590) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 7449747535) (lf 141304224555201)) (node (lf 117110136348821) (lf 1515577) (lf 121510330736797) (lf 100065222246416)) (node (lf 8191210140627843104918) (lf 139100905971885) (lf 7584161833) (lf 1753123)) (node (lf 127005875314855) (lf 1459208065340948484) (lf 132507192107217) (lf 14228652096))) (node (node (node (lf 110512261111943) (lf 139654083887216) (lf 110512261111943) (lf 110512261111943)) (lf 91882494649641645491191848) (lf 132505178595529) (lf 3211559)) (node (lf 118209782210711) (lf 466997) (lf 140202833862815) (lf 98966515908636)) (node (lf 123708011454623) (lf 69823216672815) (lf 1007723) (lf 17046986878)) (node (lf 128104984289417) (lf 113812943986823) (lf 1024117) (lf 1835075)))) (node (node (node (node (lf 1204357) (lf 1638507) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 745551) (lf 563017031416119356)) (node (lf 113811198828687) (lf 3959873587) (lf 120960574849172) (lf 3293509)) (node (lf 837756402579759250) (lf 68723839311931) (lf 4280113054993776934948) (lf 13087522846)) (node (lf 55528894275589) (lf 35738356260897) (lf 9298240007368015970476) (lf 13423247412))) (node (node (node (lf 11074084997) (lf 15436791910) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 7315497029) (lf 69827176546366)) (node (lf 10403111059) (lf 101167217803412) (lf 139103322218715) (lf 3293535)) (node (lf 1302559) (lf 106115557187741) (lf 495453140528185382) (lf 12214255651)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 132507191861423) (lf 14362787894))) (node (node (node (lf 10134610055) (lf 138553766936676) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 7449862223) (lf 3187075)) (node (lf 954862087519248530) (lf 3825655861) (lf 1826911) (lf 14228258832)) (node (lf 2214846493) (lf 9298023808194401632412) (lf 128108608430249) (lf 15301640227)) (node (lf 8486285992611741450374) (lf 125908377215173) (lf 9445818464107210014928) (lf 126456722931776))) (node (node (lf 756683911430455428) (lf 132503030849705) (lf 123709085556937) (lf 3244331)) (node (lf 963870386419851398) (lf 466985) (lf 140202699579551) (lf 13087506460)) (node (lf 864779649745649808) (lf 96114251527134608856825886) (lf 68727060930661) (lf 13087604776)) (node (lf 8560081976655523119240) (lf 118211393151111) (lf 8389566517) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 17047289982) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 1794253) (lf 563013732344234044)) (node (lf 1187857) (lf 33538661720085) (lf 6376104027) (lf 3293511)) (node (lf 1286173) (lf 35738221977645) (lf 129757943210180) (lf 15033679902)) (node (lf 95119098552453) (lf 292768064398032928) (lf 62129856897103) (lf 125356405981236))) (node (node (node (lf 11074183301) (lf 16913186940) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 15906513101) (lf 141304359002353)) (node (lf 3556941843) (lf 279253966913945638) (lf 139103053766813) (lf 3211631)) (node (lf 3468267126628559273998) (lf 139100906021021) (lf 7047274597) (lf 548899)) (node (lf 56628540203047) (lf 1597507) (lf 1974385) (lf 12214689846))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 16040714439) (lf 3318163)) (node (lf 3691241495) (lf 3825655849) (lf 123710025195735) (lf 15771762704)) (node (lf 35736342749201) (lf 69823350956091) (lf 132506789159081) (lf 1925155)) (node (lf 3837174995301750325284) (lf 117111747289221) (lf 9445818464106941382832) (lf 138551351017536))) (node (node (lf 42333143932933) (lf 132503030833321) (lf 132506252353737) (lf 3178801)) (node (lf 270357) (lf 106115288703145) (lf 1153045214564942032) (lf 15033663516)) (node (lf 319523) (lf 140200686117051) (lf 68727060930605) (lf 15033761832)) (node (lf 368675) (lf 128107132035271) (lf 2089143) (lf 1925315)))) (node (node (node (node (lf 873787397950718084) (lf 15436775526) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 1925327) (lf 140754468700348)) (node (lf 7674566190327676371080) (lf 4279896855820162596884) (lf 14832853147) (lf 3244363)) (node (lf 103914654638235) (lf 68723839311901) (lf 129757741613220) (lf 15771877406)) (node (lf 125905424130181) (lf 106115557171361) (lf 69826438291535) (lf 131953475846196))) (node (node (node (lf 1543577607) (lf 1835115) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 15906480269) (lf 141304358904001)) (node (lf 117108525670547) (lf 105015777091735) (lf 139103322218701) (lf 3187075)) (node (lf 88521357582479) (lf 106115557073053) (lf 7047274537) (lf 1638435)) (node (lf 100617059377319) (lf 811075) (lf 508967238281003056) (lf 139650191573046))) (node (node (node (lf 2751537157) (lf 16913358972) (lf 2751537157) (lf 2751537157)) (lf 62126769446953) (lf 1712209) (lf 3293463)) (node (lf 100615985488019) (lf 4362543157) (lf 140202833862871) (lf 86871887822876)) (node (lf 4362346513) (lf 69823350956079) (lf 1925227) (lf 16107462768)) (node (lf 97318121808009) (lf 1630279) (lf 1007715) (lf 1736771))) (node (node (lf 112710479126669) (lf 132504104607913) (lf 8855378520966094717072) (lf 3178813)) (node (lf 50029859676187) (lf 105565532881064) (lf 1153045214564843680) (lf 139648446742556)) (node (lf 1368227) (lf 106115691307167) (lf 110016824868412175078228012) (lf 15771959336)) (node (lf 1433773) (lf 128106595131529) (lf 8523849851) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae0a8835b0729 0xda4436c5ff0c61 0xddc1c0821090df 0xe06320850086ef) (w 0x282438c5950c5d 0x21e2128081010e 0x12242c0803907b5 0x43a439c61b090e)) (q (w 0xae243ac11d015a 0xa2415c48778bc2 0x21ee2ff861090f3 0x21f615881e10559) (w 0x21fe26e83e30925 0x324440c3d10915 0x221605c829c9107 0x160440e48878632))) (q (q (w 0x842444c825104e 0x14a21bac37506fe 0x18ec30f437f8a06 0x222e360869c8c77) (w 0x18ea446c47709ed 0xd1c30f488f867a 0x14ec2e048918c72 0x2256167829e9127)) (q (w 0x121a44bc5ff0c59 0x17fc31748998792 0x67442582109137 0x124a44ec17d032a) (w 0xd74318489f87d6 0x228e26f889e9143 0x20ea452c6390c3d 0x9d410848a78a6e)))) (q (q (q (w 0x17ac144889484eb 0x8fc11d82b6912b 0x8fe1e4848e8477 0x1882454c4770a01) (w 0x177414c48ab8ada 0x160431142998542 0x177632b865e8543 0x104433986b10d41)) (q (w 0x304156465783fa 0x1a8619e861e8cbf 0x19d60fe865b0ce9 0x187a456c5e30a1d) (w 0x132424448af8692 0x22ce05f848e9163 0x143a45ac1bf0589 0x15b431148b78a06))) (q (q (w 0x22ee26b889e9173 0x173a45ec4e10925 0x12fc27b48bf8b02 0x19ce33981fc9183) (w 0x18ca452c4bb1149 0x127c27d48c38b2a 0x22be26188ae918b 0x175a463c4570b69)) (q (w 0x165429448c98c92 0x7a466c5031197 0x7ca387c7030e1e 0x1842467c55704fe) (w 0x131c11f48d1864a 0x2356252861091a7 0xe6246bc35d056d 0xf3c28e48d984c6))))) (q (q (q (q (w 0x104444586b691b7 0x23761b083968d6f 0x2c33786bd0ca1 0x1474114858e91bf) (w 0xd1c10848e18a2e 0xa2414d48e3866a 0x41425b84a291cb 0x23a62c5851691cf)) (q (w 0xb24475c289056d 0xcdc1a5821091db 0xd2e32d8658866f 0x75a32cc0bd0559) (w 0x17fc306465b8312 0x23b61ae88ec91df 0x23c63d9856f0f75 0x173a479c56f1069))) (q (q (w 0x173c2c885d70446 0x23de2dd860e91eb 0x2a04ac0950149 0x1642328c6530ca2) (w 0x194e2e885d7086e 0x204a47cc30b0c21 0x183247dc80b0ade 0x93c1cb48fd885e)) (q (w 0x240616988d691ff 0x7f246fc8df03f9 0x178c15b466f8cde 0x24162ef850a9207) (w 0x84234fc69f0821 0xccc1084907865a 0x4142514333868a 0x89415644eb89d6)))) (q (q (q (w 0x242606b82bc844b 0x2a485c5e10c61 0x2422326c64f0c9a 0x184368464f86d2) (w 0x243e2f0862c921b 0x1472488c2890575 0x15bc306491387b2 0x4a248bc5ed122b)) (q (w 0x178430849198202 0x28a48ec29d1237 0xf64247491f84f6 0x2fc08080b09243) (w 0x249608281289247 0x249e2bb83230c1d 0x1aae208888b0d55 0x13e2445c339120d))) (q (q (w 0x10ec28c490789c2 0xf1424749298a3a 0xc7c0ad83989257 0x24be0a68394925b) (w 0x24c614f85e30a19 0x18b2499c2230c39 0x3fc32b49358b2a 0x3407540fd81fa)) (q (w 0x217c44540eb801e 0xcfc10840ff867a 0x140c295432f865e 0x1a36360868c867f) (w 0x24de10181a70555 0x24e62cf85a10cad 0x14a249dc5950a55 0x11bc280493d8bbe)))))) (q (q (q (q (q (w 0x18524a0c4bf127f 0xdd230ac5ed0af6 0x250e1d783b504f2 0x18524a2c4e109fd) (w 0x137427f4615864e 0x15bc307494788d6 0xde413c82109293 0x252e1d783b506e6)) (q (w 0x12944a6c5e710f5 0xb401782a8929f 0x254e081812892a3 0x18724aac53f1019) (w 0x165440f49578b02 0x165444b4959904a 0x257621b850092b7 0x124a1a5c34b0015))) (q (q (w 0x137c249495f89ae 0x258e138888a92c3 0xed41d983791115 0x826104834e92cb) (w 0xaba1a7c1a3055d 0xd441624225844a 0x16542df49678356 0x25ae18f887a92d3)) (q (w 0x14b24b6c0330259 0x22c22e496f8a06 0x122c1e781a692e3 0x15342034973855e) (w 0x54076497588ee 0xdd41d940ed81de 0x12ec24440ef82ce 0xd04198821086eb)))) (q (q (q (w 0x25e61f6897492ef 0x25ee42b831f0df1 0x25f640a831f0de1 0x252a4bfc5471025) (w 0xed24a5c96512c6 0x7324b1c33904f2 0x15ac2da41cd82fe 0xfce1e183f28b6b)) (q (w 0xfc22d9c56b0b65 0xf041ee43f18786 0xf6e1e083da87bb 0x73a0e8c17f03a1) (w 0x15a42c641cf82fe 0x163e2b4858e8b1b 0x69a2c8c5690b21 0x5f40d241a782fa))) (q (q (w 0x6a60be81a8834b 0x15fa463c56b118d 0x15842be457f8ac2 0x6ee0bb81ba8afb) (w 0xa4a0dec1770379 0xef4241429382f2 0xf861dd83e08907 0xf1a0c8c1750321)) (q (w 0x158c2d143c78772 0x14162b285048b47 0x24ca0c9c1750325 0x83449b4933868e) (w 0x21ce2108872926f 0x21a49cc5631271 0x195400540878032 0x195633581fc8017))))) (q (q (q (q (w 0x7f2335c66d03f9 0x19f414941fd8ce2 0x19b634d84108527 0x1042338c69d0821) (w 0x1a9c24144118d46 0x141635985048907 0x19b232ac6bf0ca9 0x1b04335466d8d7e)) (q (w 0x19c636086708cd7 0x19a2331c6bd0cc5 0x1af434a46698d7a 0xa4e35e82928cfb) (w 0x7f2241c6bd0905 0x1ac434741fd8d72 0x1a5635886968d1f 0x1aba34bc6b10d49))) (q (q (w 0x1ac4005469b8d62 0x1a1e34486868017 0x7a33dc6890cf5 0x106c00f46898fee) (w 0xf061e0801e8837 0x7a34ec739003d 0xedc00f46a38fea 0xf0e1e1801e876f)) (q (w 0x7a20ac415003d 0x1dbc00f44218842 0x1a9e3f6801e8d4b 0x7a357c7dd003d) (w 0x1f0c00f46b18fc2 0x1ae63ff801e8d67 0x7a35ec803003d 0x1f9400f46bf8ff6)))) (q (q (q (w 0x1ce63d4801e8d83 0x7a3b7c7f1003d 0x1e3400f47a98fd2 0x1b2e365801e8f1b) (w 0x109200fc6ef003d 0x1cf4212401d803a 0x4e00984248ddf 0x1bba00cc0190849)) (q (w 0x1d6c34444258eb6 0x1a760b9869c8d13 0xeda351c7590d45 0x5ec28243b78e76) (w 0x1a9639486a48a0b 0x1aba353c7510d4d 0x1d1435846af8e82 0x1ace39a86b28d63))) (q (q (w 0x1af235cc7630d71 0x1d7c35f46bd8ece 0x1b063a486c08d7f 0x1dba377c7310e71) (w 0x1d343d447398eaa 0x1dbe396878c8e7b 0x7a362c6c50d95 0x105c439401f8dc6)) (q (w 0x21e00680868d97 0x144a3c6c1891261 0x22b414d45138312 0xa2c46f47a98312) (w 0xa6414e8187051a 0x15441e784088f87 0x17c43d447dd88ee 0x1f8618c83988f53))))))) (q (q (q (q (q (q (w 0x25223f2c5ef1291 0x138c00c47e98bda 0x8b430f47ed89b2 0xa2414e47f18b1a) (w 0xaba3fbc2cf0feb 0xd841ca47fb833a 0x1f8617087e08fff 0x200e23b8557080d)) (q (w 0x21ce16a82e10f0d 0x22b63cf85950f31 0x237e1b0835b0f7d 0x21aa131c263072d) (w 0x1504405493185aa 0x14dc2a088549293 0x1fc63f8861a92cb 0x26062f385e9109d))) (q (q (w 0x1fc24c1c46b09ed 0x12ec30d84870876 0x98403081dc930b 0x6242f8829a930f) (w 0x262e1bc83b29313 0x1f963f285e11311 0x24de49b80370555 0x62c345c68b078d)) (q (w 0x177c306498d8cda 0xab24c7c5ed0a1a 0x3543284937926e 0x16540d9852a9323) (w 0x2f435849938a06 0x265e0d9833e932b 0x75a4ccc25f0731 0x239a4cdc17702ea)))) (q (q (q (w 0x38405848e789d2 0xae24cfc101133b 0xaaa4d0c0d50522 0x8840d349a385e2) (w 0x10f621e8080934b 0xeda4d3c1b30a59 0x100a4d4c0c10192 0x31c24449ab87ce)) (q (w 0x22624d7c4c9135b 0x7435949b1898a 0xada4d9c0130032 0x6435e49b58bc2) (w 0x16f24dbc8630026 0x1d3a4dcc5610ac6 0x26ee0ba817b0a1a 0x16f24c8c0d91321))) (q (q (w 0x35c15c49bd8b2a 0x227e072889e937f 0x1fa24e0c56f0a15 0x19fc19449c38bfe) (w 0x19fe14785e48653 0x271618a86030c21 0x271e11a82370c5d 0x271a4e4c5930ba9)) (q (w 0x26d611a8233136a 0x272e13586550ced 0x1a424e6c2190af9 0xee401383c70696) (w 0x273e2f1852c804f 0x27460bb817503b1 0xcfa022c0450a59 0x14324e9c2370466))))) (q (q (q (q (w 0x10c02249d58a06 0x275e281850a808b 0x2766178833d0555 0x1ad24edc37d0759) (w 0x27362b089cd0cea 0x27762b385630c59 0x18c24efc5df0c59 0x278e1ab89e18c0e)) (q (w 0x186a4f2c30b0729 0xd5c1ca49e78ada 0x27ae482860e93d3 0xe524f6c03b0781) (w 0x1a9a4f7c30f06aa 0x27c6009801d0032 0x17e0c5805f03b9 0x3fa0c5c0c90d71))) (q (q (w 0x27b207fc33d0ec6 0x133c24949ed82fa 0x26ce3e989b293e7 0x34c4f9c3df13e5) (w 0x15842b2850a93eb 0x181e303862e8acb 0xf0a4fbc0d70575 0x1aec2d149f9803a)) (q (w 0x27a618789e88d77 0x1b024fdc35f072d 0x20cc00e80130032 0xdc6342837093fb) (w 0x220c060822512e5 0x17b42bc860c8d0b 0x27fe1b182b892e7 0x14e44cb844b0a59)))) (q (q (q (w 0x124a500c1b30a06 0x26da501c0d307be 0x1c4a4dbc863003a 0x842277c82909de) (w 0xaaa13cc27904e2 0x32400f4a0582fa 0xfac4fc4a07818e 0x9cc05149f987c6)) (q (w 0x7400c86be9413 0x3041e14a0b90ba 0xf361e68408941b 0x101a503c0c1140d) (w 0x100223dc06508f6 0x1002507c4070062 0xd6c1cb4a1187ba 0x2856060848a9427))) (q (q (w 0xaf250bc0490805 0x23d250cc49301a6 0x131430d4a1b8b56 0xccc1564a1d8b0e) (w 0x21404e4a1f818e 0x288624282b0813b 0xaea511c0d70e29 0xe5a512c17702f2)) (q (w 0xd6c15c4a2793a6 0x11c1f04a2981ae 0xd640db82b69457 0x28be0dc82ba945b) (w 0x19cc337800b1322 0x111c22185289463 0x29401580a29467 0x28d610e81908057)))))) (q (q (q (q (q (w 0xe5251bc31b0c1d 0x119427f4a3986ba 0x24a51ec4e51477 0x136c0a381450496) (w 0x11541f94093883a 0x28fe2c0861a8497 0x15bc4f5c5ed13d5 0x235618588d49483)) (q (w 0x142a2c1c5830bb1 0x186c521c5030ada 0x291e0e582c4948b 0x69a524c4cf113d) (w 0x25a2112c2af044a 0x132431d4a4b8a76 0x17b44e04a4d8686 0x293e1e784869383))) (q (q (w 0x1dac528c5fd0ee9 0x9140e74a5385b6 0x12ec31141cf858a 0x295e23b85d894ab) (w 0x296628185350a19 0x642328a1710fd 0xfac25684850972 0x13dc1d484f8942f)) (q (w 0xada1d4c4dd08ca 0x226a52dc17702f2 0x297e2c98a5d86a2 0x1f92530c3d1090d) (w 0x17fc2f24a638636 0x121c01c848894cb 0x23de47b862e94cf 0x127c3ef89a90911)))) (q (q (q (w 0x2b401c80ca94d3 0x1f7c24f8489090e 0x3141e8848e94d7 0x29ac08483b714db) (w 0x127c53487df0fb6 0x29a62fa88008213 0x17cc3f74a6b8bfe 0x142c1ae85371002)) (q (w 0xb541df83b9072a 0x15b42c087eb0bd2 0x190c30f861b0616 0x15042854a6f893e) (w 0x29c61df83b90bd2 0x29ce321847d09f9 0x200253ac56f14e1 0xef427b863d14ca))) (q (q (w 0x24c253bc289077e 0x23c0a54a79863e 0xef4182867e811f 0x119427c4305877e) (w 0x11ac00e467f89ba 0x16ac271863494f7 0x7400983b694fb 0x2a0618c829c94ff)) (q (w 0x1f7a541c5f50fc5 0x179c3fe8a858976 0x2a261a18622950f 0x2a2e1df83bb134d) (w 0x122a546c3430c3d 0x1f7c3ed8a8f879e 0x23e272808e9523 0x2a4e3248a750ff1))))) (q (q (q (q (w 0x2a563ef88830fb5 0x12e400e4a97876e 0x1f8c54cc87f0912 0x2bc3f387df0fb6) (w 0x2a6e08487f3152e 0x2a6c54bc0ad152d 0x2a7625d87e69537 0x1f9a54fc7df0c3e)) (q (w 0x2a7e54f8aa18c8e 0x2a8e29b85f90fdd 0xc2c1928a9f0ff9 0x2a7e2f580b90fee) (w 0x1ff2552c4c90c41 0x1f8c5528aa794d6 0x1fac1dc850b0ada 0x2aa61de83bf0bca))) (q (q (w 0x1bb45548343154d 0x1f7c55185e5153e 0xa241df83bd0fc6 0x2a6c3c585eb0f4e) (w 0x283c5084a9f8fd6 0x295c23b85871423 0x4540568a909547 0x1f7c54e861f0612)) (q (w 0x165429d8528953b 0x2a8454e4aa78fde 0x2b406283b6953b 0x2a7426484891543) (w 0x2a845484a9d8fbe 0x2e4192829c9543 0x1ff455086ed1553 0x17ac54f87df153a)))) (q (q (q (w 0x42454d878b0512 0x221254dc7a705b6 0x179254ec2db0512 0xef43c5828914d6) (w 0x1e9c2f387e3077e 0x2a563fe8a9514d7 0x1fcc3ef8a990fb5 0xedc3f380af0fc6)) (q (w 0x29ac54b8109152a 0x15044e64a6b8ffa 0x143c2888305042e 0xee439b8397072a) (w 0x8c42f4840d077e 0x5540ce82110fd6 0xbf40c0819506b6 0x41c15682b10e1a))) (q (q (w 0x1fcc39d83490202 0x18243e087a705b6 0x17e45534107815a 0xc161df83bb0fc6) (w 0x186c27b858714f5 0x1fcc2708a850c86 0x200418287f90fc6 0x2a1430f440d9506)) (q (w 0x1fe42a0850e8a23 0x1fac2f485110c86 0xac417e8181033a 0x10340898309055a) (w 0x41c05683bf0772 0x41e0848a9b14d6 0x1f9a084c3cf0a35 0x28a43864107820e)))))))) (q (q (q (q (q (q (q (w 0x1bb2206c2890202 0x17ac144840d110e 0x1e9c16d81070f16 0x2982083ca9b0f82) (w 0x29ac3ef87db0976 0x41e3f38107076e 0xae2206c46d09fd 0x144614480d7059a)) (q (w 0x1cde24484390915 0x2282443c25d072d 0xda428848a18bfe 0x1f8c270870d14c3) (w 0x29ee0b284fe94d7 0x124a541c43b0b19 0x64542c0e507de 0x5426184bf0222))) (q (q (w 0x28a61698a28952b 0x13ea54bc5810a31 0x161c1ed4a9982c6 0xf3c28b4a9b8b02) (w 0x4d61ad8134953f 0x13ea550c49f0911 0x130c5464aab82ce 0x13840884aad8c8e)) (q (w 0x191c5554aaf8942 0x43c184861e9557 0x5455786471556 0x2a5624f8a949557) (w 0x1fcc5568aaf1556 0x2abc54a4aab802a 0x29c43f54a95802a 0x15b400c87f90b16)))) (q (q (q (w 0x187c31083ef0c86 0x45407283090926 0x2a5400a8aaf0222 0x2a9c3fc41158fe6) (w 0x1fe21f7c5f91002 0x17d44008a6f060a 0x1f0408a86ed02b6 0x190c1f741159556)) (q (w 0x1f9c1df83bb0c72 0x47c30f43058fc6 0xc1426184fb07df 0x41c3f387e3022a) (w 0x55409a41158f4e 0x133c270870d01ae 0x3ec55587c1022a 0x1f8c3f387a7020e))) (q (q (w 0x4564ae862281f7 0x1bb209ac15b0729 0x11dc18f84f9023a 0x55453a87f90ffe) (w 0x227c527870d0fd6 0x20043ef8aa10fb6 0x128424f87e30bea 0x1e2a4aec7fd05aa)) (q (w 0xd6c25e89ad0a22 0x227a537c70d0222 0x1f6c5378a7189c2 0x25743f180150fbe) (w 0x1e9c08387e701f6 0x128625088c492bb 0xe0427d846f0fd9 0x293c3f543818c82))))) (q (q (q (q (w 0x44424f84a11526 0x25743e087df002a 0x41c07d87fd0fce 0x50444f87e28fdb) (w 0x1fe20a0c1070fda 0x1fac53a8a93111a 0x444557849f149e 0x1f7c0a0816701da)) (q (w 0x1ff44ae87c1002a 0x50608387e701f6 0x227a3f6c8bb0fc5 0x1fb408887e3155e) (w 0x41c3f380150282 0x50653887e28223 0x20043f6c4cf10dd 0x1f8c1f588a30926))) (q (q (w 0x13e2451c1410e1a 0x200453588c588de 0x19fc1c0878b0032 0x5ac3f984bd135a) (w 0x165444d4a6b8fbe 0x1fbc549c36914df 0x19242fc88010ff2 0x29ac24f84a10702)) (q (w 0x5ac3f9870d01da 0x25743e081111146 0x1e9c3f380fb0ffa 0x41c3f38141020e) (w 0x5541ca40ed8fb6 0x1f6a083c35b01f7 0x123a088c7df149e 0x2a2c3b64141879e)))) (q (q (q (w 0x22ec00c43818fde 0x14cc1c0449f90fe 0x12420389751006 0x26a41e483eb093e) (w 0x1f8c23b8489090e 0x1e9c3f987db0fbe 0x127e00c8a7e8703 0x127a0aec15d0731)) (q (w 0x2a2c3f7449f8fe6 0x1db42a287e30bf2 0x1f02250c7a70fd6 0x17d4324880112d6) (w 0x127c37687e3128e 0x12b425e84b90ffa 0x2a1c25287df0976 0xc7c43d88009147))) (q (q (w 0x23d424f86ed0b56 0x12b425e84b90ffa 0x22ee25287f30976 0x222c20084850559) (w 0x1f042d7845705ee 0x12e445d88f5093e 0x155c3ef84bb095a 0x13cc54387f30e76)) (q (w 0xe0425088a309ea 0x26a454843818fb6 0x1f741e78401009a 0x1f6c3ef855108ee) (w 0x285c24343818702 0x2a3c3f989a90fc6 0x13e2250c7df079e 0x135c25144f389ca)))))) (q (q (q (q (q (w 0x200446687ee89eb 0xeec3f185f50bf2 0x1fe425087eb0a82 0x1a821c0c7db0702) (w 0xd741c944a18c8e 0x228e2f58a9c8f83 0x12f437688bb864a 0x2992376c4bb0ffa)) (q (w 0x1f7a1dec3bf077a 0x11943ed46ed8dda 0xef418287fc92bb 0x13dc3f185f51002) (w 0x1bb44ae85eb0512 0x13743f143058f16 0xc2c3104305860a 0x10ec2f587f712bb))) (q (q (w 0x25ae1ba84870166 0x200424f886f0ffa 0x138426f84d70e1a 0x1e2c37684cf0fc6) (w 0x1c363d38381060a 0x29da400c4a3093d 0x17ac53a87f908e6 0x26a408887ea9353)) (q (w 0xc1438684a3093e 0x1e9c1c0878b0dda 0x1bb44b5411181da 0x1c3408887fd1002) (w 0x1e2c37680ed060a 0x3b63ef87a70702 0x29ea088c35d0571 0x97c2e0430589ce)))) (q (q (q (w 0x127e26484868703 0x1002076c0ed0fcd 0x119c2a886ed879e 0x34c15d470d87c6) (w 0x1fae23b84088f4f 0x1ff61df83bb1195 0x121a150c6430541 0xc6c1ca48018976)) (q (w 0x283c21d83dc9197 0x11ac50d496b8802 0x1ac24d4c63d0826 0x208c00c8013003a) (w 0x286e0ce82aa942f 0xfca13ac26d04e9 0x10042048457009a 0xe424283dc94cb))) (q (q (w 0xd8c1b3865694d7 0x14b411e81ba94eb 0x11a44b84a778a52 0x29ee25784f492e3) (w 0x29fe232846f0031 0x282e42e80131415 0xf8244cc4b91131 0x5441ca4a878b3e)) (q (w 0x1d1a545c31f02a3 0xc7c1ca4a918bfa 0x2a760608742952b 0x24060bc81771201) (w 0x1d7434e806712f1 0x150406087270ea6 0x1d3c1ba85450a6e 0x1d7625d8a4f1106))))) (q (q (q (q (w 0xf7c1f4852d0ea5 0x1d1c38084e10926 0x5dc51280d301ae 0x2a4439782db02f6) (w 0x1d7439f47018e7e 0x1c063a587430e02 0x1d761b488770c61 0x24ea4bcc35d10e1)) (q (w 0x1d1a49dc17b02ee 0x1cbc48087650bea 0x17e43a347659522 0xbdc1968a1a8e8f) (w 0x1a7454e87fa9203 0x15540fa806700d6 0x240413a819d05ee 0x1d5c0b987650e66))) (q (q (w 0x24ec13541738e7e 0x1a64343867b06de 0x14b4030844b07c2 0x296c4cd89d10a56) (w 0x1c0bc817713ee 0x7ec0fc81f702f6 0x2a4439782d90eca 0x1d4c0b987270a7e)) (q (w 0x1a341e341738e8e 0x15e422583e10d26 0x26ec287852b0a5a 0x5d4003800502ee) (w 0x1c043b085e702f6 0x1d4c0b9874f0a6e 0x65c0fa40058e8e 0x5ce21b8516800f)))) (q (q (q (w 0x16320bbc30b1171 0xa7a0bdc43f045e 0x14395817502f2 0x5e6059892a82eb) (w 0x25ba0cbc4530a01 0x11cc2ec41f78a6e 0x12fc08a41f98b0e 0x7ee25e8488822b)) (q (w 0x2cc05c86e10e86 0xb9c3a585eb02ea 0x1412002c0050e56 0x10e45354175877e) (w 0x9ae29b833e845f 0x264a19fc4b30d95 0x14d4466436f8a7a 0x10fe2f88512877f))) (q (q (w 0x41a229c01b0d09 0x107c4d4410785a6 0x144e178894a8a0b 0x25ca296c6391309) (w 0x15044e0467b8852 0x1a1e2f8878c8d0b 0x2a8a346c539116d 0x3c068469d8c86)) (q (w 0xbac52940cf819e 0xbae29c899681a3 0xef2365c5eb0fed 0x151442443bd8bce) (w 0x6544ec46e18a7e 0x6242f8850e8e03 0x4b2393c5370a06 0xb9c14e417b82f6))))))) (q (q (q (q (q (q (w 0x5d42f2472b8bd6 0x1cbe0c7829e82eb 0x6d60da805b03b1 0x188a399c1b30575) (w 0x17c414f473f8876 0xc0418182b68e87 0x1d2e481852a8e8f 0x27c23a7c237046a)) (q (w 0x5ac28047539096 0x1d5e3248477097a 0x204a3b0c0c91419 0x15bc52c47659292) (w 0x1fde2b789bc8f1b 0x1fee2ca83690c65 0x64009801d0d89 0x65c27d48b98dae))) (q (q (w 0x23362618620832f 0x14e02980550925 0x240e024804d0925 0x3f2495c8770c5d) (w 0x1449c40fd800a 0x1f0e00287c29273 0xd2a326c0050c99 0x14328434b800a)) (q (w 0x2e002800a8ca3 0x19d2339c0050ce5 0x143374675800a 0x195600286548cdf) (w 0x7f2335c0050cd5 0x1432b41fd800a 0x24ee00289ca8caf 0x2732013c005004d)))) (q (q (q (w 0x144c84949800a 0x25be0028a309297 0x3ea002c00514e9 0xf3c40040fb86c2) (w 0x1ecc29b87b492e7 0x201c46d882c930b 0x264e1e7882c9323 0x174a4cbc00b0ce5)) (q (w 0x6ea110c2290442 0x1cf24cdc66f0cd2 0x210400e80130032 0xaec2f1852a9353) (w 0x6dc1b388ea9377 0x1cfe21c873e937b 0x195a4e0c189053d 0xbc0f649cb8af2))) (q (q (w 0x2e437941f383e6 0x19b435484aa939b 0x18b422285bc93a3 0x63414d49f18b36) (w 0xbcc15549f78bd6 0x168e11b85a2941b 0x123c512c02d0805 0x9fc3bf4a3187a2)) (q (w 0x11dc2e74a5b90ba 0x2a7a535c5690ad6 0x187253ac5690a92 0x17e44fe4a918ad2) (w 0x2a76211841f0832 0x76a551c1b3056d 0xa245514aa78366 0x21e616788789547))))) (q (q (q (q (w 0x296e29d853f14b5 0x2a7a484c1b31211 0x17d44314a9f8ad2 0x2ab626889389557) (w 0x107c4088a6b1351 0x1872535c4190846 0x17ac42f879d067a 0x2042557c5690bce)) (q (w 0x26a2535ca6b0aa2 0x108c20f8a6b0c92 0xf3c4114a6b8832 0x146428f85210aba) (w 0x14f42b481d70302 0x20ca558c77f10ba 0x1dfc0d987b90bfa 0x212c535824f1562))) (q (q (w 0x1572535c77f05de 0x15a428c851f079e 0x2ac62bb86568abb 0xaf2559c5f51065) (w 0x2ade0d98ab586d2 0xefa16cc2d9154d 0x21742ad840707be 0x1b5c408828308f2)) (q (w 0x1dfc290805700c2 0x2acc4318a6b0a0e 0x17f416c87b8954f 0x93c4208aa70a72) (w 0x107c21189fd0efe 0x196a535ca6b0832 0x17f43dc465b8366 0x76a55cc1b3154f)))) (q (q (q (w 0x155454f4abb80c2 0x2e4487829c953f 0xd0c3ce86fb05ce 0x2abc30e830b01fe) (w 0x243e42f85690416 0x243c55ec6471351 0x165420c8423083e 0x29ac13f885d10be)) (q (w 0x2af2487cab310c6 0x2af620c8423083e 0x14a434f80470ca1 0x1cc24d84610a56) (w 0x224c2f1828d00ea 0x56414e811b0232 0x1e7437d82e70172 0xc2c07f8343094a))) (q (q (w 0x157c105861d0c36 0x2abc42f87f30ad2 0x22e4127890f157a 0x1064211841f04fa) (w 0x217452d885f0b2a 0x2acc4318a6b04fe 0x15bc54f884a80e7 0x93c408882312d2)) (q (w 0x1cc29d886310ba 0x29ac13f885d1566 0x1cc54e885280e7 0x4660b6850080e7) (w 0x129425d88ef10bd 0x217c55286fa8237 0x82c07f8a908847 0xbbc52940ff90be)))))) (q (q (q (q (q (w 0xe405683c288c3 0x1a7e0aa88dc8937 0x186a45cc2d3072d 0x227428c490f8ad2) (w 0x15a4107820b1096 0x227648582b6841f 0x27da529c4bb14cd 0x28b432b49f7862e)) (q (w 0x1814215821f1466 0x170430385e10bbe 0x14ec2ca887112d2 0x214c12787f30abe) (w 0x1f4c1ae82d5153a 0x57c36b4a2d80e6 0xe5c516885d0502 0x93c16a835d0f82))) (q (q (w 0x108a516c0730fa6 0x15a418583190636 0x296e16a87c08847 0x29ae10d821f0a19) (w 0x1f4c12787c11555 0x1b436b47c180e6 0xaaa548c15f1022 0x2a4417683990616)) (q (w 0x1f4c12781e303be 0xfac3b041df80e6 0x2aaa0f1c4050916 0x28343dc8a9186ba) (w 0x93c1cc83970616 0x26b2506c0730fa6 0x56c37d8aaf897a 0xf142878181141a)))) (q (q (q (w 0x2044411884103c6 0x1f4c3ad82ed1066 0x14dc0ef850300e6 0x83c2f48a9d10a6) (w 0x108c3e08aa683bf 0x1f4c0ef879d05c2 0x77e411883300e6 0x196a0f1c0e70589)) (q (w 0x273c46b420f8a72 0xd2c34c44238366 0x8c148844b07c2 0x75c15e862f007e) (w 0xd7416c88d70846 0x2a9c29f85ff0366 0x11f42e7864310be 0xa1c2b58569050a))) (q (q (w 0x344420820b040a 0x2a7442981df0efe 0x1fcc12780730fa6 0x18f42e7403f9066) (w 0x21042b4856b08fa 0xa14143803f10c6 0x1cc105820503be 0x644331866e807f)) (q (w 0x1c7c0f187b881a3 0x77e1a8836106ba 0x78e5598a2d10c5 0xc2c3ce81810555) (w 0x93c52d8aa303ae 0x218c1ae803f0a66 0x1cc3e982d51566 0x214c0f1877f0366))))) (q (q (q (q (w 0x133c44e41e3953a 0x78c0f282fc850b 0x2a9c039803f0566 0x17f40e6403f9066) (w 0x73602a83f080e7 0x183a0f1c5990cad 0xd7431941e58bfe 0x15cc2b88656850f)) (q (w 0x173e18583928523 0x2042028c05107e1 0x196e2ea884108ee 0x35c41988bd0e3d) (w 0x252c337466381a6 0x122c01b81a48eb7 0x8162b482050a3e 0xfc2b4856b0cb5))) (q (q (w 0x192442047c190ba 0x142a3f9c85d0fa6 0x1f0245ec50f146a 0x12f448347c18fe6) (w 0x174c23b88408fe7 0xfc2b4856b0aae 0x37c49149cf9022 0xaf41ef86629247)) (q (w 0x1ee40d9835d0846 0x153442988330bfa 0x18f42e988630a66 0x273c3bf884108ee) (w 0xfc2b4856b1022 0x196c3e082ed10ba 0x217401f85690ad6 0x174e1ab86068ad7)))) (q (q (q (w 0x196e2b483491199 0x13e22dcc5b91135 0x196c3ce466388f2 0xe640ad87a90df6) (w 0x212c18587d304be 0x293c31083c50c8e 0x15a425d8801121e 0x196e2b582ef0a8e)) (q (w 0x81453782a503bd 0x2a3c429855d00e6 0x16dc1058a75079e 0xc7c4d686fa80e7) (w 0x15bc3f4879d0236 0x17fc039884b14c6 0x75a039c77f0bce 0x214c2ae81811572))) (q (q (w 0x1dfc2a385b714ea 0x82e2fc885283bf 0x77c425856f12d2 0x20cc32d885f0a8e) (w 0x15ac42088231022 0xeaa0efc77f05de 0x157410282a5054e 0x29d41e78a8f06a2)) (q (w 0x15bc2dd884b0c5e 0x5b42ff85b7007e 0x8163bf82610dae 0x133c54e893510a5) (w 0x11e4102811b09f2 0x77c13086d702da 0x179c2ff80730fa6 0x2044419865b10be))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc17788411046 0x6c432840738ad6 0x97c1c9411b8cde 0x1cc55988628363) (w 0x180424b860c80e7 0x81625d890e83bf 0x208a152ca91154d 0x15763e98647040a)) (q (w 0x188232dc85f054a 0xbb441184bb0b9e 0x20cc32d855d0ad2 0x214a2e7c85f1082) (w 0x15ac31985950bf6 0x21dc02181bc8cb7 0x199c32d87b9113a 0x18cc4f185950cd6))) (q (q (w 0x1cc0e9855f0c62 0x15ac12a825b05da 0xa962fa8863054a 0x157232dc2170cad) (w 0x21042e78833054a 0x256c42942a590be 0xa942fa88630bf2 0x82a152c8330ad6)) (q (w 0xbd41d9455d8a76 0x1a24031809c8767 0x1bec36b8127017e 0x5540ad815f0e3e) (w 0x18e039803f029a 0x18c2fe8a390f71 0x294c244830b0fa6 0x12ec10286210c8e)))) (q (q (q (w 0x20cc2fa88631046 0x18e420885f0ad2 0x1f4c3ce8abd01fd 0x18c42f82ed05ce) (w 0x276335866680c7 0x15d430684290b79 0x49e537820a81ff 0x15ac2fe87b91522)) (q (w 0x2a7c408420580c6 0xeac18587e91096 0xd441b4871f02ce 0x18c2ff856b007e) (w 0x208c093807305ee 0x8143e985fd0f72 0x20cc420856b00c6 0x6f201fc8331556))) (q (q (w 0x2cc244409d813a 0x179c308829d094a 0x2a7c23f420580c6 0x15bc132884b012e) (w 0x19542de85c10cee 0x107c20c83670c56 0x1cc0e985b70abe 0x117c2b58063054a)) (q (w 0x12f40b584f9024e 0xc4c19287d30df6 0x1ee414482050636 0x17fc41189270bfa) (w 0x18c2f382a5099e 0x1e7441988410ad6 0x3dc365403f807e 0x20cc01f8aaa80c7))))) (q (q (q (q (w 0xd7c1ab8672807f 0x25e1bd83b280e7 0x15ac01f855d1065 0xfc16d8aa6807f) (w 0x24f4438403f9066 0x130c54441278b2a 0x31449042058c8e 0x9962ef852a8417)) (q (w 0xa9611c82410a55 0xe4c47581d50535 0x106616789108767 0x107e22784450b81) (w 0x22ba222c15f04c5 0x15ec307455d8c86 0x15a6323861e8abf 0x1c5a2b5c6030c1d))) (q (q (w 0x1a022e7c16102d6 0xa62195c32b03fa 0x157a301c317031a 0x11dc200455f863a) (w 0x15442ec46818a9a 0xc5c14c46898b02 0x181420846d78306 0x1bee31986310896)) (q (w 0x278238fc59d0c65 0xc1c2f2477f86c6 0x190c32287ca860f 0x60c19082988f3b) (w 0x6cc31481748643 0x14ba0bac2bb0572 0x190c3cf47b98366 0x8740ee47c18f2a)))) (q (q (q (w 0x204612f85c28fa7 0x8421bbc03f06ed 0xfc0434211807e 0x194e01f8652810f) (w 0xcca19bc03f066d 0xfc4704333807e 0x20ce01f888a9047 0x23d2197c03f065d)) (q (w 0xfc4a14841807e 0x144e01f85129097 0x25da077c03f01dd 0xfc4714853807e) (w 0x4e01f801290bb 0x7200cc03f0031 0xfc50f401d807e 0x9e601f827890bf))) (q (q (w 0x9d2431c03f13f1 0xfc53f4275807e 0x21de3248512807f 0x1dba1d5c24f0755) (w 0x38c162488b8026 0x22be1ac8672913b 0x183a194c6550651 0x11bc2c648cd8bc2)) (q (w 0x224427b861b08ee 0x7437748918c72 0x7435c48e18026 0x11bc23289b691c7) (w 0x7400c873891eb 0x18fc421490f8026 0x258c07749118c82 0x1b7a4a1c64904fe)))))) (q (q (q (q (q (w 0x173e2e786f702ce 0x222e00e80191115 0x154c0cc85850a31 0x1d603a84328b0b) (w 0x1a924bbc33104e9 0x9d24d6c013003a 0xebe1da83af06e6 0xcc442982751315)) (q (w 0x64471498b875e 0xc5c33948e38026 0x5f415749cf861a 0x27e62ab8a5693c3) (w 0x22da506c30f0729 0x5ac3854a1f8302 0xe141084a2d82c6 0x25dc04b4385870e))) (q (q (w 0x7400c801e812f 0x155c2eb49778026 0x644d64a3588ee 0x238600c88e0935b) (w 0x8421b9c3730421 0x6f24a9c33712a6 0x299451a41bd8472 0xeba531c27f0aae)) (q (w 0x25e3238167012e 0x24042aa827503e9 0xde41b943af833a 0x29d610a839886e7) (w 0xe4a53fc59d0c5d 0x1f5a2d1c62f0b46 0x16fa544c6490c86 0x6a40f64a918b3a)))) (q (q (q (w 0x11f42804a9d83e6 0x42c0494a9f8c86 0x28fe3218a3e8127 0x245249ec5951279) (w 0x271c5484905920a 0x2a8e2f0862e922b 0x16662cc81b70a55 0x72553c5751561)) (q (w 0x18ba555c4b10982 0x111c2df4ab1847a 0x95454844478b86 0x91612281d09523) (w 0x1402559c15f11b1 0x5fc0f64ab988e6 0x6e44cb4abd82fa 0xa7c18b8192932f))) (q (q (w 0x94c1cb4abf853a 0xa24164811084a7 0x22be1a988ae9583 0xcaa561c3611185) (w 0x6242864ac58436 0xc843e14ac78a06 0xa640bb86868643 0x2b262d3853082ef)) (q (w 0x1472565c5a70bad 0xeb21e9c3d30346 0x150441d4acd84da 0xbd404b4acf9086) (w 0x1c063808372812f 0x1aba344c4770d11 0x2b4600e80130032 0x2a7617a81bf1539))))) (q (q (q (q (w 0x2b4e426853b1091 0x23a2564c3e51591 0x119c56543cb8796 0x275629c89d491d3) (w 0x273a565c4e509ed 0x237c3844ad58016 0x10de21b87f091bf 0x186a19bc3370c3d)) (q (w 0x9544e74437886e 0xcde261833695af 0xa6a0f1c59703c5 0xd421e429b8306) (w 0x10f62a68ac8806b 0x23ba0fcc64303f1 0xb7436b48ef8bce 0x1b5e0b187f285bb))) (q (q (w 0x2522344c6430d11 0x17c439747f38432 0xb6629f82d88e5f 0x83a484c2d71211) (w 0x17bc493420f8596 0xebe17b83ae924f 0x24a4a4c5ef146d 0xbd44c54093802a)) (q (w 0x108e16884229317 0x2a9a4a1c2f71285 0x15841484a378ac2 0x78e2b181e28523) (w 0x184234ec6890d39 0x6dc3a74aa78bce 0x111617684448e9f 0x1fd2563c539158d)))) (q (q (q (w 0xeec37d47f58592 0x19661a486588777 0x1bee1a480c70559 0x2b1a4a1c1671285) (w 0x27741dd4ac78be2 0x277610f85be8777 0xbaa564c187053d 0x14dc3bd4ad98b26)) (q (w 0x13ea370c6e10ef2 0x11942794adb89b6 0x214429b885889e7 0x1e5c29b879895bb) (w 0x229e453883c95bf 0x1c3a42ec85d0c3d 0x25945694ae1803a 0x1d7c2a0875092cb))) (q (q (w 0x1e7c29d879895a7 0x2b8e26c8a0a8f3f 0x2b96409853b1019 0x5da3f9c30d0fe5) (w 0xa3414f41778312 0x2ba623684f895cf 0x27ea575c0bf1161 0x2b5c1cb425184a2)) (q (w 0x22c0a549fb872a 0xf1c2874ad789ca 0x7cc11481a895db 0x7f41b841f383da) (w 0x12ec26186f283fb 0x2bbe145829c86e3 0x1dba578c4790811 0x2fc48c4af3817e))))))) (q (q (q (q (q (q (w 0x11b62368a169233 0x29d618b8a750531 0x29ca4e0c5f11381 0x741e04a7382d2) (w 0xf641ea84250032 0x259e069896687ab 0x28a22b4c3430ad1 0x6b44754af58512)) (q (w 0x21404f4af786ce 0x1ea40bc8298813f 0x19d435d41798312 0x2be61ed88008d77) (w 0x2bee14c828d004d 0x1cca57ec4b3090d 0xeb2399c2cf0512 0xaaa57fc27f05ee))) (q (q (w 0x147a580c2f7032a 0x80c1c4451f9442 0x1324546438983fe 0x10fe1e2843e9443) (w 0x26a2546c467080d 0x1e22581c4b3098a 0x2be2582c2e705da 0x286a57cc4bb14ce)) (q (w 0x13c250dc33d05ee 0x13da583c4f702ce 0x2ac0654b0988ca 0x2c3623784f69617) (w 0x2002565c46b1595 0xbd44ed4b0f87aa 0x2c4621783c693b7 0x17a44ea81d504d5)))) (q (q (q (w 0x23a62a688e89627 0x84258ac3c91351 0x1654589427384e6 0x28143964b179496) (w 0x2c6e0ad86f69633 0x1ea24f3c9e71495 0x1ea60c4898915f6 0x5ee264817b1549)) (q (w 0x1002552c5e30549 0x54257dc409009a 0x11c400941518632 0x5a43314b1d88ce) (w 0x2c7e3fe87f88cc7 0x2b8a51fc4bb147d 0xd840a84ae389c6 0x2c8e0ad89989643))) (q (q (w 0x19da497c30b125d 0x14a2134c2690caa 0x17f441846778a7e 0x3241a74b258f6e) (w 0x1e6c4a487d0869f 0x5541b088ca964f 0x46e0d6811a9653 0x13e20d6c56d1291)) (q (w 0x2ba2595c4db095a 0x252c15d4ae989ca 0xa2405b80bb0236 0xcb413c4b2d859a) (w 0x3be4b1884b01de 0x2bc184811f021d 0xcfc23f40af8272 0x10da19fc417083a))))) (q (q (q (q (w 0x12bc19f8477149e 0x20d417688d8867f 0x5f40d184209097 0x124c1fa83f70a3a) (w 0x212c36843f594e2 0x11dc21b83f50f92 0xc2c27b8165029a 0x4341a681390216)) (q (w 0x8b427d816702c6 0x42e257861f0c36 0xfc412680170421 0x107424985f9039a) (w 0x11fc2e585c7100e 0x4e409e813b0216 0x59420b841d021a 0x187c11684f709f6))) (q (q (w 0x201a085c4af0c36 0x1f24368884b08ee 0x187c185810b14f6 0x13ec0b2814d02ce) (w 0x43a085c4af09ee 0x541f8410d841a 0xc24057810f0926 0xfbc53d41398c3e)) (q (w 0x4e209dc4af09f6 0x12bc27d841d0bf2 0x201c09d8a7b0216 0x4ee2fe87ac8273) (w 0x2e4365813d9032 0x1bcc0b786a10f22 0x42c27d84a3023e 0x13dc09c8479067e)))) (q (q (q (w 0x42e257861f0616 0x47e17682db0f49 0x4e60af81550d85 0x4e438581530d91) (w 0x43600d810c8273 0x3e20e6c4d70215 0x2cc07c420d81a6 0xd362fe8818867f)) (q (w 0x5da1f7c4a10976 0x15a437a85450172 0x20643ba882d0976 0x118432385fd0f26) (w 0x137458443ef87de 0x17f44b9880687e3 0xfbe1f7834d07eb 0x187a1fbca4f100d))) (q (q (w 0x11fe32384378976 0x7ac24383ff100d 0x22d454e80eb0352 0xe6c1d08853037e) (w 0x12ec17a847f0682 0x1d24323898b012e 0x217204bc3f507de 0x25c19e8701159a)) (q (w 0xfbc17a86470e92 0x25e1a685fd0976 0x28ea0dfc2650c5d 0x218c340434189ba) (w 0x4c505890f0782 0x20b21f7c019003a 0x10321fac7750a8a 0x200450b447f89ba)))))) (q (q (q (q (q (w 0x106c2b4c647039a 0x228c1b845c78782 0x25c3d684bb0f22 0x187419e830b0976) (w 0x100c20383dd0a2a 0xfc426e84bb1206 0x218c2e3803f0032 0x3a201fc647039a)) (q (w 0x10941a0887f02ce 0x73404b803f002e 0x2984389403f8c8e 0x25c2e3c7910f5a) (w 0x26c4250894102ce 0x26c44148647097e 0x74009803f807e 0x1b0e00680e88b97))) (q (q (w 0x185a2e3c4bb0b8d 0x13aa2edc6130bb6 0xbb434f44eb896a 0xa6e191829a8c27) (w 0x1230bc1a31225 0xca619484a70952 0xca412c821b03ad 0x9662fa86bc83af)) (q (w 0x136c085432986ba 0x19d435a857e8d93 0x17840d6851a8aff 0xc6c14c829d0302) (w 0x146e13f8abc835b 0xf84380c67d0cdd 0xe4e18d83929097 0x13521edc3d507b5)))) (q (q (q (w 0xd7449546ab8d56 0x1fce12f87f290bb 0x1aaa451c63712ad 0x130446248d98b3e) (w 0x243e2248656918b 0x24ae0be855111b5 0x2c6249fc4b9127d 0x277a4b1c72d067a)) (q (w 0x6cc3dc852b0892 0x5f4494498b8b3e 0xaba2c7c5190b1e 0x24a60be8017140e) (w 0x163e0be82010b1d 0xac23f2c3250fc9 0x181a4efc72d140e 0x28ac2944a1786c6))) (q (q (w 0x258c39a4a2b8a56 0x258e16382ed05ce 0x2512348c691078d 0x10d427d4a7b82ce) (w 0xc6c18f89de953b 0x277e0be80170616 0x1d9a566c9630731 0x33425d85f513ce)) (q (w 0x5f4566830b0562 0x7c0ad86c10e9a 0x279e00b801b0022 0x6c15884370199) (w 0x186a566c17d0022 0x7b41ff85590a2a 0x200424482a303d6 0x5fe0bf817d0976))))) (q (q (q (q (w 0xe5417983290ddd 0xc2c0bf80cd055e 0x93c12f8729159a 0x5f42db852113ce) (w 0x56c4b186c10e9a 0x4400d8017003e 0x1bbc194839482ff 0xffe2fc87548547)) (q (w 0x6c00886c102fe 0xfc357417f802e 0x5fc39a85f50ab3 0x6c00886c10e9a) (w 0x293c357417f802e 0x5c00d801113cf 0x1882566c74d0976 0x12ec4008acd1506))) (q (q (w 0x8042db82b1019a 0x4400d874d02fa 0x1b042fe82a2819b 0x258c00b801b0022) (w 0x1acc0ad80cd0616 0x7c3a6817f0c8e 0x336008801b002e 0x5fe299858f15a5)) (q (w 0x1fa425289e70ea1 0x6c00885e70c22 0x12b427d42a3802e 0xa8a4b1c4d70b1f) (w 0xc2c2fa87670bfe 0x279e06687450ec6 0x293c28f856d11dd 0x1d44180836703ae)))) (q (q (q (w 0xdbc537898b0546 0x1d6439d817d0bfe 0x1d8c163838b052a 0x1ce40d980cd02fe) (w 0x1a943a086b10bf2 0x281417886ef05ee 0x4436089e70b6e 0x1d9a0bec01b002e)) (q (w 0x44360817d0bea 0x29020bec0170036 0x28e4377417f878a 0x6c2fa85fd0ece) (w 0x1d8c18f80170022 0x1acc176815b019a 0x5c00f86c102fa 0xffa00fc0110036))) (q (q (w 0x2abc3a240cd8a76 0x296a00fc01f0e9a 0x179c2ff835d11ee 0x12e4256842482fb) (w 0x442fa86c083af 0x1a9a151c0170036 0x17e452787390fee 0x12f436b845f0e82)) (q (w 0x1c0c45d86e30d62 0x1dbc151876714c2 0x1b043a680cd003e 0x33600b801b0022) (w 0x1d3406685590ec5 0x6c00886c10546 0x17f437740cd802e 0x5c36080cd06df)))))))) (q (q (q (q (q (q (q (w 0xdba066c0110036 0x1b04359831b02fa 0x7c3b782a30ece 0x5c00d8011019a) (w 0x6c00886ae82fb 0x19fc04a43ff802e 0x130c23c806d02d2 0x97c37186c50e52)) (q (w 0xd840a88263049e 0x81c09781550c26 0x1d9c36086b30e9a 0x7c582876f0546) (w 0x5c00d8011019a 0x2561ff817d0ec6 0x81e37184c3120d 0x1b1418c847902ca))) (q (q (w 0x1acc3a68445072a 0x7c582876f0d82 0x5c00d8011019a 0x1c0c1ff817d0ec6) (w 0xca41b7401f812a 0x5c008801b04c7 0x56c23c82068653 0x111400f86c5029a)) (q (w 0xffc04a87030652 0x334359817d0ec6 0x4400b874d0d82 0x11e4483401f8036) (w 0xf0440086b0812b 0x17e439c40cd803e 0x29bc35e417d94de 0x1ae42fc85f50e72)))) (q (q (q (w 0x106c21089a9019a 0x81e131801f082a 0x1ee428b85550d49 0x245c224856d0ea6) (w 0x179c07f86ab0c1a 0x15a424386b9094a 0xedc35189a90d62 0x106c10389b30782)) (q (w 0x165429d84150842 0x178c0ba4263803e 0x1a542aa8a2b0d4a 0x1d4c33986750a2e) (w 0x183448b856d0aee 0x26a42b486b90bce 0x98c2078499092e 0x18a424980d315a2))) (q (q (w 0xf0c1e086a3099e 0x108420d82071366 0xda41b1801f082a 0x17f437782db06ce) (w 0x17e439c85950a76 0x1ae401f89a882eb 0x189410389b312b6 0x2b440ba85f90e72)) (q (w 0x7c20a841b0842 0x81e2ff891682eb 0x33435c817502f9 0x108420a841b1352) (w 0x106c4fe8259003e 0x33600f8421082a 0x2e439585e1154d 0x245432b4175864a))))) (q (q (q (q (w 0x12a42538315064e 0x42e31c810a82fb 0x10040b9c1731045 0x107c2cd889684b3) (w 0x28dc193860e84c7 0x11f408c43298cea 0x1f4c30741198c92 0x1fa212bc32704ae)) (q (w 0x17fc47789f102fa 0x274c1c8417d8ade 0x289a1b7c503054a 0x26221c8c503054a) (w 0x39435e43b79236 0x12e441143ff81c2 0x17f402480e8881f 0x21fc20183ff0156))) (q (q (w 0x12b443189b711ea 0x211c1ffc7671132 0x2a3c01b8a4f079e 0x4a28fc8171052) (w 0x1a322acc4c7096a 0x21442438569878a 0x12141ff88168c53 0xffc2b4848a87ff)) (q (w 0x21442f481810c52 0xffe2fc88590f0a 0xffc01d80370915 0xde414851f108e) (w 0x22da01dc4ad0911 0x17a40c0885915ba 0x147c1e285f910a2 0x100423b884687ff)))) (q (q (q (w 0x7fc46382208ad3 0x88450a81a88443 0x1af42b483e907f2 0xbe2ab802f00ce) (w 0x155c01787eb108d 0x20a428f803707fe 0x17a43c68868805f 0x2004423403790ce)) (q (w 0xbc2fc8859006e 0x147c1ff88510302 0x2ae2017c8171052 0xc9414c40378972) (w 0x15dc2ed42218172 0x12f40a04327864e 0xbe017883887f3 0x57201ac2270069))) (q (q (w 0x9fc0f6415d863e 0x12d424443ff85ee 0x15a625e84f88a3f 0x128a2edc0c10911) (w 0xee01d84d7015a 0x18a610b82150531 0xb2614482c91109 0x32a0abc157110d)) (q (w 0x12b42448a670076 0x104c20e84cc8077 0x218c1f180128d47 0x1c0e2fc879e8d73) (w 0x32a395c4ad1115 0x253c27e473b801a 0x292c10a8a588e83 0x1e622b9c5e90ae6)))))) (q (q (q (q (q (w 0xefe1ef83e9077e 0x160a3a8c2611575 0x214c4ab458388e2 0x2264395427184e2) (w 0x17e456f8a4f0e1a 0x1c0e3ca87030f1e 0x51a395c2d510b9 0x208a0a3c0e702c2)) (q (w 0xda444d4753879e 0x1e361ae862e8eb3 0x28ba342c5030d09 0x1c0c3c8479f808a) (w 0x13b444547d38f26 0x1f040e647e989d2 0x1dba3fbc7930f2a 0x1914138476f81c2))) (q (q (w 0x1e5425d879084e3 0x218e1ef85289047 0x22163ca89730f21 0x2172463c5fd0f25) (w 0x34c463878710e6 0xefc26787930926 0xefe44287970f26 0xbfa439c5f90f25)) (q (w 0x11c162899b03a6 0x9ac29485730356 0x1c1c07388730f32 0xd441b0835f0bbe) (w 0xacc319862d13c6 0x1e5c3e987930f36 0x18b61df838b110a 0xefc31682870f0d)))) (q (q (q (w 0xa1c2fc88ac850f 0x1e52143c5b70f26 0x16dc44287910a5a 0x1e42143c2870f46) (w 0x59c2e343bf9362 0x17d41a083f10f46 0x191c0e683bf1116 0xa1c3c48793012e)) (q (w 0x208c1f842878f2a 0x1f043fb83bf1116 0xa1e3c98795050e 0x22ca040c22b0101) (w 0x131c065422b879e 0x1fa41e48737090e 0x1e8c43683690e0e 0x1e8424985f5099e))) (q (q (w 0xfac0068015050e 0x1da21dfc5fd0f0e 0x1e5445688031212 0x1e8c3cc83691136) (w 0xa1c3d085f50bf2 0x1242fe878707d6 0x1e3c1df80e50e0e 0xefe4318492850f)) (q (w 0x1e3a296c0c515e5 0x3943b745c78792 0x168410f89ca8c5b 0x275c30889c509a2) (w 0x1c1c1b4886d1136 0x1e1c1e283d10c5a 0x21fc2fe87970916 0x17e43cc878f151e))))) (q (q (q (q (w 0x12b4373888b0882 0x1e6c3c584a5097a 0x1e842ff85e70e06 0x87e244879506ea) (w 0x171e10f85c7091d 0x87c2e384b90f29 0x1e3c44c8794843f 0x1b9c143852c8b8f)) (q (w 0x14b63248036850f 0x128a316c0150e75 0x289224dc4870936 0x21fc2328b0b0072) (w 0x1cb4445878f0d72 0x45c2e38795043e 0xe408b803a8073 0xe610f82870f2a))) (q (q (w 0x79201dc0850145 0x17d43d140a38bce 0x18dc50e40398072 0x87e2ca81be83cb) (w 0xd7445c428786ba 0x18de05c86f48b8f 0x244c1e046e78f26 0x33435f47038a3a)) (q (w 0x68e38181a30d7f 0xac200fc01f0ebd 0x18821a3c1a1068e 0x6844d14703898a) (w 0x1b7a0d0c3731066 0x30c35f470782aa 0xf5428b472d817a 0x12b425c89ac8e6f)))) (q (q (q (w 0x57612e815c8e77 0x1d7e1e484710811 0x235a23fc16d08fd 0x10c435b47698bc2) (w 0x179c4a6860f0b46 0x17fc30884970bfe 0x226c436844f0bce 0xa8e15183768b47)) (q (w 0xaea078c0f10729 0x7a0dec2b9037a 0x12ec58143779256 0x146e28d801e8d6f) (w 0x2c02085c4d90215 0x59456b476f8672 0x1e2625c8b0c8f0f 0x2523c5c4c314e5))) (q (q (w 0x15442c1409582ca 0x6861bc81a08b07 0x28821bcc2cb15ed 0x15842bf478f8c8a) (w 0xa6e2f7829a8aff 0x1aea0a3c37b028d 0x192407746bb8ac6 0xfbe21283ee81df)) (q (w 0xeda3cac0b715cd 0x15040be43b78bda 0x9fc17a81ec82fb 0x1e662b08b268f2f) (w 0x1afa235c46b08b9 0x414080879b8026 0x28c10e88e48f43 0x23ba3d1c5e70646))))))) (q (q (q (q (q (q (w 0x179c51b83290956 0x19b435484110bfe 0x8260ff82088653 0x104630084970c21) (w 0xa72255c2150a19 0x180614482cd0bde 0x1aa626183490259 0xae23e0c5ef1551)) (q (w 0x2392181c3030602 0x190c52a47d38312 0x1fde05f84888fd3 0x208e2708a9d1289) (w 0x225a431c47d1411 0x1e8a225c4490896 0x16141084873859e 0x9042974585916a))) (q (q (w 0x136c2c742418472 0x221625e8a988b1f 0xa1e29e81b3050d 0x10e620084391421) (w 0x29b229ec53d12d1 0xf64245488b897a 0x2a418389a087b3 0x198432a864d051e)) (q (w 0x275c012821d117a 0x1ae2012c503116e 0x12c425140a9918a 0x12b45274307820a) (w 0x22b61b487228c9b 0x674480827503d9 0x1ac003427585ee 0x22ce0cf81f4800f)))) (q (q (q (w 0x108e21183df1431 0x275a0e5c1cb0499 0x26fa126c5e90a6e 0x29ac05148b586d2) (w 0x18f444648b98af6 0x19b6336868a917b 0x123a345c4a511dd 0x9ec13943d787ae)) (q (w 0x231e035840884e7 0x157a1e6c06b0799 0x59c454455f8bda 0x1f448f48d78c92) (w 0x1e4401c879291eb 0x1e4603588b28073 0xd740d9853f0845 0x74602581d08847))) (q (q (w 0x154c0cc81ed03ea 0x58c2b4419984ee 0x1164028427789ce 0x9c449b827880a3) (w 0x22fa138c27f067a 0x26fc38a44598c86 0x27f23c9c3510706 0xc9436545ab8b56)) (q (w 0xe0c48487149167 0x243416c438386a2 0xe2141c24f0506 0x169c41742d99066) (w 0x22fe29985370bae 0x20b247bc4490a51 0x12b42d5490d8a82 0x16ae45e87890c6a))))) (q (q (q (q (w 0x298a48ac9010071 0x36c005491788ee 0x195414782b90f3e 0xa40c886610cca) (w 0x140c286850b042a 0x646176839481b7 0x23f2332c33d0071 0x1b9c30048fd885a)) (q (w 0x1d24419832f0072 0x138c4fe432f8616 0x1da431744d989b2 0x62a271c35d0366) (w 0xda4484418b8182 0x1da632188c08dcf 0x21e2460c4b51249 0x24f449a491b81a6))) (q (q (w 0x176c53386b2923f 0xcf413883b4924b 0x2b8c51d8a0a84e3 0x24ae030893a876b) (w 0x24ee06280bf0d7d 0x24aa49ec0c51101 0x158410c83790e8e 0x2b1c10787d303b2)) (q (w 0x7660d981890a72 0x8820a9c15301f1 0x29c435f420f8312 0x222c25e87211232) (w 0xc9437e8a6102d6 0x210c41a86cb0616 0xfc45054539904a 0x191c0e684bb1362)))) (q (q (q (w 0x1e8c4ff896e8e8f 0x14e405b80bb01e6 0x26f414487f910b6 0x210c412874710ca) (w 0x219c42a82cf106a 0xc1e26d830681e7 0x1afa29cc0bf133d 0x14e644f8539127a)) (q (w 0x16840db874f0485 0x90a3a7c3670476 0x8ec2d081b7136a 0x454505423b86ce) (w 0x204a08ac1cd0682 0x17d441a40f381e6 0x13ea079c0f30487 0x20d23d1c16b097a))) (q (q (w 0x2b12079c0f30bf2 0xaec15c83030472 0xede25283b68fa7 0x1294305843f091d) (w 0xaec11c8996887f 0x8e614482cf10f2 0x210c488893f0769 0x8fe25c823e859f)) (q (w 0x18bc31889c51559 0x1c842bd857906d2 0x215407085ff049a 0xb3c2fc887f10ce) (w 0xf1442689811416 0x219437e84a5095a 0x176c50a8a8f1132 0x1fe43a38aaf0182)))))) (q (q (q (q (q (w 0xcf43238114859f 0xb3e1678824822b 0xb3c35f88831049 0x204c0798039106a) (w 0xcf65578824859f 0x2ad40db81b30049 0x122c4268965078a 0x1fe442d80b3151e)) (q (w 0x215406b85e705b6 0x19ec03b8432804b 0x2c25488fd0af2 0x213445c86731272) (w 0x1e0402b84d1075e 0x6dc2918525051e 0x242407c886f0c5e 0x7c32789a10572))) (q (q (w 0x179c16d87f910b6 0x17fc1b4814f01ae 0xe442a802500ef 0x17d443385f9007a) (w 0x1c8419e86fd104a 0xe408a8a7110ca 0x204c07982cf106a 0xb3e1f38400822b)) (q (w 0x215401281b91569 0x20d406b82db0bf2 0x53402c80f8804b 0x17e403b8854867b) (w 0x219419e816b0dfa 0x90c43388350e8e 0x1b640b3872101ae 0x219401282db02da)))) (q (q (q (w 0x90c43388350e8e 0x20940b387210072 0x210c40980f3022a 0x1de1788038804b) (w 0x15602a804b0805 0x943dd85fd1069 0xf340038590804b 0x9fc2ab8a570f22)) (q (w 0x11dc324809705ea 0x15341f48a0e800f 0xf8c26e845c822b 0xcf619280a28487) (w 0x28c427885f307e5 0xd343c484b911ae 0x11dc3248413082e 0x1faa1d7c5fd001a))) (q (q (w 0x123c1f9802d0a9a 0x11dc00984ad1462 0x1a021dac3d1001a 0xe9c0e743cd87ca) (w 0x23bc41c41cf873a 0x73c2ea856d106e 0x22340b384a501d6 0x1924125845709fe)) (q (w 0x25c2fb800d08ee 0xf441da83cd000e 0xe41788950800f 0x20e443d830b064a) (w 0x25c4c088370dea 0x28c42018551094a 0x222c1e88007141e 0x1402003c5f708ee))))) (q (q (q (q (w 0x2062075c4ff093a 0x942fe83af000e 0x21042d386e0800f 0x1e5a0e7c5330dda) (w 0x7fc11485b5038e 0x155c51a89f90b22 0x71e324809704fe 0x23f42bc867b00e9)) (q (w 0x153441789390952 0x95c44b85931082 0xfd4030886d06ca 0x133c38a86d10eea) (w 0x46441681c70bfe 0x193441c888d11ae 0x107424a85f7095a 0x1bd43f184770c92))) (q (q (w 0x25c41b85e70eae 0x12a4253898c80eb 0x179c47789d513ae 0x71e2c9889a8233) (w 0x93c1628a5f0ba9 0x18420181dd0092 0x1b0436883e700aa 0xbc443b845302da)) (q (w 0xf1428482210072 0x25c41b84770c92 0x1dd43ab86f50e92 0x2340e541dd8ada) (w 0xe6c41983a10b5e 0x21dc22982ab0d82 0x22dc01c818105e2 0x2363ba87490e4e)))) (q (q (q (w 0x144c25288d10071 0x1bd43a486491152 0x20e42ff85e70eae 0x29920e5c097106e) (w 0x28d447488bf1326 0x88623b864904fe 0x73c29f83e5105d 0x11dc32482210eea)) (q (w 0x1bc3ee8840839f 0x88623b83e708ae 0x20b421e808d105d 0xf141e7806f0096) (w 0x25c1108401080e 0x2232025c4770c92 0x27e422d856d0d16 0x73c025827f146a))) (q (q (w 0x25c41b85e70c92 0x12e0e5816d1072 0x20bc04681dd0231 0x15442a68775105a) (w 0x20e402585330aae 0x1bd43f182b3164a 0x25c41b85e70eae 0xdf453e404b8882)) (q (w 0x206403a89fd0096 0x1e00380250c92 0x17ec2c883cf122d 0x9fc4fc80970ede) (w 0xb9c01c404b8c92 0x20e2025c4610096 0x8b44ed8aff14ba 0x192404b882704fe)))))))))) (q (q (q (q (q (w 0x9d4161858480eb 0x1d41b985911202 0x164c02582e70072 0x155c28d8a3513f2) (w 0x1c163846104fe 0x17f40128649012e 0x235c2fb84f0800f 0x17f440c87890972)) (q (w 0x19240038413082e 0x12e4038007804a 0x12a03ac56d0679 0x87414c408d8bfa) (w 0x72e19180a30233 0x73e1b2836b0cad 0x2340eec5fd1055 0x92e016841a8443))) (q (q (w 0xdb2013c42f004d 0x252212bc66b0d06 0x2cc21f42758bc2 0xb0e0c4898f0d0e) (w 0x33653687f70199 0xa72163c4750a01 0xedc0bc427584ea 0xbc61bd889c82f3)) (q (w 0xdb637980c31329 0xac2116c22d0b21 0x17b448243738182 0x15641eb437b8ade) (w 0xd4c506437d8026 0xa2416883b28737 0x1f2418f86f485a3 0xe8600c879a873b)))) (q (q (q (w 0xe9e2608aab0962 0xb1a1d0c01d0741 0x181435542c782d2 0xece2cd8a36875f) (w 0xe82164c3190591 0x208a1dac4b70996 0x298438b43b782ce 0x128c05683c0879b)) (q (w 0xe821ebc48714ce 0xd6c46543e588de 0xc942f7860e87cf 0x1804596866e87eb) (w 0xa2415980ed0536 0xb4c09a429b859a 0x293c4d887f08867 0xd7446f443d8976))) (q (q (w 0x12f43fb443f872a 0xfd42b787cc88af 0x1b1a1fac7d50dd6 0x275a22ec7bb1566) (w 0x1ecc47885350bda 0x1aca25bc7bb0f6a 0x26b2265c0e101ca 0x126c244450989ae)) (q (w 0x9cc01545138966 0xcee19d80388057 0x1cec1eac3d5090d 0x12cc20b87f08a37) (w 0x1e142fa87748a47 0x15662fa88068a4b 0x1e24267886d0f05 0x1dcc29283691362))))) (q (q (w 0x1c142db80070ed6 0x1dd4324847714f6 0x1614284888c8b0b 0x1dd432487730e76) (w 0x3f404181328a13 0x16842bc857b0486 0x1e0c44d88ef0b26 0x17e425d87790ef6)) (q (w 0x1df43b687730e1a 0x11dc53d870506d2 0x16dc003876b0a4a 0xfc4252814d0882) (w 0x5ac372887f01a6 0x1dd43248509128e 0x78eee 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2576128490155799620174094440783916),(3,1085478024068268072),(5,1823994134176776196),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1966243),(18,16107708528),(19,490930293943975942),(21,596749969941091719748711989381),(23,17047003262),(26,108312969576589),(27,9445818456958840709280),(28,1474612),(29,62870636594538024132509831),(31,628950012817067022547109953668),(34,468430992672219143),(37,1013427576856043632),(40,126457260597391),(41,122060220457095),(42,936859236566360199),(47,3837377661683498295301),(49,32989040255009),(57,14905541226988472623148),(58,1067422939064213533),(59,106115288719412),(64,918838238302544004),(67,4422080338314117699579800034803847),(70,123708011634800),(71,68009715161149554038136982),(73,68010157747890537482051728),(74,8302025743298309906577),(75,139103321989303),(78,262474118076930293647676858374),(79,62870046294216368882516103),(81,69827377856572),(84,4564091872093458728512109260570781),(87,103914654621847),(102,8117526769664288407665),(103,116560313417877),(104,262460819671553603842240454660),(109,711158755839918406166711450723012057558737194826812686367),(117,1153045214363517088),(118,1491011),(119,596755108134178589692453453983),(120,2398355985748245798933),(121,1080970020957642805),(125,571992890830946335),(127,37783433390990833404936269),(131,35738154885151),(132,8707908163812835532964),(133,140204712927451),(134,89620802142363),(136,4685765759488022167574),(138,8892371093253386739845),(140,4021660454836207198228),(141,2150098843603716459575852614696964),(143,12886392889),(147,4685981958661636407358),(154,292768064666533917),(156,105563720646689),(157,14430142518),(158,1736758),(160,1031445275242733716),(163,67103315957858958371430554),(168,2398355983549021282333),(169,2066174959939888488456),(171,2398355983548215975953),(174,4611978783192244264977),(185,9298240004618901397700),(186,68725651185693),(187,5192923322689463487415883728756756),(188,527400239504812618151795007529),(189,626470203840253964546456395924),(190,38388006967747942472499229),(191,7268580177124371767356),(197,9298118379386046562428),(200,35738289143840),(201,10773348923201055662084),(203,1153045214430617760),(204,596756620619618681836570779817),(208,8449478085502700003490),(209,594281345004088332439992287366),(210,810742502202318980),(211,1026915284316102788),(212,1026919682631049348),(214,4706086063827157612110217707167764),(216,4169256928723025199145),(218,3837386668882283233287),(221,10846928735012546469894),(222,727939572774486836410090438662),(223,4685968447862754230310),(227,131400163369022),(229,4686035975465530138644),(230,1153060607929049303),(231,2576128490155799620174094440693791),(232,1035927981531652233),(235,1013431426489106595),(236,21103847469929265442427937297250295849),(238,1835191),(239,563013732344258651),(241,279808000370424893023302664236),(242,1148557009375371469),(249,586853704731351957705168593062),(251,56631627399206),(252,9335137996365679403184),(253,123709353599124),(254,311992928758686608703401328670),(258,1139540463197888669),(259,572025879736918108),(260,1135012671898640540),(261,1031445275242373253),(262,680074332206170120),(263,4612140912779635007517),(264,102266259734690),(271,4685981958661636341798),(272,12953510000),(274,8412544059460069523588),(277,8449599694788474675347),(278,1135037413527748797),(279,125359158239381),(284,17614360195764928077464281604348329988),(285,4685936896273862246447),(287,1013427027905683604),(288,468430990793498671),(289,71939388270291888180371598),(290,1035927981732978822),(293,7637681711578803675270),(294,59380540940356),(296,4685765759487485222944),(297,2398355983548618637329),(299,262462633466165444101101944862),(300,76171182117838039713104068),(305,4686036006805034360880),(306,554003234286264358),(308,277330607474187983474303238160),(309,60480052568102),(312,633901773564405265466955940000),(313,1085469776657268881),(314,309520072654903379856997130260),(315,9408852904619977990301),(316,1085473625552068770),(321,72845676707536997238366249),(322,8227819848115755081766),(323,4685981958109330333737),(328,279807395833728110513388732462),(329,14646976032994075500562),(332,270246767524872212),(333,309517048569435384261571362857),(336,9335137994716412084412),(337,140200686117036),(338,468430992672546863),(353,4320462763232461652628909836378153),(355,9445746396615486447761),(356,522453294594301981),(359,8560226112736668975239),(360,35061247124809994245414953),(364,869298643609600052),(366,292763115857453076),(373,495452590638030889),(376,7121271975399778410631),(385,274752016621166614),(386,9445881507353287975057),(387,123709756268701),(400,157908631861047200754963323570142096556038),(403,563012082002665501),(404,21104030014092484674631916113218715694),(405,307041168638452088749129302044),(407,7896075762191297388599),(409,851279847053607069),(411,9445872500151751557277),(413,106115556941876),(414,572025879400980509),(415,671067132951445512),(416,9445746393866841956512),(419,1139536611954237588),(421,1842008532686258180),(422,1736887),(423,1031441425005715589),(438,954862636805177372),(439,257522661737749243734482346016),(440,139103322218524),(441,959370086870974611),(442,139103322153108),(443,125908377215139),(444,571987392802971689),(445,4612194982366664163396),(446,8043739796118229385349),(447,495453140528439366),(448,4169459613797343305769),(449,77076917076195895931232297),(450,860288145685758111),(452,1144019320927789214),(456,31435871794158842960797728),(457,4611978786491785977904),(461,4611978784842518552608),(462,963875883843559485),(464,131956026753228),(467,1080987620459790493),(468,68010194889103056108527801),(469,7121298999747529670705),(471,314473948358577368148579205150),(473,2576175538829833561149505236582446),(474,1139542661952815261),(475,9445746393866707673247),(477,15053115172981817532478),(478,69827377520690),(479,67103315764164038528655458),(480,887298196832829572),(481,896305396087570564),(483,178125984538628),(485,1139538264443166921),(486,1008893186472861749),(489,1044961021121699973),(490,1031445275578376398),(491,67103500542409778654257286),(492,125908376780933),(493,65894316409826377138217092),(494,1026937276964839556),(496,179225630400518),(498,8855450585157538005193),(499,37781330191918563210821663),(503,557138912068617926376648736870),(504,9445746396616157946057),(505,1035945575865442438),(506,594280134712952920388540039221),(507,125908847083733),(508,8449622212786611527828),(511,72846340790325854235574436),(518,9445746397715132317841),(519,623994323909329234525431701700),(520,563013731471810620),(522,923326993851793540),(524,30240126844950),(525,932334193106534532),(527,508963938873499696),(528,986377388634980484),(529,549710361891450029595083333673),(530,119860593524899),(537,292768064666525725),(539,1153060607929000124),(540,70126110248358183530209478),(542,9445872508401511735497),(543,628928551911508765459253493792),(546,62126769553425),(547,508966138500735024),(549,69827377619015),(553,7859218300092588294291),(555,123709353599123),(556,76473450493253093336817872),(558,72542264440274665255403574),(560,1376313),(565,72846562295392469364818062),(566,8302016734450324963473),(573,8892375589155761168519),(575,9445746393866841890961),(577,218259098591250),(589,549711876443420927077513339014),(591,139102516707485),(592,1139534415548391605),(597,35062833733974060490432557),(603,72544035706072435863879734),(613,7932964730244871258176),(620,1148541615004631244),(625,38387453520367191903887401),(629,1148538315798208669),(631,1004420928631717918),(633,8302025738900263403679),(634,1013430877136019610),(642,77078319244940828349309135),(648,34088551882783),(649,76472749431399452079571078),(653,69219305189672520131084328),(655,120410818715796),(657,9445872508401713111253),(658,11275321384),(662,8892344070555909496992),(668,72543740499637508886487197),(670,4685981960860659482665),(684,2089160),(686,1139543211976859805),(687,563017030409134125),(690,522476387627212868),(692,8302034749398522790045),(693,563013732343971899),(697,572019281996062765),(702,13429788193594314162220),(703,37480722248663321169739820),(705,9445818459157327061168),(710,1080994217999302828),(711,9445746396066267529375),(712,1135037413527748780),(716,4169432591651031146543),(721,21104030011616605038728964089338888248),(725,5192928280800945839002051273105598),(729,1144046262788341934),(732,4686036006805369921598),(739,571992890495336480),(741,5152358504997523792227912499404993),(743,106113676853276),(745,69826370871355),(749,120960574726291),(750,3318039),(769,3726535067654991224852),(771,69826370846779),(777,69823350833183),(778,4612235513113438691357),(779,1044961021927006341),(788,252230719479586836),(790,98966516703367),(795,117658213589013),(797,1148557007965921468),(806,1031448024424554697),(807,571987942692929567),(808,1787965337157812228),(809,633901471333153050184327233708),(810,1751958533056086060),(811,262470492037476332793191841836),(812,1139511872942481555),(813,2150158270771006118243477641109550),(815,959370087072440467),(817,8302034753246343700625),(818,139101174472756),(820,3252519),(821,1769972931565568044),(822,32039854985043497856811012),(823,1783483730447679532),(824,14499618272979467206722),(825,1819512527466643500),(826,1842030525603495980),(827,495452590436827177),(830,3252551),(831,8302025743298712903840),(834,563012082741321796),(836,9335137994716411928752),(838,4280108551392136077348),(839,3318085),(840,224305472905220),(842,3318087),(843,3318097),(845,3318111),(846,626470506219336877185846263984),(847,571992890562445343),(848,1153060607593291957),(849,1135030266232430748),(850,756685010740740136),(851,1026900988382969956),(852,76472859940697968619978892),(853,32040039506528530462162974),(855,109960961769604),(856,116558031536260),(857,864771401797632064),(859,139103053717710),(860,8043748802220925706402),(861,33854018585804027250196524),(862,1143994578694602878),(863,131951194325124),(864,117657543164036),(865,819742003734659205),(866,657604719426961424),(868,1153060607929049247),(869,32989040254996),(875,8302003224201131188381),(883,572013781216206879),(887,819735405523927094),(893,1139527816062607517),(896,1472735356159115308),(897,1139540462392680636),(899,711654507393851420),(902,8892362086054467592393),(903,711649014467035166),(911,572019281391763503),(915,463926291520200745),(917,572017630178107414),(918,1080963426908545158),(919,3726494533608875917317),(921,463901001746030614),(923,8707908163813171175630),(924,1035908187637710950),(925,8302030245798761267240),(926,123155101302916),(927,1153060606586691772),(928,633893310382759229058416877628),(929,3726494533608876048404),(933,33249297426074484129325094),(935,38387232159433359519793199),(936,4169432565808682549265),(937,76171182117838040518459593),(939,8892344070555641061533),(940,572025879535214623),(941,262463237744594295481530769412),(942,4685896363877215756310),(943,8892375595753301155976),(944,7859209291242790887558),(946,131956697792617),(948,9335137992517187403981),(959,69825297080375),(963,8301967182756440096913),(965,9335137992517186986129),(966,572024230267854903),(967,1139543211171651741),(969,77076917076195892777115698),(970,522448346657619987),(972,864790092891242603),(974,141304224686144),(975,31435871780643096209276935),(976,72543150154257864512987270),(977,9445746397715535241373),(979,680074333749919782),(980,257522056352479712537055928326),(988,4058752127206894788649),(992,562980743304069149),(993,157908631861047200754963323571792169304070),(1001,20605184028558946320634807850232938518),(1008,292763116058705949),(1010,37783101282012172315336733),(1012,9335137998564702724284),(1014,1004372544281042975),(1016,9445872508401713119436),(1017,2515288684753360269625641346121769),(1018,4279937392065435312148),(1021,4685981958111276490783),(1022,572019282063188035),(1023,4685765761687112384543),(1024,139103322153156),(1025,8892344063958369771656),(1032,4169450606598088564777),(1041,9445746393866707402911),(1056,633901471333153050184327495884),(1061,32039412231650634287644678),(1065,1139516821281816738),(1070,4685968426419123314710),(1071,7859141737249185743005),(1073,72846082454832482526281868),(1077,2398346976349900759069),(1078,69827377741886),(1079,572025878461472799),(1080,572024230469492798),(1081,572025875844210733),(1082,837758051981418645),(1084,34088551882774),(1085,572025879938170940),(1086,846776247090577545),(1087,1013428127551529110),(1088,117111478452357),(1089,117111478722693),(1090,9445746397715534962845),(1091,2398355983548215984145),(1092,1067469668241768548),(1093,1013427027636887685),(1094,9445818456959444811977),(1095,1148557007965921461),(1096,631425893006363295082123698357),(1097,508967237945262128),(1098,30240126828564),(1099,69827377872990),(1100,123709353992393),(1101,69827377872958),(1102,7010591510957521100935),(1103,999917328266420359),(1104,572025878461554743),(1105,1148557009375502524),(1106,1148557008301629628),(1107,126459139850345),(1108,9445818456959310438560),(1109,139102986403949),(1110,9297870651718048931895),(1111,14905446628856175190060),(1112,139102516387988),(1113,562980193548083220),(1114,571987942693027871),(1115,4280113056093489889316),(1116,38388006981257641843245101),(1117,68723168157725),(1118,9408924968812025708745),(1120,66196547783641049131622548),(1121,572019281996005438),(1122,8302034745000006516893),(1123,8560226109437798326405),(1124,72846562326919316090921136),(1125,4611978786491785977888),(1126,563013732343971891),(1127,72845197092194933510815880),(1129,959379434061930644),(1130,995399429887311988),(1131,8892344074403931758751),(1132,2576140874392818175220633540509726),(1133,1044961021927170212),(1134,4685765759487552258079),(1136,981897982156128310),(1137,1135026966690889852),(1138,4279914871868275204132),(1139,1139531116677685405),(1141,279253966913970214),(1142,571992890495377446),(1143,69827377856604),(1145,1080981566702592101),(1146,72845455256526777952116878),(1147,4058752127208774164559),(1148,851249057237991516),(1149,1080989268317282413),(1150,563017031415865413),(1151,797172872333688864),(1153,122060220211335),(1155,8302025743298779676831),(1156,463904850170945567),(1157,69825297104947),(1158,125358687789161),(1159,2150170653798176453410861072367660),(1161,1044961021926867077),(1162,1031430430090666036),(1164,66498779238544706425299091),(1165,83017289097269),(1166,37783211921946417150992404),(1167,4685981958661636603974),(1168,1031445275242299525),(1169,959367336615452819),(1170,8117526764718096695360),(1171,563017031214342189),(1172,959367887847710748),(1174,562985691307704349),(1175,851268844621643832),(1176,292766964819157021),(1177,1153060604975915181),(1178,572024230469492830),(1179,8412562077158187901096),(1180,314470321470415540720478142508),(1181,1080981019094589574),(1182,117111478526085),(1183,9445746392767196111008),(1184,9445872500153832251552),(1185,72846082535908822301819039),(1186,9445746393866908729503),(1187,9445818456958974943392),(1189,1787965339640979460),(1190,69827377725500),(1193,5131994375935777747448446611333268),(1194,126457259827241),(1195,1153060609002873020),(1196,1080990368634232943),(1197,572025879736934494),(1198,139104060407869),(1199,1013430327111630998),(1200,1148541614467629206),(1201,9445746396066402181280),(1202,131956832239721),(1203,828762940978290711),(1205,71637415128354257066598598),(1206,66497856797758229383905413),(1207,144296838723706291112892663817567299846148),(1208,71939277553794800009076881),(1210,8892371098750475092104),(1211,981897982155915292),(1212,4686022496006085025847),(1213,9298194926832661831741),(1214,1135017067729657917),(1215,131954817966121),(1216,16913301621),(1217,9445818456959444811983),(1218,1035953270835454006),(1219,4169432565808682532881),(1223,4612172464368527310884),(1224,1044952775589658724),(1228,4169256927623245013024),(1229,262460819745340580137078677510),(1230,968361341395042451),(1232,34088619008019),(1234,1026918033095172228),(1235,3837386691973973729321),(1236,123159933731020),(1237,7674777890300112208007),(1238,981897982156013608),(1239,139102516584605),(1240,139102516781257),(1241,981897982156210240),(1243,1144034165945630846),(1244,62129588469840),(1245,33249297426071185527193622),(1246,4685936896273862271023),(1247,279253966913945631),(1248,3726494533608876089364),(1249,572025879736918076),(1250,563013731270221853),(1251,69827176046639),(1252,9445818463005818880111),(1254,116558701961237),(1255,14905446628856040955950),(1256,32039965719552235623956508),(1258,4280131070491999150116),(1259,4280131071041889673284),(1260,1139516820879220900),(1262,4169459613796068098093),(1263,959356339216719933),(1264,101167217795220),(1266,851216067862134816),(1268,4686035980413735206944),(1269,4612172464368527114300),(1270,108312969494662),(1271,4611978784842518364191),(1272,4686022496006420889679),(1273,118207567093831),(1274,118203875909655),(1275,3726535067654991265837),(1276,77380144848953015792959657),(1277,1000289707807993887083500838944),(1278,119861130412236),(1280,463926292258414633),(1281,122060219670551),(1283,959366236432547868),(1287,1044949476249747589),(1289,2398328961401165709343),(1290,117111143178387),(1291,69826370822199),(1292,67103315980310429141753894),(1293,1139536612759609513),(1295,6087948019062444695620),(1297,117658347823127),(1300,35737819299871),(1301,12027772589199156068430),(1302,1013398437381013534),(1304,8117526773515532419205),(1305,468430992672694351),(1306,77380144857960215047700649),(1308,4685765761687112572960),(1310,9445746389468392456351),(1311,1139543212245655765),(1313,8744279165676620128324),(1314,633901772789295193214147141700),(1315,7010591510958125006983),(1316,968384431474663519),(1317,572019282331623472),(1318,1148557007496159389),(1319,125908847075529),(1320,12282298408),(1321,139103322153093),(1324,4280153591239049781284),(1325,571992890830938160),(1328,69822679785503),(1331,14765695109),(1332,14429438019),(1333,4280113054993776877613),(1334,990909029500035205),(1335,572025879736934462),(1336,1013428127148531847),(1338,2398328960301452754964),(1339,727940178971584252433408524294),(1340,562985691240456221),(1341,9445746393866908999839),(1343,572024230469156911),(1344,35061247097784547854753812),(1345,1080994217999245484),(1346,999917328669073543),(1347,12027849154241111842822),(1348,1157557610485874752),(1349,4611978786491785797661),(1350,8892375592454497812616),(1351,125908377215124),(1352,4685981960860726730799),(1353,4686036006804967055391),(1354,4611978786491785805853),(1355,1139543212447015076),(1357,9335137999112780685444),(1359,9335137992517052792977),(1360,120410818699412),(1361,69826370846771),(1362,468430990323638319),(1363,68727664771132),(1366,2576140873485828577022894038941727),(1367,123709353795741),(1368,572024227046481959),(1369,508942496047759377),(1370,4685725226540479012886),(1371,38387195054275478918782998),(1374,1044936280432255139),(1375,48519174853271107922676982811491205124),(1376,571992890495377430),(1377,4685981958111276572703),(1380,35060915042878772329218053),(1381,9445818456959310487711),(1383,131956697989225),(1386,2150098845719558045365482201071620),(1388,1076416942568824873),(1389,9445746396616425996447),(1392,65894058146376852752597022),(1394,131956832010345),(1396,8302025738897511932049),(1397,139102516387987),(1398,802220208143072927155820462084),(1399,4279914873517609754644),(1400,8560302670631463428232),(1402,35737819324447),(1404,9335079445721427574984),(1405,1044949476249731207),(1406,139102919499972),(1411,42540448154296152099453737660669501601),(1412,9445746397716005118153),(1413,810733704968315012),(1415,9335083949321390563534),(1416,178128199131140),(1417,4058770141607484596265),(1418,8265123246852460323013),(1419,4685981960860659916841),(1421,123155771826209),(1422,1085487370991116421),(1423,1080933736537448515),(1424,4685765759487887794205),(1425,4169256927623245013021),(1426,876598),(1428,4686035980413533855775),(1429,8302021238599640678559),(1430,8052379075887457752606388582162453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741951,get4 s2741951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe448c8a610e09 0xc2c37285db02d6 0x23bc051817d094a 0x1df43b687790ade) (w 0x21fa041c5250f02 0x146c22b8a151616 0x20c32683cf151e 0x1dac3bb80070d4a)) (q (w 0x22ec372408394a2 0x20c441888b0072 0x20e528876b0eee 0x1e042928a6f0ef5) (w 0x29c438283690bf2 0x1dac3bb80070a4a 0x1e3ba808314a2 0x191c1f881cd1359))) (q (q (w 0x1e0c3ba89b10976 0xb22003c777000e 0x2abc01c40838bd6 0x31e063803881fb) (w 0x2472099c4730ed1 0x271c2e042c98bde 0x87452544738b3a 0x56c05c8a74843b)) (q (w 0x11b623a846c8a13 0x201a23ac4e11031 0x13e423c846d11ce 0x45c0b2837108ea) (w 0x238c18f89b288db 0xd1401c447592ee 0x6560ca8038868b 0xe2155c2ab0071)))) (q (q (q (w 0xab401c42af855e 0xcb61968038855b 0xe219cc3390071 0xaa401c42b18562) (w 0x32e14a80ca8553 0xe2061c0c30071 0x30401c40bd817a 0x32606480388183)) (q (w 0xe217bc2f70071 0x21f401c419b8336 0xbce17980388a37 0xe219ac3350071) (w 0xa5417f419d833a 0xbee14a82fa85ff 0x69217cc29505f1 0xa540d441a5852a))) (q (q (w 0xa9e15380388353 0xe21a4c3490071 0x24cc01c43338666 0x16164d780388a4b) (w 0xe22cdc9370071 0x114c01c45a793b2 0x16be447803888a7 0xe22dac85f0071)) (q (w 0x1a8401c4601940e 0x128625080388c17 0xe2307c8830071 0xa54067467b8ec2) (w 0x15762ae8038819f 0xe2340c8910071 0x278401c46839286 0x1a2e37d80388d0f))))) (q (q (q (q (w 0xe232cc6590071 0x286c01c43d387a6 0x7ce14a81f28d43 0xe230bc6170071) (w 0x24a401c40ef81de 0x1b8614a8b0a8d8f 0xe22edc5db0071 0xffc01c4225844a)) (q (w 0x1b9650a803887ff 0xe232fc65f0071 0xa543cc41a18342 0x68e0d180388dd7) (w 0xe21a3c3470071 0xa5431646ed8e5a 0xd3e1a78038852b 0xe2316c6a90071))) (q (q (w 0x249401c427184e2 0xdce1b980388d53 0xe20c5c18b0071 0x17ac0d6403986da) (w 0x140c2ca8a2a835b 0x134c26881ce86db 0x21b422786aa839f 0x20ba37dc5ff0c5e)) (q (w 0x1b02141c5f30506 0xe8206fc0e301be 0x1d6a396c4b5098e 0x1d1e14482bb06f2) (w 0x1d1a3adc0bb1591 0x60c16688eb06c6 0x18dc14e4183830e 0x25ba0c3c30b0686)))) (q (q (q (w 0x24fc26c4747942e 0x1d8632087a302d6 0x14cc2a087531059 0x271c32d47538b6e) (w 0x27c42df81df0602 0x3fc44b889b0146 0xca20efc5ff0bce 0x134c355836506d6)) (q (w 0x4c570432989a2 0x11941f245bf8032 0x196e1698a1287cb 0x68a3b4c31b1565) (w 0x1b942008409009a 0x68e324847e809b 0x231a13ac5ef04e9 0x137c45e476d87a2))) (q (q (w 0x1de62b781de8edf 0xfbe1f785b70741 0x29fc28584d30521 0x17842f1828f1216) (w 0x17a44b288550572 0x166a148c3691092 0x21d405782fd0196 0x223427c8649023a)) (q (w 0xb6c14884771006 0xfac38d849301a6 0xf5c0568a711206 0x12242518859078a) (w 0x1d542fa8a67090e 0x12542fc84d70f6a 0x2b62fe80ed149e 0x226c3e7803f10ad)))))) (q (q (q (q (q (w 0x90c1b4859310ba 0x29c402782db0e36 0x1ed424480ab0e72 0xf8c42c80d31462) (w 0x17d443f84650bf2 0x59c48340af8bfa 0x2bc05683ee8523 0x126c00e40ad9132)) (q (w 0x32c43f84930036 0x2be44c8a670dc2 0x2a521ebca71099e 0x1aa408f818b06ba) (w 0x223446b86bd0c86 0x1afc37781590ede 0x183c2ed86010d8a 0x17f4538809507ae))) (q (q (w 0x29e40c54095899e 0x176c300870f0d52 0x20401a82aa823f 0x13c17e85cd0142) (w 0x240c249880308f6 0xd6324847707d6 0x5bc01a811f0ddd 0x223427c86490c86)) (q (w 0x133c44c85fd08ee 0x176c243860f012a 0x19c4349836c8103 0x28612685610ae2) (w 0x21a208fc4d309a2 0x1a1439143d78d0a 0x213a23dc3d7023e 0x11ec42887191526)))) (q (q (q (w 0x14844b2803f004a 0x21342ca872a88f7 0x219224ac8510f9a 0xe54185831f0c42) (w 0x2843ea86fd029e 0x15b426984d106d2 0x25741ca40a1849a 0x1f641eb814f06b6)) (q (w 0x15b405088670dfe 0x165442e40a1849a 0x284392870b0e42 0x3b423d849505b6) (w 0x1afc1f5849301a6 0x2862908965099e 0x1c221adc4b70f79 0x1efc3d987bb023e))) (q (q (w 0x2042fa89650142 0x183c24385db078a 0x14842fe80ed149e 0x2ba040c095015a) (w 0x2062678081052a 0x21fc08684f50849 0x6204ac0e90782 0x2861f5887f12be)) (q (w 0x13e4324803502dd 0x22642fe8477111a 0x5ba01ac48714ce 0x192c27b84fb08f2) (w 0x256c3fd8722821b 0x21bc427442587ae 0xd6c21288510e32 0xd6e1e280250a42))))) (q (q (q (q (w 0x256c31988ad0f79 0x18841ad810c884b 0x43c10183091506 0xaac212802e821b) (w 0xfc01283a9074a 0x7fc123808702de 0x19fc12185930b66 0x128c1d083e507e2)) (q (w 0x1240278035021a 0x32c04a80a10922 0x293c2fa8a67090e 0x226405685210bfa) (w 0x135c05740358102 0x176c055887f003a 0x62a043c899002a 0x1aa4321835d10da))) (q (q (w 0x1bbc35e88d7111a 0x17d40578a670d7e 0x138453880810bfa 0xe5201ac087006a) (w 0x1a14195408193be 0x86c38e87190e42 0x22545308ac10606 0x259414486cb0e9e)) (q (w 0xc2c22e40878a42 0x1ef410286210f4a 0x1eec12686850ada 0x22ac12640958f66) (w 0x214443383d7015f 0x25436580870616 0x198c05982e7022e 0x226405080d30922)))) (q (q (q (w 0x17d424383c514e2 0x17f4056803501fa 0x11ac00c4087949e 0x101c08e85c90946) (w 0x21c23b888d09f2 0x2842488049009e 0x21e01a889907d6 0x1ca412785571579)) (q (w 0x1acc4e0870f0c26 0xa2416686d705f2 0xf0435e84770eae 0x21c35386bf0dde) (w 0x17f452785f5090e 0x2fc07e8a6d0166 0x8e201ac489006a 0x1b2c12683130ac2))) (q (q (w 0xa243a1818d031e 0x1bfc53086de810f 0x21a2043c0870172 0x21e043872314c2) (w 0x21c4288a610e31 0x25619282c8810f 0x21c37487bd0172 0x269a043c0ed05ce)) (q (w 0x9fc4fc40a187c2 0x1d6438540ad8c92 0x43609c8a391512 0x1c9437f89310fb1) (w 0x2441218593021a 0x2b40b7820909fe 0x1b428d830b045a 0x21c16d80151006))))))) (q (q (q (q (q (q (w 0x34c070848b078a 0x1ae42fa846509ba 0x2a3c25284bd014e 0x12b400e887f0156) (w 0x12ec25c801b0bfa 0x1a3438c4091806a 0xdcc0c0802f156a 0x19240d984ff073e)) (q (w 0x24422982fd000e 0x122c1e2808705b6 0x119426e80d301c2 0x12f405385fd0bea) (w 0x2ac5478981094a 0x12e4256801d10fe 0xdca003c0350976 0x892048c3c5143e))) (q (q (w 0x192427f839f015a 0x17fc47c8090821b 0x1efc3d989850f7a 0x12940438981000e) (w 0x17f405384bd0976 0x38406985f90bea 0x2ac24583c5151e 0x12e4256801d10fe)) (q (w 0x4343e74007806a 0x21e185822d1472 0x43e42b897b10f5 0x269444d82291391) (w 0x1f3c32482f7034e 0x21c1568373021e 0x53c1b482db0a22 0x21243da871b0bda)))) (q (q (q (w 0x1c42b86f910b2 0x3c25e84bb094a 0x17e423285f50bfa 0x2ac26e8a8f01c2) (w 0x12e4256801d10fe 0x81c42a4007806a 0x21e42b88591092 0xdec56080f307e9)) (q (w 0x184418583c50122 0x2a4c42640918bfe 0x230a048c0910e32 0x1c8c4328369023e) (w 0x3b4048884f01e7 0x219a048c981078a 0x244087c85107ae 0x1a143de4091878a))) (q (q (w 0x24208ec7b30f76 0x21c1e2811d12ca 0x384547848b000e 0x21fc2fc80d30156) (w 0x12942fe801d0bea 0x12f425c84ad0976 0x240c1254007806a 0xf3c54780918806)) (q (w 0x2462428090823f 0x4e642787590e31 0x15bc012c0250fa9 0x3cc16d824d10ba) (w 0x259408e810f0272 0x7c08f80ed0bea 0x164c043848b078a 0x1afc538804f0486))))) (q (q (q (q (w 0x47c048848b07a2 0x13742fc80d30bfa 0xf9435c85f510fe 0x12ec252801f0742) (w 0x1c01a84b9095a 0x90c1b481c6810f 0x1ce4538804f0e36 0x1d54048848b07a2)) (q (w 0x12ec42b88590f6a 0x21c23b8007006a 0x13742fc887f0bea 0x1c12079c5fd07c6) (w 0x43e44d836905d6 0x4e408782eb0f05 0xdac4258676821f 0x17fc44d861506ca))) (q (q (w 0x1c243de876b0a06 0x43c59287b30dd2 0x43608682fc821f 0x1e1439982250562) (w 0x43c23b87bf005e 0x200c20382430b8a 0xf4024804f0122 0x12940748017001a)) (q (w 0x1c01a84bd0976 0x1c342fa844108ee 0x137443f80d3010e 0x3607985fd07c6) (w 0x1a1c15885910219 0x1a941e087330402 0x200c1e8848513da 0x11dc25c84bb0806)))) (q (q (q (w 0x138c0d18734805f 0x126008872900de 0xf8c04888810835 0xd7405687348123) (w 0xbc16d889b0092 0x17f41f1887f01a6 0x8042c8876301e6 0x29c404884b90976)) (q (w 0x1c23b84dd001a 0x1d9c043870d006a 0x3453880910e62 0x21c23b8007006a) (w 0x362fe84dd0bea 0x1924265835d0101 0x1b1451e82db02b2 0x1cc437187670ec6))) (q (q (w 0x2444b8813f0022 0x164c235804f01d2 0xd425e84bb001a 0x21fc2fa8477000e) (w 0x17f404383e309ba 0x6cc32785be801b 0x17f432488e114f6 0x1cec230861108ea)) (q (w 0x10044db85570bfe 0xf0c1e085e70bea 0x640eb801311c6 0x21c23b800d07de) (w 0x12b425c84bd000e 0x1e01a84a50976 0x3625784bf0d71 0xd7438986830f8d)))))) (q (q (q (q (q (w 0x1dca017c74506d2 0x283c40f85570846 0xbb435887ad022a 0x2a424980e101ce) (w 0x18f425887c71052 0x58c4a284f90c92 0x29c423b84e10e8a 0x12631e8304806b)) (q (w 0x13e23b864914f5 0x226c43684a711b1 0x12a44a64081929a 0x2012040c31f0102) (w 0x1bcc2908959006a 0x4bc41087df0102 0x1afa01ac35d1136 0x178c4d340878202))) (q (q (w 0x17e440f4091856e 0x4f2074c8190153 0x17d441440f3856a 0x224c126857d0896) (w 0x28ac2058a33078e 0x19cc34a868f1032 0xc0441086750d6a 0x140c2f48a6b071a)) (q (w 0x43629b837f0722 0x258453880e10d61 0x206c087c8290e26 0x206442e865b100a) (w 0x434010805f0376 0xc04337866901e6 0x9ac0238821071a 0x29ac1c8837f07be)))) (q (q (q (w 0x3ce28185e90a6e 0x11341dd8137021d 0x28ac40d840b0892 0x140c0108819100a) (w 0x8629b837f07be 0x28ac0ea840b15d9 0x8400589a11336 0x19cc33a868f0d2a)) (q (w 0x9ac02387df1042 0x17a4535839106fe 0x14dc07983970a06 0x4362fb88288043) (w 0x8418186070f5a 0x17d440c402181e6 0x181c08ac829021f 0x47e2778492823b))) (q (q (w 0x18cc302844909a9 0x35c40c811f0f1a 0x19cc34d80d307be 0xdfc0798021023a) (w 0x17a429b8a6b0722 0x432010c8210a06 0x143c217857d1136 0x266c12f81d51626)) (q (w 0x19d435a80210f5a 0x29ac0798397023a 0x11c2f485031042 0x14dc1c8837f04d6) (w 0x3ce10c84aa8043 0xdec4e2802901a1 0x1462068c56f131e 0x226a086c557033a))))) (q (q (q (q (w 0x15e408ec86d155a 0x15b4086881d0af6 0xd4389802f0fbe 0x23742d080da805f) (w 0x1f7c41085370042 0x860aa85e705b6 0xe41f580671005 0x8440e819d0562)) (q (w 0x55421f830b063e 0x206c40280350e26 0x189416d82b303a6 0x2064017835d1032) (w 0x206c0aa82db0736 0x8638988190152 0x1dcc2fc8ab7103d 0xb6c38980d70042))) (q (q (w 0xd440d40219032 0x14844ac889a805f 0xf9c0108804806b 0x3a401a871302aa) (w 0x3a401782db06ba 0x1ab426a40219032 0x179431884990906 0x294c54d8800805f)) (q (w 0x1ef201ac0070fd2 0x1f2206dc8370bfa 0xf6a086c0970bfa 0x191c0e681970e7e) (w 0x12ec529816710a6 0x1cc43d28801000e 0x4343d687af0e12 0x47e2fe87b0821b)))) (q (q (q (w 0xd9c06d810d1056 0x436118835f06d6 0x1d72097c0070f89 0x4bc3e3413781ae) (w 0xf7c2938a188273 0x2460d98090827f 0x62e1a480c702f5 0x10220d1c1b311d9)) (q (w 0x20d20ddc551163a 0x61c41b41c78b2a 0x6541514187865e 0xbdc16c83ff075a) (w 0x9a0cac27f0c7e 0x143444a88b7016e 0x9e28185370bd2 0x26c04c815900f1))) (q (q (w 0x28ac2058a33089a 0x19e432e869904ce 0x29c00586510696 0x1b403386d10d82) (w 0x63c0f7805700d6 0x6540138181031a 0x6dc0dc88070aae 0x140c135837f0356)) (q (w 0x1ebc3f187490a6e 0x164c3e4827f03a6 0x20d42d2882f0b5a 0x266144818680f3) (w 0x1f0437a816b1055 0x2641d888a3106e 0xb6c41a863f0f26 0x2663d782890bd6)))))))) (q (q (q (q (q (q (q (w 0xbdc48a81990421 0x16b403c882d0132 0x1f2413f87490b4a 0x28d44154079906a) (w 0x18fc13f8079100e 0xcfa03cc8350f92 0x288c11f8057029e 0x139c26c84030e2a)) (q (w 0xe0c0fb863507be 0x6cc12686f5078a 0x20ac416882f0ec2 0x201c40c85510a9a) (w 0x18fc2eb85d50ada 0x2663ba87af05b6 0x26e40384771055 0x29e3ba82830f5d))) (q (q (w 0x16ac416858309b1 0x164c417838305d6 0x26c41580990be6 0x1ebc31f88071032) (w 0x1f2403c80a70eea 0x12c4154079906a 0x27f2025c0790f92 0x59c2c78a3d006e)) (q (w 0x1e4530871480f3 0x1e640388191056 0x26aa04cc16701dd 0x160439b40a788d2) (w 0x26c457e80ef899a 0x53e3868551079e 0x20da0acc4bb1055 0xb9c31b86f5012a)))) (q (q (q (w 0x2a3a04ac159094a 0x1d428b4187805a 0x1c1e785f5108e 0x1bdc0a788450aa2) (w 0xf3c2438095000e 0x6423382ce80eb 0x2a3c05f873c812b 0x131c25a8095097a)) (q (w 0xf3c2a88075149e 0x53c0c381ba829f 0xf3c03a8a4f096a 0x1d40638a8e80eb) (w 0x121c23b80ee829f 0xf0c20a841b0802 0x1d4372855106ee 0x2bea077c14f079e))) (q (q (w 0xf3c077809508e2 0x2562a8807507a6 0x3be1f589030809 0x121c24e8afb0136) (w 0x1b941e980950842 0x15441e7837700ea 0x2562f3860c80eb 0x29a04dc0bf151d)) (q (w 0x1dc16240a780ca 0x30435f414f8342 0x61e03a8a8f0c1e 0x1ddc3ba80070ee1) (w 0x6662f58a80832b 0x2bba023c0471335 0x6543b941a1861a 0x6de1af871e832b))))) (q (q (q (q (w 0x1ee03d80c30259 0x28aa0dcc21511c9 0x18bc33585df0d26 0x8cc13241bb8c0e) (w 0x10c43c41d5938e 0xd24311404391d6 0x1c41441d78c86 0x7fe41c81f78bea)) (q (w 0x16bc18586370d95 0x206425d88a5149a 0x80e4e686ca8403 0x7de0fb820103fd) (w 0x1c074c52101d1 0x806166820c83ff 0x187c05883310225 0x182c06789cd0402))) (q (q (w 0x15c2ad806b007e 0x734003896b0806 0x11bc25f843b076e 0x191c4a0816b029a) (w 0x7fc2c381f70c4a 0x247c38d40b18b16 0x7dc250896514c2 0x161c012858b076e)) (q (w 0x12fc27b84cf0716 0xf7c0ff864708de 0x7342e540b18162 0xe241d640cf8c8e) (w 0x155c0f481e70b1a 0xf7400a840300de 0x186453d847f007e 0xf8c4b5864707e2)))) (q (q (q (w 0x44e00380cf08ca 0x3e2007c00f0d85 0xb344e6840700ae 0x101a02bc6a10aaa) (w 0x15c03784030a2a 0x3c01f8113002a 0x29ec069814d02d6 0x119443f834108fe)) (q (w 0xacc05880cf07c6 0x1c0fb86250c8e 0xc2c1018664801f 0x81400386470c3a) (w 0x5640c800f801e 0xfe00a84bb0941 0x1fc202bc27f1469 0x2c2422d80570826))) (q (q (w 0x293c32380150976 0x2c3a058c0150976 0x2c1c28040cf8c9a 0x12ec323852307ca) (w 0x214c12481f28227 0x32c30f801b073e 0x9fc02b876d0912 0x1d5c4548557015a)) (q (w 0x2c4067811308ee 0x3c0fb86250c8e 0x15e01f80150976 0x3c0fb864700f1) (w 0xb340bb4079807e 0x1bc2038533105a 0x5ac0b68a31052a 0x11940cb80b308aa)))))) (q (q (q (q (q (w 0x1e408983751612 0x3c0fb86250c8e 0x65401f80150976 0x5425d8a4f00ae) (w 0x201a00ac807001f 0x124a01fc00f09ba 0x114400a8a530dc2 0x65c0b5803f09ee)) (q (w 0x12ec24486470976 0x1b2a00ac00f100a 0x161c30d403f8616 0x201202bc4bf0c8e) (w 0x15c57c406f801e 0x1bc40381cd161e 0x15e00a800f0c8e 0x2cc1d0803f0e7d))) (q (q (w 0x191c4008375039a 0x3c4038057002a 0x3e0078805002b 0x191c03784bb0c15) (w 0xd2c348400f801e 0xd9c55888ea807f 0x3c04b87ae80af 0x136445e880680df)) (q (w 0x279203cc4bb03ca 0x1bc3e4835d05da 0x201c454814d0c3e 0x1e441c86430976) (w 0x28fc40c40798f5e 0x2c658e8402815b 0x652065c1f50329 0x191413840cf833a)))) (q (q (q (w 0x5de03a88088227 0x7c40ca41979036 0x7964598844833b 0x12cc00c41e78166) (w 0x233c0ca41e9898a 0x206c1da848883e3 0x7ce05980b90dee 0x2e428785e31381)) (q (w 0x22c424586f7078a 0x2820fac5f10312 0x26a2050c5031402 0x1ae20fbc4ed09d2) (w 0x7fe1f589b10a26 0x1e34100c44f0d75 0x8162f0890b0407 0xeba104c10d14fd))) (q (q (w 0x3f4389420d8856 0x8660ad8706842b 0x852112c1550e2d 0x38c523422d82aa) (w 0x1234157838713da 0x31c36385b51246 0x17f440c8117097a 0x1bd2116c1dd045a)) (q (w 0x8b4118c15b0bfa 0x15e447e824c845b 0x16240eb42338bce 0xd1c0c541d78986) (w 0x11b43674239818e 0x75c11c815f0487 0x1c0a0ebc14d0462 0x254c04783a10b16))))) (q (q (q (q (w 0xd2412180c71182 0x23e1c280e30986 0x23e047818b0485 0xac40948033010d) (w 0x130c1a486ed0c5a 0x5340eb855d011e 0x1e2a019c23102be 0x7c362874909c2)) (q (w 0xcc00d8011002e 0x4a200fc15f0462 0x50a019c101017a 0x31c01c80df010a) (w 0x21e03d81170252 0x31c01c81210075 0x1e1c00c4039822e 0x1fc360803b81c6))) (q (q (w 0x40c1398039025a 0x1ec23e8087020a 0xe409540338066 0xe1403e827b025a) (w 0x50a019c47d0066 0x22443181230582 0xe61a28333070a 0x1fe0a482bf0289)) (q (w 0x40c01d802b0785 0x23d403f83850202 0x133c4fe808b08d6 0xe3c44d886d0b26) (w 0x209c41c85ff154e 0x129425884c1097a 0x7c23e80390066 0x17f40a6822d0462)))) (q (q (q (w 0x17f40af86d10bee 0xe82015c5fd0e92 0xce1d38adb058e 0x53401984e50819) (w 0xac2fb864b0462 0x8fa019c38b003e 0x136c36783a1018e 0x1b5201cc3a709f6)) (q (w 0xe4366403b8bf6 0x7c3258231029a 0xcc2fb802b0716 0x16e4477403982be) (w 0x13f43a084a5071e 0xea03fc14d08be 0x139403f83810b2a 0x1b7436d85470072))) (q (q (w 0xac32580330db2 0x6542fb838b003e 0x7740af822d05e6 0x86410a8224803f) (w 0x1c4a00fc01f02aa 0x1162015c711000e 0x205a019c4770aa2 0xe64148847000e)) (q (w 0xee35780070d61 0x1b0203fc42913a1 0x65201dc73d0076 0x11dc1f240878aae) (w 0x6e00d803a8113 0x2a12045c4df09b1 0x39c06f408f89da 0x37e27081f6817b))))))) (q (q (q (q (q (q (w 0x1baa071c15f0da5 0x3141be41018ace 0x40e0b28ae8818b 0x1d6a082c2e10331) (w 0x55432d412185c6 0x4a6003869c8247 0x19b2095c5e91171 0x8dc0ea41438772)) (q (w 0x5262ce83b2828b 0x108a0c5c31b04e9 0xb2c0ec419985aa 0x75e29a836c83ab) (w 0x5e20ecc2df0ed1 0x9b40ca41dd8586 0x85613e819483ef 0x65210cc27f0329))) (q (q (w 0x152c0ca422d8aa6 0x8de2aa81948463 0x65211cc54f0329 0xbdc0ca424b85ea) (w 0x99e1408194849f 0x652135c26f0329 0x19c0ca406d80da 0x66e0cd819480cf)) (q (w 0x652136c2f30329 0x70c0ca41c18382 0x7260e481948387 0x6520cfc19f0329) (w 0x7840ca406b80d6 0x7160e2819483c3 0x6520f6c1ed0329 0x7bc0ca41eb83d6)))) (q (q (q (w 0x69e0e981a6832b 0xbf20d2c1d30349 0x74c17f41ef83a6 0x74e0e982fa84df) (w 0x692068c5ed01a1 0x69628e85170452 0x9a2114c1cb04ad 0x8f41024269938e)) (q (w 0x157c15c82bd051e 0x8162ff835d0f1a 0xdfa138c24f0759 0x11407c42738b3e) (w 0x2064270871284eb 0x9f62fe87aa84f7 0xca20eec56f03b9 0x256c07f8369164a))) (q (q (w 0x9fe2ff859514de 0x34c26785df077d 0xda443c88c30c5e 0x17e441e42818b2a) (w 0xa0c0d181d48507 0x75641d85e90b6e 0x2cc0ee81f51089 0x75442188951036)) (q (w 0x20ec0c4854505ce 0x151402f803e83ab 0x7ac0e4883c807f 0x163417c824d0446) (w 0xf142fe80670ada 0x26c424380cd0c42 0xc6c37b88450992 0x20ac404838b0632))))) (q (q (q (q (w 0x210c18585071036 0x1c5c06f849283eb 0x1ec43e98a6101a6 0x45c52688470bfa) (w 0x26c43e5883f05ce 0x206c404882b108a 0x298406f87168447 0x299c37088470926)) (q (w 0xa564d884890c76 0x20f411d870103ad 0x11042fa88470bf2 0x20fc17382950d6e) (w 0x47c40d88091056 0x211411186f70622 0x210c185818d1056 0x75e0c081f50f96))) (q (q (w 0x1f9c0ef85950505 0x211a0fac56f107e 0x20ac0fa82238bea 0x1c5c140883c83eb) (w 0x23c42385f90f62 0x1cb401d85f50bfa 0x7d441d8a4f0136 0x20ac404893d0b6e)) (q (w 0xf3c12c409b9036 0x16dc04d8533159e 0x26e30488091036 0x1bdc035820f1089) (w 0x26a406280b11362 0x2c630780751076 0x122c3d881e70ded 0x2c457e85fd127a)))) (q (q (q (w 0x20ac404860f05ce 0x1b9c04340b19036 0xec07280ef0e2e 0x122c42387b10156) (w 0x124c41e85f50bfa 0x202440d882b0bf2 0x1a5401e80a08157 0x185437286730076)) (q (w 0x17fc0f2836306ce 0x17f442387b110da 0x2114415883f0bea 0x131c20086f7010e) (w 0x127405989a9086a 0x20ec243848b094a 0x286267880900ea 0x31630786e50e79))) (q (q (w 0x1ae44d484670801 0x3be3a689b115fa 0x25ba0f2c5f51055 0x20fc3f3802f06c6) (w 0x26842408004805f 0x29841198273005e 0x17fc4de88730bca 0x9c0c7883f0fce)) (q (w 0xb6c28182890f3e 0xc6c0bc40058bd2 0x772013c54505ca 0x206a017c54505ca) (w 0x14c20c7c0b3151e 0x244a0eec3ed0392 0x2c8a0cfc231033e 0x23c0b841e7863e)))))) (q (q (q (q (q (w 0x182c0f4822f014e 0x197c01d868b055a 0x1d34089860f0cca 0x1c5a047c80900ea) (w 0x287c15740a790de 0x1cf406280c1078a 0x235415641138c1e 0x2b6404341718912)) (q (w 0x32a0f4c5d90baa 0xfec1fe85d115b2 0x15b4252848703d2 0xa9c051861104f2) (w 0x17fc2f4830b065a 0x1a8c05080aa83d3 0x22dc1e280ab890e 0x31c0f482ab0302))) (q (q (w 0x17fc08983eb02e2 0x211c3a6808f108a 0x229c415860f03ca 0x17a411087b10a42) (w 0x202442180751076 0x229c30780aa811f 0x2ae290880900ea 0x29e26780df014d)) (q (w 0x14c38b86e703d5 0xe8c053889f1206 0xf2445b81810556 0xfac06380ab078a) (w 0x21142ff811302e2 0x794423808f0f3a 0x1ec429088a71056 0x20ec2f487cb0442)))) (q (q (q (w 0x202440d884300ea 0x124c070873c811f 0xf2405040ab913e 0xf7c05580df09da) (w 0x211c32789a70e2e 0x1484453882b03ca 0x1d441d850305b6 0x1c5a050c1b31012)) (q (w 0xb6c41580df0c9e 0x240c20141138366 0x119c4eb83c5018a 0x182c30e86b70ada) (w 0x19944d8811303fe 0x23c12780a10f3a 0x1ec441d88a70bd2 0x1d34421822100ea))) (q (q (w 0x14843e581e5108e 0x206c41588090c1e 0xda455189be811f 0x2a8458a40a185b6) (w 0x3141f1867b133a 0x1d3444f80ab0e7a 0x256c42241718c1e 0x5c426780df1362)) (q (w 0x202441580a10e2e 0x7a60f288470b2a 0x206c415808f023e 0x7d62fc882a811f) (w 0x23e047820f907a 0x211420083df0009 0x20ec4d883c908e2 0x79442381d5010e))))) (q (q (q (q (w 0x2ac1e6422180ea 0x8be0f28847014e 0x21143ce8a430bb1 0x100450783c5045e) (w 0x1d344d486b908ce 0x864043883b0be2 0x8840f2884703aa 0x1d445385fd0f62)) (q (w 0x23c3e585f9107a 0xf1452242319036 0x17c43ce8afd0d6e 0xf44058423b883a) (w 0x211400283df045e 0x884118841d0476 0x20f445385fd0f62 0x211c03a883b0bf2))) (q (q (w 0x1640d808f03ca 0x1c5c29c88bb0ded 0x1f9c29d827f014e 0xa0c42185eb1036) (w 0x105c0f28847023e 0x75c06f81fe8163 0x1b2c530829f0e2e 0x17f43d8828903aa)) (q (w 0x7cc57e83cf1076 0x17ac17380b1108a 0x206c0f288470e9a 0x140478417083a) (w 0x26c1f1872c8163 0x7cc0ba86f683e7 0x20f20f9c843094a 0x1bdc2ca809b07d2)))) (q (q (q (w 0x2b3c2b7833d03be 0x1f9c0f98a4f1076 0x210c0f28847107e 0x8dc41d409b9036) (w 0xa7c0d9840503ae 0x2e415d802d0d96 0xf4437b80d30916 0x37c05585390926)) (q (w 0x14ec14482810e2e 0x17e42fe883d0f62 0x26c435c85eb05ce 0x210c058809b108a) (w 0x794423874d000a 0x2024415808f1036 0x124c028814a800b 0x26a435c8a8c805b))) (q (q (w 0x27cc09340518e9a 0x44c0cc408f9186 0x79442380051056 0xf1425980ae8137) (w 0x26c04380ef00a2 0x1d441d83950616 0xbb41ae81e91086 0x1458d81e5108e)) (q (w 0x206c404882b1362 0x20ac2fe87b10506 0x26c54a88448137 0xd7417686f71636) (w 0x211c41585fd0f62 0x14204dc00503ca 0x29c4218199010e 0x21140fa883d03d2))))))))) (q (q (q (q (q (q (q (q (w 0x31c28f88d30b0a 0x20ac2fe87b10136 0x79442388091036 0x3d45604051800a) (w 0x14400281e5108e 0x7fc48d84928137 0x794423835d0e9a 0x29e40d8051000a)) (q (w 0x29c06f8af50e2d 0x206c02880051362 0x29c4658844814f 0x794423835d0136) (w 0x47c002805105be 0x782028c8091056 0x26e15682b103de 0xb5438b82250ffd))) (q (q (w 0xc2c00281e5108e 0x29c06f8170814f 0x1cf41e480c10136 0x141c5860f018a) (w 0x211204dc2b300a2 0xc6c18c86f715d6 0x75403680e31472 0x14401883cf0e7a)) (q (w 0x1416a81e5108e 0x127c37b40318136 0x1418d8319108a 0x29c0318a38814f) (w 0x211c16a809b0062 0x202408f800503ca 0x1b4c07188868063 0xd74404806700ca)))) (q (q (q (w 0xc42fe87b105aa 0x14400281e5108e 0x20ac018c81b000b 0x32c122819c80a3) (w 0x26e1898aee80c7 0xdfc44b82a5121d 0x17fc28189390c5e 0x15ec0c6850c814f)) (q (w 0x5dc42140ab8bde 0x2be41e88a70a76 0x4600880170035 0x260a00bc1b30e95) (w 0x25c3d5401b89ba 0x1eb2062c00f0163 0x37e3e3800f012e 0xda4048813f002d))) (q (q (w 0x8b40678a96802f 0x7400c803a81c7 0x70403840138026 0x7601b80128033) (w 0x208c2c789470025 0x258c00e403782ce 0x1394009401d928e 0x12b404440718b1e)) (q (w 0x22c077c4ff09f6 0x116c2784113927e 0x13fc075884100e2 0x2c4fd40eb8a5a) (w 0x47e15980ed1342 0x7f2093c089120d 0x4fe04d829d154a 0x52e10a806d0195))))) (q (q (q (q (w 0xf2a0b8c90d1069 0x111c23141778a92 0x30c4b682b0831b 0x48e12f81228187) (w 0xd641a9831b0535 0x70618d82d0833b 0x120eac0e10075 0x252c20c4005800e)) (q (w 0x6760ce81c083af 0x159c2b1878d1649 0x18ac1d585c08383 0x10c56a41e186a2) (w 0xb942f5835d05a2 0x11406e41e586f2 0x190c092801c808b 0x4a092c375006a))) (q (q (w 0x190c09981cd0036 0x24ec490803a8267 0x135c26e83d483d3 0x7d6183812683e7) (w 0x7f618983230cdd 0xd7456080d9023d 0x7fe0088210823f 0x1ae2108c01105b1)) (q (w 0x4419b42158022 0x89600889528443 0x3204cc0110131 0x44026400d8022) (w 0x46008814e809b 0x227c462887f0f41 0x5ac270814701ce 0x51e030815281cf)))) (q (q (q (w 0x53e25d81f30265 0x7340fc82150251 0x3421c41298c86 0x54e25c8012801b) (w 0x8561e2806d15e1 0x32a06cc0d907c1 0x1ed20e8c1ed03a2 0x22413b422f8bfa)) (q (w 0x1d408980ea8463 0x94a075c64908ee 0x1944005866f00e6 0x5ea005c05900ba) (w 0x19040894059833e 0xec0e282f080bb 0x19c01d417b9246 0x2cac009406b80d6))) (q (q (w 0x91656580128477 0x94e2008afb07e5 0x3b4337809d03ad 0x10c04e41d78566) (w 0x17ac078829c84b3 0x85e10b89dc81e3 0x9ce41b8a4d0f91 0x90e37982430e25)) (q (w 0x792037c06f0f91 0x1ba206acac101aa 0x107c35541e58bfa 0x52412b8897138e) (w 0x26c2ba84a70df6 0x17ac05c833d02ea 0xa620a4c5ff05ce 0x209a10ec629043a)))))) (q (q (q (q (q (w 0x11c29540df81be 0x1bc41b40478a52 0x85e10b821c80df 0x25e00780970f7d) (w 0x11a10bc595042d 0x4fc1c982550b76 0x4fe14e85770bc6 0x29bc0e5824104ad)) (q (w 0xa720e5c5eb0136 0x11a10ec5eb119a 0x16542f085e30412 0x90648c803a8413) (w 0x1efa025c04b1071 0x20ba12bc7af0bea 0x20da13bc8590bea 0x7213cc8690bea))) (q (q (w 0xa0609786490b9e 0xa0e38a85f50e49 0xa563ec85f50f91 0x672111c2231055) (w 0x12ec099419d8bd6 0x19240b5801c8267 0x79409280da8547 0x90e12180da854f)) (q (w 0x4440218ad501e1 0xb9c144874f06ba 0x2182021c0b70176 0x1f8a078c8310bea) (w 0x46410e411194d2 0x86c44a41198646 0x17ac0d0421b8d96 0x6e452d41a185c2)))) (q (q (q (w 0x6e618b82e10bd6 0x170a055c5030155 0xa720c6c57f031a 0x8762f5828b0622) (w 0x206a145c06f1055 0x25c42340df81be 0x25e13c828b0bea 0x9661ae825911d9)) (q (w 0x20b2121c2431035 0xea15ac8510bea 0x29fa0cfc19f0456 0x184c2e0841f041a) (w 0x2a442ce81b706be 0x5405841b784aa 0x37c0978007102a 0x207a00ac0510516))) (q (q (w 0x203441780b1800e 0x8362fd87ae825f 0x1c41b422b8bf2 0x8aa15fc815104e) (w 0x96617381a104b2 0x47c09e837500a1 0x96405980bb01ee 0x20e207bc2e7036e)) (q (w 0x10f4403411f8072 0x47c2fa810f0c72 0x5409782bf01ee 0x1c6a07bc5b700a2) (w 0x20343e7883d009e 0x20d42fa8866836f 0x204c003882484b3 0x20642fd80788583))))) (q (q (q (q (w 0xafc02885f9106a 0x3de07b8051025e 0x2c94078878d0029 0x3de07b85670ac6) (w 0xb0e3f785f90fc5 0x5ba162c5fb0f59 0x740fc84e104ce 0x2be43218133024a)) (q (w 0x4ba092c5330eca 0x7e6028816f8bf2 0xfb4527897502e1 0x222c22b803b00d6) (w 0x28e410641718986 0x5c437a831902b6 0xb9c145882b1032 0x201c41782c301ee))) (q (q (w 0x20e207bc1f9106e 0x20bc07b81718be6 0x13ac11840f783f2 0x99e09780508463) (w 0xb1e02880070589 0x4a165c2bf00a1 0x7740d485b102ee 0x70c035803b032a)) (q (w 0x230402c891903ee 0x5843c78343044a 0x29840dc87150f92 0x16626482390426) (w 0x27dc47281811321 0x16441c8273062e 0x86c05986371032 0x8e407b82e70bd6)))) (q (q (q (w 0xa240fc882f100e 0x20dc0fc882f041a 0x48406a405983f2 0xacc07682890bd6) (w 0x2a7c12f882481ab 0x90c1b881690d3e 0x544379881b0d9e 0x3de1b082e702ae)) (q (w 0x54106883101a9 0x5c40fc882f00b2 0x20e200ac1f9105e 0x3144044059821e) (w 0x37c00280c58f8a 0x4340df40d58516 0x43629f85a1035e 0x3e204bc0970529))) (q (q (w 0x9a42ee800b008a 0x178c146820900e6 0x8743f083950bc2 0x20c28481051642) (w 0x70405c831902b6 0x177c47b400b85ce 0x7043c681bb0c66 0x190c30f404586ba)) (q (w 0x1441b880838582 0x1d3c18580450b2a 0xa240dc80430d96 0x48606a82e70382) (w 0x5460238a8714ed 0x3741b0821f0105 0xa74011830b01f2 0xc17385eb053e))))))) (q (q (q (q (q (q (w 0x1a540a840038002 0x8e33586670ce6 0x90c10f82a70581 0xc0aa815f071e) (w 0x266c01185e3053a 0x19cc2ee83710002 0xb9c2f581c10342 0x2224311400381aa)) (q (w 0xb041858643006a 0x2afc0c982090532 0x70432a86610006 0xb9c2f580d50342) (w 0xa9c121400386e2 0x85c309815f0582 0x144001862914ea 0x354005812105ce))) (q (q (w 0x20240c7883a8007 0x3760b181f48107 0x2b0c26983170375 0xc2c150882512b2) (w 0x374389836101f6 0xdd440286f3103a 0xc059808306e2 0x2c17381c10a42)) (q (w 0x15f4126400381aa 0x6c0098427078e 0xdc41608643039a 0x1ad42ca800100a2) (w 0x19d402380230d1e 0x7040d086030ce6 0x628180d505ce 0x1a3c45b8b110a19)))) (q (q (q (w 0x140c2f589cf052e 0x201406e87128037 0x2cc1b8837503ca 0x2ec00d80fb0062) (w 0xb9c0e080030002 0x5406a800b0242 0x135433e86ac8003 0x181429484491456)) (q (w 0x18bc31986130bbe 0xe2d0814506be 0x200dc6030045 0x600a80d50006) (w 0x20640228079038d 0x6a011c2b30372 0xdd200dc5030342 0x293c416801b0166))) (q (q (w 0x2bac445803b007a 0x2c40c86f506e2 0x8c41882e7100e 0x35400180d51056) (w 0x492000c0150002 0x4ec001c007029e 0xc643fa80510582 0x14ec06a838b0bd6)) (q (w 0x206a005c0150002 0x2e4005401b815e 0x4a413582208017 0x2c00188050de6) (w 0x148400d82c10c86 0x14ec29980d50716 0x20d2001c0150002 0x20ac416800b815a))))) (q (q (q (q (w 0x429b853b0006 0x1c3ef4001802a 0x1f6c3f380038fc6 0x178c02d82748037) (w 0xc640ad81050642 0xb9c2f5853f0172 0x58c47381268047 0x1c07b87130de6)) (q (w 0x8c028827d06e2 0x6c08681a3164a 0x10ac0c6403181aa 0x97c2ca853d1126) (w 0x20b4415800b0a7e 0x76c4b383968017 0x1840af825d01f2 0x68433986970016))) (q (q (w 0x1ebc0868b2505ba 0xb9c29f81a30062 0x50440c400b81aa 0x130c416800b0166) (w 0x68c59280230dea 0x20ac06a801b021a 0xfa005c031100e 0x275421787a90fe6)) (q (w 0x62439381b50f2a 0x43400d80d50016 0x9bc17385eb0a7e 0x6c06a838b0002) (w 0x17d401c4001802a 0x13dc44c808a8017 0x20e408586390112 0x164415880702b2)))) (q (q (q (w 0x5ea000c0010016 0x24fc03840158496 0x4165401b81de 0x1be42fc86f48003) (w 0xc613e88068047 0xfe2f5809b0451 0x11640385f5102d 0x16637f85f50de9)) (q (w 0x52202dc2370211 0x59c00d40619176 0x20ac41c864100e3 0xa0c022800b022a) (w 0x1d5c3e440ad852a 0x3560db882e815f 0x20bc40f84e10a71 0x37640686f90e36))) (q (q (w 0x2642077c5f9100d 0x3bc11c80e9000e 0x106402080f881ef 0x167433781d71296) (w 0x15bc2a0872f03be 0x2254191818101ee 0xb9c2f5809b0d96 0x22ec06e82890586)) (q (w 0x11bc57d40418b6e 0x20b43a983cf033e 0x14cc0118007097a 0x182407780e90a82) (w 0x1442db80dd0002 0x1c5453682408137 0x14c41f486f51032 0x12942c980ef0472)))))) (q (q (q (q (q (w 0x81c0d5803d03be 0x3dc20c81bd0ade 0x19a40c0814d01ea 0x15c33788950082) (w 0x1b2c439830b0626 0xa2445d80dd0136 0x42ff82c305ce 0x20ba020c5b700a2)) (q (w 0x10404dc22b045e 0xa044024041815a 0x13c38940e9900e 0x3de40c80f58f8e) (w 0x3dc14080af0045 0x1eba011c05101d2 0xc416387c9011a 0x9406a80231176))) (q (q (w 0x10600080510082 0x8fc27983070025 0x1c5451680af897a 0x3742fc86f51032) (w 0x3bc40640d5841e 0x2e401180d501d3 0xb2011c0410166 0x12f448c81e901ca)) (q (w 0x1bc438888fb0b9e 0x10640387c5100a 0x1c40e82370a31 0x16e02d882c81ab) (w 0x60402080d51032 0x148436588950616 0x133c53783510b6e 0x15bc2b685ff126a)))) (q (q (q (w 0x14ec3fe859503be 0x4f4003805a81ab 0xa7c18581810082 0xa9435585e30822) (w 0x3540e5803f0896 0x133c2b6856f00a2 0x1840ef80ff06a2 0x165453789350ffa)) (q (w 0x4642db85210bfe 0x2b417385eb0a76 0x201415186f0807f 0x1c07a40418f8a) (w 0xda06ac04100b7 0x1f1440287110c92 0x3aa02dc05b006f 0x1f2438a808702ce))) (q (q (w 0x14402d88071032 0x182401f80e5804a 0xa244de8746807f 0x1c04140eb85ce) (w 0x18dc445801481df 0x20ac3e487150f5e 0x3ac09e803101de 0x1ff449381df0ade)) (q (w 0x2dc05d85ff0b2a 0x8c29d8001007e 0x430480ad01ca 0x1f1404687aa802b) (w 0x20c400388208047 0x5600a883f101e 0x207a01fc20d105d 0xfe01f8007058a))))) (q (q (q (q (w 0x26e00a8a610135 0x2322020c041100d 0x4e43e440b78432 0x1ebc00387ac8177) (w 0x3ae05d808d01cb 0x249c58f81cf1269 0x165429d8a6f01fe 0x3be2ff85eb0b6e)) (q (w 0x3aa07cca610045 0x3bc02880f914c2 0x26e00a80010136 0x5ac37a86371165) (w 0x2c08a883900ba 0x3e60008223008a 0x2c07fc5f71071 0xa5407c8257020b))) (q (q (w 0x1d64078409b8136 0x404d8563164a 0x68409f4015802a 0x40418d85eb0316) (w 0x2ba04dc53b0716 0xb9c59440af82c6 0x18dc057881881f3 0x40605985f90e2a)) (q (w 0x1bc440284e11109 0x37408088070e22 0x1824312864b01f2 0x2e400a838b0002) (w 0x5fc15a41098b6e 0x8fc0a0848f0ea6 0x1640058115097a 0xc6c3048109008a)))) (q (q (q (w 0x2e40598001002a 0x1be4057881e8213 0x3a405981010e36 0x8fc04588bc81d3) (w 0x45412c84bd1072 0x3e402280590016 0x54000810901d2 0x1f6a074c0b90166)) (q (w 0x2bc38a40038006 0x40605980070c6e 0x404084c0210279 0x42e000801501f2) (w 0x42c37881fb1009 0x27aa085c0b90166 0xf1445e853711e6 0x504247808b056a))) (q (q (w 0x45425e8839047e 0x42c02280590016 0x400a831b01d2 0x1ec2074c0b90166) (w 0x83c2fe85370086 0x1f9c41582230106 0x10e00a80e9107e 0x21c23b875f0475)) (q (w 0x6c279806b0c96 0x12f40578163017e 0x42400386f50e2a 0x20e312838b0c12) (w 0x201c2fe87f50f55 0xc6c2f580f90106 0x3a62568152817f 0xc6c2f587f5007d)))))))) (q (q (q (q (q (q (w 0xfe00080150086 0x129c2548357014d 0x14dc4a681910156 0xf3c0d640ab8636) (w 0xfc055882d046e 0x2c9400182e7000e 0x17ac05f815b0fea 0x400a831b0086)) (q (w 0x17ac3fa80e5069a 0x400a80430636 0xc6c2f587f50062 0x14400080150086) (w 0x22f428280e88063 0x1b4201fc08700ea 0x15040ec89eb042a 0x2ae003831b0ade))) (q (q (w 0xad452783cf081d 0x430482390156 0x88c0038835002a 0x26a055c031008a) (w 0x20d405582770d96 0xb9c14184e7007e 0x400a831b0c12 0x88c00388390086)) (q (w 0x22a04dc031008a 0xfc2f982530792 0x21c23b80750a0a 0x178c023408b800e) (w 0xd540f1829d017f 0x46425384a9046a 0x14ec1648a8b0732 0x22c41a80ab04ee)))) (q (q (q (w 0x1c41c809b15ea 0xc6c30482e70bd6 0x44407880430002 0x56c0188223008a) (w 0x26e0188115002a 0x17ac3fa85fb04ad 0x16ec05f40ab8636 0x9541aa818b053a)) (q (w 0x14ec1cc81910232 0x22c41a80ab04ee 0x8c438a81550fea 0xb9c2f580071072) (w 0x454078831b0c12 0x114111809b00b2 0x400a80430062 0x1c540a6801a802b))) (q (q (w 0x192c12f80f90732 0x9c4168075106a 0x1824173838b0636 0x20ba013c0070c4a) (w 0x133c57d89350a92 0x1bd425e8569019a 0xf3c326808900c2 0x151c017882d0232)) (q (w 0x59c00d8649004a 0x17fc17381010e2a 0x9c3e488310006 0x6e0038001002a) (w 0x20b4018c4a5149d 0x2984075802f02ea 0x400a8027000e 0x15240d240438036))))) (q (q (q (q (w 0x3bc416882f079e 0x1d5c4458025005e 0x1f2400d80430dea 0x40038831004e) (w 0x67413e401b802a 0x1eaa013c807101e 0x2e419285fd0d96 0x10e000801b100e)) (q (w 0xc2c53781e112b5 0x17f43e1880d03a6 0x117c01e84730bf2 0x13e4493803b0166) (w 0x82c0f984570912 0x944bf802f1016 0x1bc4020816b097a 0x203c01387c50086))) (q (q (w 0x17ac001801b100e 0x42ff801505ce 0x151c08c80608037 0x2064389804f004a) (w 0xb9c3e380031042 0x2a2013c0b90212 0x2984017c0eb01de 0x4244108819004e)) (q (w 0x60c0d980a8804f 0x208417385eb053e 0x104437d40418512 0x1844218877f06c6) (w 0x17fc2f580a30536 0xc4c59681fc8087 0x21cc02b80410086 0x35438980e701ca)))) (q (q (q (w 0xc41088190de6 0x4242ff82e70f8e 0x400a801b004e 0x4240178818804f) (w 0x40138a611042 0x14400d88050036 0x20e402486d08037 0x5e2013c477000e)) (q (w 0xc6c03a82b50a8a 0x96400581150096 0x11400a800105ce 0x24b437a402f8036) (w 0x454118804184be 0xb9c08f80ad0016 0x6c0008283008a 0x2662021c015005e))) (q (q (w 0x126173831b02aa 0x1f9415a80310591 0x18dc17386f5064a 0xa5408f805d02d6) (w 0xbc02181150092 0x2c0008015008a 0x172000c0510036 0x1c40a401582da)) (q (w 0x13200dc845106e 0x41e7854902e6 0xfac0338404805f 0x41e78187046e) (w 0x2174069808e8063 0x65a021c59506ba 0x15e00d8049829e 0x17e41338ae50085)))))) (q (q (q (q (w 0x204c00d8045018a 0xc413e803100ae 0x18611b88da80af 0x402b80cf100e) (w 0x4067806080af 0x17e442a4061900e 0x5ba045c5470a7e 0x204c40480c50086)) (q (w 0x124045800b000a 0x9f2024c0570036 0xfda002c049000a 0x1600d800502b2) (w 0xbbc16d803104f9 0x169c3d74049800a 0xbbc16d87c9019e 0x6c002804905da))) (q (q (w 0x3241ec40058002 0x419a89568093 0x32c0b6801880af 0x7430b81ed03a2) (w 0x17e411682190c92 0x41278031019e 0x1934044804c8033 0x13600083cf046e)) (q (w 0xaac0f581f70421 0x14e000890300a6 0x1bc4045c97d0269 0x1d402280fd06ba) (w 0x23e00080050c12 0x1f1204dc2c11069 0x1d404788070032 0x12200cc2b30136)))) (q (q (w 0x6402840498002 0x18241ae808a8033 0x14c0ea408b8de2 0xd440b384e1005a) (w 0x203413f8a6f0e22 0x1f1412785f915ca 0x11407e80490116 0x33c15980ed100e)) (q (w 0x16dc02680050bce 0x6602880190002 0xd7448480810de1 0x203c022880d01fa) (w 0x415980ed00a2 0xd744be83948093 0x1824028804501fa 0x1360008075000a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,1843267),(2,15369674876),(3,123709488275657),(5,1761406),(6,5132024102819174781986969403130057),(7,139103321989175),(8,8449478081103512387636),(9,14631420108),(10,9408852904619508506769),(11,4503227284614795707067855928631327),(12,1031441416414748712),(13,16913178748),(14,9445818456958974992544),(15,100609676443681),(16,954832948380049463),(17,1013419874837856310),(18,16107044928),(19,72846082625991809294123024),(21,123709487824926),(22,569519521387264314457717989526),(23,9298240004069145616585),(24,1031442526463664168),(25,9335137999664482885833),(26,9335137992516717682876),(27,8892344071655084523550),(28,17047412862),(29,9798992004),(31,631425591254523737340808601640),(32,64683287296545738417700905),(33,532352604456918874331736899639),(34,1638526),(35,18279035134983241956529536283118501928),(36,69521093841605227127955497),(37,117656200806464),(38,72846230199869625267052576),(39,8892344071655152689311),(40,224),(42,936859236566360199),(43,1153060609002873019),(44,10470015004),(45,1085491219683344414),(46,9408852904619508506784),(47,3837377661683498295301),(48,125908444422184),(49,574473698252265853157117050920),(51,110510113611816),(53,110510717607976),(54,110510650499112),(55,123709420437568),(56,9445746392766927610015),(57,14905541226988472623148),(58,132506520821961),(59,106115288719412),(60,9335137992516650574006),(61,66497856775238581174181940),(63,32039965719553885025615900),(64,2576175536713918035250196687077405),(65,557133770886892739233094811676),(67,132506789158952),(68,123709689569481),(70,123708011634800),(72,31435871654545605244936233),(73,68010157747890537482051728),(74,68727664902236),(75,8456732736),(76,8892344059559383654452),(77,16107970672),(78,262474118076930293647676858374),(79,62870046294216368882516103),(80,69826370789407),(81,69827377856572),(83,172884213733463819398723349341585698930732),(86,8456241182),(87,8301994210401518330004),(88,1035951623783391334),(91,72846562326919316090921000),(93,15101067328),(94,100615985488004),(96,117107988783156),(97,8117414157133615767604),(98,16980181056),(99,117108525670452),(100,117107988668468),(103,125905154768936),(104,170159960956102633712411874417619782402077),(108,1468216364241444887),(109,16912449590),(110,8855473106996783464476),(111,14228095040),(113,1139543212244238376),(114,123708548497462),(117,1013420424593670198),(118,1491011),(120,1032299),(121,4280113054993776779309),(122,72846082635005058680881182),(123,8892344070005884190750),(125,571992890830946335),(126,123709353599028),(127,14362796158),(129,1013430876330254481),(130,1499262),(131,35738154885151),(132,116556756394049),(135,2089172),(137,9445881507353623863456),(138,1736830),(141,2150098843603716459575852614696964),(142,2576175535806227546357594954498079),(143,2080894),(145,508942495712092191),(147,68010194902618253036880031),(149,4686036001857030864941),(151,15436882022),(153,9335137992517187461333),(155,572008833481105439),(157,14430142518),(161,3911115110478942609412),(163,2066220000884098760721),(165,70125113998062017532010536),(174,4611978783192244264977),(183,15101255782),(190,38388006967747942472499229),(195,1031441426146181172),(204,67103315660577396190797865),(205,90718635196456),(211,1026915284114505769),(216,4169256928723025199145),(226,100616522227752),(228,127004801294376),(232,574473698252265859756737200168),(239,314474553079809162984198832194),(243,4612194960923167105053),(246,8560118009300832780328),(247,105565532897321),(248,72845197092194933309243432),(255,12483674284),(256,33854018585813373099032620),(257,21103969164386584899639153138088656940),(258,2576175538527270028809979585552406),(259,572025879736918108),(264,106115557081140),(268,132504104607784),(273,1835134),(278,132506789388328),(281,563017030543646797),(283,128108474212392),(290,77380144799410672253894815),(294,59380540940356),(295,106115287646248),(296,4685765759487485222944),(299,12214845494),(300,16107159664),(305,4686036006805034360880),(306,554003234286264358),(307,1884262),(310,101717106917416),(312,77378373754336014173110312),(315,15436071014),(316,16912466044),(317,123710025138206),(318,14430044214),(319,314474553190503136026113359903),(321,10604232734),(322,8227819848115755081766),(323,4685981958109330333737),(325,14362312768),(328,8302025743298779947167),(329,14646976032994075500562),(330,12885934144),(340,846777896022474804),(341,103366442385460),(342,103366442254388),(343,101166076821556),(344,103365100077108),(346,15301853284),(351,16913277052),(385,274752016621166614),(403,563012082002665501),(412,106115557072948),(413,106115556941876),(423,1031441425005322292),(439,257522661737749243734482346016),(442,139103322153108),(452,1144019320927789214),(456,31435871794158842960797728),(462,963875883843559485),(478,69827377520690),(483,178125984538628),(508,8449622212786611527828),(537,292768064666525725),(539,1153060607929000124),(546,62126769553425),(549,69827377619015),(625,38387453520367191903887401),(658,1153060604707446836),(684,2089160),(687,563017030409134125),(690,522476387627212868),(693,563013732343971899),(697,572019281996062765),(716,4169432591651031146543),(721,21104030011616605038728964089338888248),(739,571992890495336480),(745,69826370871355),(749,120960574447668),(777,69823350833183),(806,1031448024424554697),(807,571987942692929567),(809,633901471333153050184327233708),(811,262470492037476332793191841836),(812,1139511871331786804),(815,959370087072161844),(821,1769972931565568044),(823,1783483730447679532),(827,495452590436827177),(832,631425893006363295082123698228),(834,563012082741321796),(836,9335137994716411928752),(839,3318085),(842,3318087),(861,33854018585804027250196524),(868,1153060607929049247),(882,117111142899764),(883,572013781216206879),(936,4169432565808682549265),(940,572025879535214623),(943,8892375595753301155976),(956,314474553079809161884552962114),(979,680074333749919782),(988,4058752127206894788649),(1014,1004372544281042975),(1023,4685765761687112384543),(1032,4169450606598088564777),(1077,2398346976349900759069),(1078,69827377741886),(1079,572025878461472799),(1080,572024230469492798),(1094,9445818456959444811977),(1097,508967237945262128),(1101,69827377872958),(1102,7010591510957521100935),(1104,572025878461554743),(1106,1148557008301629628),(1111,14905446628856175190060),(1114,571987942693027871),(1134,4685765759487552258079),(1143,69827377856604),(1151,797172872333688864),(1174,562985691307704349),(1175,851268844621643832),(1176,292766964819157021),(1190,69827377725500),(1194,126457259827241),(1196,1080990368634232943),(1197,572025879736934494),(1212,4686022496006085025847),(1213,9298194926832661831741),(1219,4169432565808682532881),(1240,139102516781257),(1244,62129588469840),(1245,33249297426071185527193622),(1249,572025879736918076),(1251,69827176046639),(1268,4686035980413735206944),(1271,4611978784842518364191),(1274,118203875909655),(1281,122060219670551),(1300,35737819299871),(1301,12027772589199156068430),(1305,468430992672694351),(1316,968384431474663519),(1324,4280153591239049781284),(1335,572025879736934462),(1336,1013428127148531847),(1351,125908377215124),(1371,38387195054275478918782998),(1419,4685981960860659916841),(1429,8302021238599640678559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9444f482031141 0x148402440538bfe 0x1bf40638053151e 0xd741ca831d063e) (w 0x4002804d04b2 0x14407e86f08093 0x56c03a804d8002 0x210c07e86fc80a7)) (q (w 0x4024815b00a6 0x88c06380ae8093 0x14e000828300b2 0x17fc4bc80dd1079) (w 0x2032029c5b700a6 0x140298045050e 0x14304802e80a7 0x48c4968053009a))) (q (q (w 0x1402485b704be 0x2adc40640498032 0x16c06b85f900a7 0x201c022807500a2) (w 0x1f2a012c02500ea 0x1bda02dc7c5000e 0x1345478007018e 0x1c41e408b8002)) (q (w 0x3b406b827f00a6 0x14e2a385e70566 0x1c5c0c38a4912b5 0x40028809107a) (w 0xb42f187a6811f 0x13840b383510a56 0x1c440d98a6f0b2a 0x14c0478007101a)))) (q (q (q (w 0x14012854700b6 0xaec34980d8805b 0x15dc22585e30cd6 0xd9c0ef852f0a56) (w 0x6cc537859506c6 0xacc0768831105e 0x14012802d0a8e 0x1b4400a8222805b)) (q (w 0x1d44022800b1072 0xa5413b85470366 0x17e400ac025005a 0x18240178806805b) (w 0x5400280250b6e 0x12401680190092 0xfe200ac2db0032 0x1eaa00cc001018e))) (q (q (w 0x96028801501ca 0x132016c5fd00c1 0x6608b80510032 0xbe03a85fd100d) (w 0x42024c08b0de9 0x22405e803b00aa 0x193438a834f0dca 0x201c13f8077079e)) (q (w 0x79c2fe882f0f92 0xc2fd80050bce 0x12408280010136 0x640168051005e) (w 0x1d442a4003804a 0xc2a3853f12aa 0xe01285fb005a 0xbbc3d780310f55))))) (q (q (q (q (w 0xc1778015005a 0x1600080fc8007 0xd740d982850331 0x99431382b68023) (w 0x1a401d40158bc2 0x4155401980ca 0xb600082ae804b 0xce2017c0010559)) (q (w 0x415440318002 0x14e00080c68093 0x32202ac0010181 0x4108405b8002) (w 0x196000852480c3 0x1962034c0010525 0x42ed40758002 0x226000865e80ef))) (q (q (w 0xcea045c0010d01 0x404c408f8002 0x2a600080d08133 0x33a03dc00100f5) (w 0x412740ab8002 0x2e6000819a8167 0x9b200fc001003d 0x413840bd8002)) (q (w 0x30600082b0817f 0x30a063c00101c5 0xc40240018002 0x14fc3f680168187) (w 0xc3c18e8200802f 0x3262d1886d1136 0x31e00180c7104d 0x31c065c0030041)))) (q (q (q (w 0x3360018114818f 0xcc41340c7818e 0x138c2c98003100a 0x91c0ff40cf85a6) (w 0x15c019868900ca 0x33c0b740338c86 0x9e4019804480af 0x14406380cb00ae)) (q (w 0xc40c4057819a 0x7b202bc05700cb 0x86405b81d10492 0xc3e340c78166) (w 0x17e423b80c7019b 0x262063c22d0156 0x31c40240998166 0x31e02880570006))) (q (q (w 0x18c415e89f50121 0x1f5a00ac1b3002a 0x1b9c39140338066 0xcc007804f10ae) (w 0x3da019c5f9012e 0x207c00182d7002e 0xcc01c85f90006 0x43c063805700a2)) (q (w 0x19400188050006 0xc3d68003104a 0xbe047802e802f 0xce04a856d0a31) (w 0x99c16d853b0085 0xe6001801701be 0x49c03580e10125 0x1c4c538816700c6)))))) (q (q (q (q (q (w 0x2cc0a58033094a 0xc2ca80a1019a 0x32c2ff8051002e 0x207c05582370072) (w 0x178451440338006 0x30a027c35d10e2 0xe2019c5f90066 0x31440a40398bf2)) (q (w 0xda4537881e80af 0xe601c80170006 0x6cc3dc8a031375 0xbbc40f895904f6) (w 0x151c01c85b70006 0x17e400b80510066 0x5e001811500ca 0x17f400b80030f59))) (q (q (w 0xef2001c0031032 0xea004c00900d2 0xb200bc05500b6 0x7c2016c05b0172) (w 0x2e402440338166 0xba01cc03b00b6 0x22401c402f80a6 0x19c0e480328073)) (q (w 0x2f40e2889c8067 0x202c003881c8093 0x223202ac0510006 0x190c23b8087001a) (w 0x20b2006c0030266 0x2ba02dc00300aa 0x24bc00e406380a6 0x763218079006a)))) (q (q (q (w 0x195a032c00d1009 0x134406480678466 0x226c43689c7089e 0x157c4f4836111ba) (w 0x472034c05b0bfe 0x81415c8233051e 0x17fc2af80690262 0x1ae02d88a106ba)) (q (w 0x21e23b8087016d 0xc60188389017d 0x133c15f803500c9 0x14407d81370616) (w 0x9ec006882680cb 0x360328051000e 0xd74028801d0035 0x3600688050566))) (q (q (w 0x144006801102dd 0x1ac040804c801b 0xacc076889b0ac6 0x144010800706ba) (w 0x168c2fc897a8023 0x158c01080050022 0x3b41ae80511136 0x3600686090566)) (q (w 0x4602880070275 0x1eb438484e10265 0x205401a88048037 0x4402880fb0616) (w 0x17f400d4011801a 0x34028801101b6 0x271c004866e8023 0x55430989ef00d2))))) (q (q (q (q (w 0x2602d85ff0abe 0x9f402880070211 0x207a006c00d0022 0x164c04385f9002a) (w 0x3d43e383690142 0x460068051000e 0x56008800d00ad 0xa3c09580670d75)) (q (w 0x134c268823d0bc6 0x21bc32788b50ac6 0x16c15980ed0142 0x4401b801b8bfe) (w 0x4600a800d00a2 0x5602b800701bd 0x164c00a87590055 0x26410c80310ca6))) (q (q (w 0x189405d8649001e 0xc29982b300a2 0x3402d80110a8a 0x460758022801f) (w 0x36007800d00a2 0x14441b80791031 0x10ca007c2b3001a 0x1c5403186f5073a)) (q (w 0x1f8c028806b1032 0x3c3e4835d1062 0x3e0068807001a 0x16a401980610071) (w 0x151405b882f0166 0x1c5400d85330a6e 0x192402d847700e2 0x3c1c5828b1032)))) (q (q (q (w 0x34403800d00a2 0x5e00b8374801f 0x3ec40c830b086d 0x6e41b80510c86) (w 0x1b2425d89b10489 0x6c38a86431032 0x20ba00dc051106e 0x8629b801d8bf6)) (q (w 0x6e006801b100d 0xea011c08300a1 0xd4425280770092 0x20641ca894d005a) (w 0x7c05e8023063e 0x2062011c7150f5e 0x2438a805100c6 0x34007801b1062))) (q (q (w 0x642a6875e8057 0x1dc5958013105e 0x129c0b28103014e 0x206436884a50952) (w 0x1bd41ce815d129a 0x27a42af80230056 0x1f8c02d80090e2a 0x3c3d7801f1062)) (q (w 0x343e4801b0bfe 0x16c010805108ee 0x201c006800f0f5e 0x3c3d7808d001a) (w 0x142004c051001a 0x92004c0090136 0xbb4008400d834e 0x2600482db00a2))))))) (q (q (q (q (q (q (w 0x40608227034d 0x60018053025a 0x240288043025d 0x2402a85410bf2) (w 0x1eac0728050801f 0x134402400f801e 0x15cc2e980468023 0x242ca85030722)) (q (w 0x3e2fe800e8027 0x206404e803d002d 0x13c12a825b0606 0x1ffc46e80d70c9e) (w 0x14441b883102aa 0x29200dc009001e 0x1bd4042815b11fe 0x59423c801700c6))) (q (q (w 0x1b400d87151032 0x20dc40384450da2 0xd74007800900a2 0xe740b484fa802f) (w 0x28c26786d1094a 0x192c436844511de 0xe2c2db80510c4a 0x5c2b7860906ba)) (q (w 0xc007882d0012 0x27c03e800c802f 0x11e400c807b0076 0x59440384c300ea) (w 0x1fa006c00300a2 0x98c1038811092e 0x3441b856f10da 0x171c185815b0dea)))) (q (q (q (w 0x7bc36887150362 0x97c2a184450c26 0xe2c3d7835d002e 0x20c441687e30012) (w 0x72006c003001e 0x20b400485410026 0x7c159800f1062 0x28aa009c003001a)) (q (w 0x15cc22180730d2a 0x165428186771126 0x20b42a183971062 0x24009825f001e) (w 0x74001800d003e 0x36176800f001a 0x144006801500dd 0x1f343e88778801f))) (q (q (w 0xc004853b0b2a 0xc2c0c080248027 0x1542b789c314b2 0x2400680130166) (w 0x4e00785e701da 0x562fc80b100a1 0x2400a817d0021 0x3c076801300aa)) (q (w 0x20841e284868027 0x23bc25280130aca 0x179c02a85410ade 0x142009c009001e) (w 0x4200bc00d0176 0x5f42b78b17002a 0x3c009805501da 0xa4438e40118012))))) (q (q (q (q (w 0x1edc4dc80a108be 0x129400b80110ac6 0x4c2a38055040e 0x17f4004800f00a2) (w 0x4e059802e8023 0x5f437a816b0002 0x23bc05184a50616 0x20c43f180511032)) (q (w 0x20b42b7800d0f92 0xc00780090022 0x12f40b580008013 0x229408f4001811e) (w 0xa0c083830b00a2 0x454004827904ae 0x24005400d8012 0x12ec0458806801f))) (q (q (w 0x3c41c805109ce 0x34004800304f2 0xf1a007c009022a 0x2964054842d0052) (w 0xfc12c856f0d0a 0xa0c45784e70d1e 0x21ac219836f01e6 0x1641ce815b125a)) (q (w 0xe2c0038839000a 0x3c42f686090a06 0x3c08a80090a6e 0x88c12b805b05da) (w 0x3e00480450012 0x3c2fe800901fd 0x46004811e801f 0x2400782770be6)))) (q (q (q (w 0x3c2fa804a801f 0x2a200ac0090022 0x3c3e44017864e 0x16f200cc0110bea) (w 0x12a40a18a330b2e 0x16640148017094e 0x179c281824d14b2 0x20ba00bc5410ade)) (q (w 0x3c402c80170be6 0x242fa82b504ae 0x64009828b0006 0x17d400a8115001e) (w 0x15aa001c0090022 0x17dc001400f862a 0x1c41c40038022 0x244238009102e))) (q (q (w 0x97401387148023 0x9e418f83991262 0xbbc07280790dea 0x5340018009000e) (w 0x44002863d0226 0x12c028809b00a2 0x17dc0048051000e 0x156400840138022)) (q (w 0x4600481150026 0x9e2009c5470005 0xc2c0048839114a 0x18c37a815b0732) (w 0xc00382e9001a 0x24022800304be 0x2400380fe801b 0x1140288011001a)))))) (q (q (q (w 0x14020400d8012 0x144001800705d2 0x240228011001a 0x25c002c009022a) (w 0x2d408d40078012 0x51c3a8805f030a 0x5b43688261130e 0x2b441c805d01ae)) (q (w 0x44009800b008a 0x164078805b05de 0x45400282950002 0x3c004800300a2) (w 0x95c000856f00b2 0x14008829500b6 0x179c0768051022a 0x3fc0048003000e))) (w 0x90016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h44 h60 h64 h76 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u12 Z2233 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2239 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2242 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2243 12) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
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
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2741951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4101,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),(R Z1865 u108 108),(R u57 Z3111 57)⟩,⟨(R Z298 u69 69),Z1227,(R u57 Z2083 57),Z3602⟩,⟨Z645,(R u21 Z1449 21),(R Z2487 u108 108),Z3961⟩,⟨Z883,Z1588,Z2790,Z4030⟩⟩,⟨⟨⟨Z35,(R Z4118 u42 42),Z35,Z35⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R (R Z3209 u122 122) u125 125)⟩,⟨Z402,(R Z1314 u154 154),(R u101 Z2317 101),Z3668⟩,⟨Z702,Z1517,Z2594,Z3977⟩,⟨Z927,Z1646,Z2824,Z4048⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4136 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),Z1958,Z3300⟩,⟨Z495,(R u123 Z1377 123),Z2370,Z3868⟩,⟨Z763,Z1541,(R u60 Z2658 60),(R Z3994 u36 36)⟩,⟨Z968,(R u101 (R u65 Z1692 65) 101),(R (R Z2884 u64 64) u184 184),Z4065⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4160,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1201,Z2021,Z3488⟩,⟨Z551,(R u60 Z1407 60),Z2415,Z3941⟩,⟨Z806,Z1563,(R u37 (R u21 Z2710 21) 37),Z4013⟩,⟨Z1029,(R (R Z1787 u36 36) u43 43),(R u57 Z2925 57),(R Z4082 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4105 u36 36) u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1066 85),(R Z1870 u108 108),Z3158⟩,⟨Z334,(R u57 Z1239 57),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3613⟩,⟨Z651,(R u85 Z1481 85),Z2560,Z3965⟩,⟨Z898,Z1605,Z2794,Z4035⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4123 u42 42),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u37 Z1907 37),Z3227⟩,⟨(R u1 Z415 1),(R Z1335 u89 89),Z2349,Z3742⟩,⟨Z720,Z1521,(R (R Z2615 u59 59) u179 179),Z3982⟩,⟨Z934,Z1651,Z2839,Z4052⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u37 Z1969 37),Z3310⟩,⟨Z505,Z1395,Z2374,Z3903⟩,⟨Z774,Z1545,Z2676,(R Z3998 u43 43)⟩,⟨Z972,Z1749,Z2890,(R Z4069 u43 43)⟩⟩,⟨⟨⟨Z180,Z4167,Z180,Z180⟩,Z1205,Z2044,Z3501⟩,⟨(R Z559 u76 76),(R u12 Z1411 12),Z2421,Z3945⟩,⟨Z818,Z1572,(R u101 (R u85 Z2736 85) 101),Z4017⟩,⟨Z1035,Z1799,(R u60 (R u57 Z2948 57) 60),(R Z4086 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4109 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u64 64) u190 190)⟩,⟨(R Z347 u69 69),(R u57 Z1251 57),(R u123 Z2215 123),Z3641⟩,⟨(R Z666 u69 69),Z1506,(R Z2566 u178 178),(R Z3969 u36 36)⟩,⟨Z904,(R Z1627 u160 160),Z2804,(R Z4039 u42 42)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4127 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u37 Z1913 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1339 u89 89) u122 122),Z2359,Z3756⟩,⟨Z731,Z1530,(R Z2643 u113 113),Z3986⟩,⟨Z944,Z1656,Z2851,(R Z4056 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,(R u101 Z1985 101),Z3321⟩,⟨(R Z511 u76 76),Z1399,Z2398,(R Z3908 u43 43)⟩,⟨Z780,Z1553,Z2685,Z4002⟩,⟨Z988,Z1753,Z2907,Z4073⟩⟩,⟨⟨(R Z189 u76 76),Z1217,Z2049,Z3522⟩,⟨(R u12 Z566 12),Z1421,Z2434,(R Z3949 u36 36)⟩,⟨(R Z825 u76 76),Z1579,Z2765,(R Z4022 u36 36)⟩,⟨Z1039,Z1814,(R u57 Z2955 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4114 u42 42) u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u101 Z1892 101),Z3204⟩,⟨(R Z376 u136 136),(R Z1309 u154 154),(R u37 Z2287 37),Z3651⟩,⟨(R Z694 u142 142),Z1512,(R (R Z2589 u113 113) u122 122),Z3973⟩,⟨Z922,(R (R Z1632 u64 64) u160 160),Z2813,Z4043⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4132 u43 43),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z3293⟩,⟨(R u12 Z471 12),(R (R Z1364 u59 59) u155 155),Z2366,Z3823⟩,⟨Z751,Z1537,Z2651,Z3990⟩,⟨Z956,(R u37 (R u1 Z1666 1) 37),Z2862,Z4060⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4153,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1195,(R u101 Z1997 101),Z3327⟩,⟨(R u12 Z520 12),(R u60 Z1403 60),Z2411,Z3914⟩,⟨(R u12 Z788 12),Z1558,(R Z2694 u124 124),Z4007⟩,⟨(R Z1013 u148 148),Z1758,Z2911,Z4078⟩⟩,⟨⟨(R Z272 u5 5),Z1223,Z2055,Z3550⟩,⟨(R (R u12 Z586 12) u140 140),(R (R Z1443 u76 76) u124 124),(R Z2483 u108 108),Z3954⟩,⟨(R u21 (R u1 Z847 1) 21),Z1584,Z2770,Z4026⟩,⟨(R u21 Z1049 21),Z1851,(R u123 (R u121 Z3039 121) 123),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4102,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R Z1866 u108 108),(R u57 Z3112 57)⟩,⟨Z300,Z1228,(R (R Z2086 u42 42) u43 43),Z3608⟩,⟨Z647,(R u21 Z1452 21),(R u57 Z2490 57),Z3962⟩,⟨Z894,Z1589,Z2791,Z4032⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4119 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u101 Z1901 101),(R Z3210 u122 122)⟩,⟨Z403,Z1326,(R (R Z2325 u105 105) u125 125),Z3670⟩,⟨Z705,Z1518,Z2601,Z3979⟩,⟨Z929,Z1647,Z2829,Z4049⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4137 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),(R u37 Z1959 37),Z3304⟩,⟨Z502,(R u123 Z1387 123),Z2371,Z3897⟩,⟨Z771,Z1542,Z2660,(R Z3995 u42 42)⟩,⟨Z969,(R u101 (R u65 Z1698 65) 101),(R (R Z2885 u64 64) u184 184),Z4066⟩⟩,⟨⟨⟨Z173,Z4161,Z173,Z173⟩,Z1202,(R (R Z2033 u36 36) u48 48),Z3491⟩,⟨Z555,(R u12 Z1408 12),Z2416,Z3942⟩,⟨Z807,Z1566,(R u37 (R u21 Z2716 21) 37),Z4014⟩,⟨Z1032,Z1796,(R u57 Z2927 57),(R Z4083 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4106 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u37 Z1873 37),Z3178⟩,⟨Z335,(R u57 Z1242 57),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3632⟩,⟨Z657,Z1500,(R Z2562 u178 178),Z3966⟩,⟨Z899,Z1606,Z2796,Z4036⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4124 u43 43) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),(R u37 Z1908 37),Z3231⟩,⟨(R u65 Z434 65),(R (R Z1336 u89 89) u122 122),(R (R Z2351 u42 42) u48 48),Z3752⟩,⟨Z721,Z1524,(R (R Z2616 u59 59) u179 179),Z3983⟩,⟨Z936,Z1653,Z2840,(R Z4053 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R Z3312 u124 124)⟩,⟨(R Z506 u76 76),Z1396,Z2375,Z3905⟩,⟨Z775,Z1546,Z2677,(R Z3999 u48 48)⟩,⟨Z979,Z1750,Z2901,(R Z4070 u48 48)⟩⟩,⟨⟨Z183,Z1206,Z2045,Z3517⟩,⟨(R Z560 u76 76),(R u60 Z1412 60),Z2424,Z3946⟩,⟨Z819,Z1573,(R u101 (R u85 Z2742 85) 101),Z4018⟩,⟨Z1036,Z1800,(R u60 (R u57 Z2950 57) 60),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4110 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u101 Z1889 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z349 u69 69),Z1256,(R (R Z2218 u105 105) u108 108),Z3644⟩,⟨(R Z668 u69 69),Z1507,(R Z2567 u178 178),(R Z3970 u42 42)⟩,⟨Z906,(R (R Z1628 u64 64) u160 160),Z2806,(R Z4040 u43 43)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4128 u43 43),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R Z1931 u166 166),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z459,Z1341,Z2361,Z3774⟩,⟨(R Z745 u143 143),Z1532,Z2647,Z3987⟩,⟨Z945,Z1657,Z2854,Z4057⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u101 Z1986 101),Z3322⟩,⟨Z512,(R u12 Z1400 12),Z2402,(R Z3909 u48 48)⟩,⟨(R u12 Z782 12),Z1554,Z2686,Z4003⟩,⟨Z989,Z1754,Z2908,Z4074⟩⟩,⟨⟨Z258,Z1218,Z2051,Z3524⟩,⟨(R u44 (R u12 Z569 12) 44),Z1422,Z2476,(R Z3950 u42 42)⟩,⟨Z830,Z1580,Z2766,(R Z4023 u42 42)⟩,⟨Z1040,Z1817,(R u123 (R u121 Z3036 121) 123),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4115 u42 42) u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u101 Z1894 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z378 u136 136),(R Z1310 u154 154),(R u37 Z2291 37),Z3661⟩,⟨(R Z697 u142 142),Z1513,(R Z2590 u113 113),Z3974⟩,⟨Z923,Z1635,Z2814,Z4044⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4133 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R u101 Z1937 101),Z3294⟩,⟨(R u12 Z473 12),(R (R Z1365 u59 59) u155 155),Z2367,Z3825⟩,⟨Z752,Z1538,(R u60 Z2652 60),Z3991⟩,⟨Z957,(R u37 (R u1 Z1672 1) 37),Z2863,Z4061⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4154,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1197,(R u101 Z1998 101),Z3328⟩,⟨Z524,(R u60 (R u12 Z1404 12) 60),Z2412,Z3916⟩,⟨(R u12 Z789 12),Z1559,(R Z2695 u124 124),Z4008⟩,⟨(R Z1014 u148 148),Z1761,(R u57 Z2915 57),(R Z4079 u36 36)⟩⟩,⟨⟨Z284,Z1224,Z2056,Z3551⟩,⟨Z618,(R (R Z1444 u76 76) u124 124),(R Z2484 u108 108),Z3956⟩,⟨(R u21 (R u1 Z849 1) 21),Z1585,Z2771,Z4027⟩,⟨(R u21 Z1053 21),Z1856,(R u123 (R u121 Z3040 121) 123),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4103 u36 36) u42 42),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1064 85),(R Z1868 u108 108),(R u57 Z3117 57)⟩,⟨Z331,Z1229,Z2161,Z3610⟩,⟨Z648,(R u21 Z1456 21),Z2511,Z3963⟩,⟨Z896,Z1591,Z2792,Z4033⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u42 42),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),Z3211⟩,⟨Z404,Z1328,Z2329,Z3694⟩,⟨Z709,Z1519,Z2607,Z3980⟩,⟨Z930,Z1648,Z2837,Z4050⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4139 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z3305⟩,⟨Z503,(R Z1388 u89 89),Z2372,Z3899⟩,⟨Z772,Z1543,(R u60 Z2662 60),(R Z3996 u42 42)⟩,⟨Z970,Z1712,Z2886,(R Z4067 u36 36)⟩⟩,⟨⟨⟨Z174,Z4163,Z174,Z174⟩,Z1203,Z2042,Z3495⟩,⟨Z556,(R u60 Z1409 60),Z2417,Z3943⟩,⟨Z812,Z1569,(R u37 (R u21 Z2719 21) 37),Z4015⟩,⟨Z1033,Z1797,(R (R (R u57 Z2929 57) u59 59) u185 185),(R Z4084 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4107 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u37 Z1874 37),(R (R Z3179 u64 64) u190 190)⟩,⟨Z345,(R u57 Z1245 57),(R (R Z2168 u105 105) u122 122),Z3633⟩,⟨Z660,Z1501,(R Z2563 u178 178),Z3967⟩,⟨Z901,Z1608,Z2802,Z4037⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4125 u43 43),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u37 Z1910 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R (R Z1337 u89 89) u122 122),Z2356,Z3753⟩,⟨Z723,Z1527,(R (R Z2618 u59 59) u179 179),Z3984⟩,⟨Z941,Z1654,Z2841,(R Z4054 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,(R u37 Z1971 37),Z3317⟩,⟨(R Z507 u76 76),(R u12 Z1397 12),Z2379,(R Z3906 u36 36)⟩,⟨Z777,Z1547,Z2679,(R Z4000 u48 48)⟩,⟨Z984,Z1751,Z2903,Z4071⟩⟩,⟨⟨Z186,Z1213,Z2046,Z3519⟩,⟨(R Z561 u76 76),(R u60 (R u12 Z1413 12) 60),Z2426,Z3947⟩,⟨Z823,Z1574,Z2753,Z4020⟩,⟨Z1037,Z1801,(R u57 Z2951 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R Z3183 u190 190)⟩,⟨(R Z352 u69 69),Z1288,Z2276,Z3645⟩,⟨(R Z669 u69 69),Z1510,Z2579,(R Z3971 u43 43)⟩,⟨Z920,(R (R Z1629 u64 64) u160 160),Z2811,(R Z4041 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4129 u43 43),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R u101 Z1933 101),(R Z3261 u125 125)⟩,⟨(R u12 Z460 12),Z1358,Z2362,Z3817⟩,⟨(R Z747 u143 143),Z1533,Z2648,Z3988⟩,⟨Z946,Z1658,Z2858,Z4058⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,(R u101 Z1995 101),Z3325⟩,⟨(R u12 Z515 12),(R u60 Z1401 60),(R (R Z2404 u43 43) u48 48),Z3911⟩,⟨(R u12 Z783 12),Z1556,Z2689,Z4004⟩,⟨Z990,Z1755,Z2909,Z4075⟩⟩,⟨⟨Z262,Z1219,Z2052,Z3525⟩,⟨(R u44 (R u12 Z572 12) 44),Z1425,Z2477,(R Z3951 u43 43)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1582,Z2767,(R Z4024 u43 43)⟩,⟨Z1041,Z1845,(R u123 (R u121 Z3037 121) 123),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4116 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R (R Z3206 u122 122) u125 125)⟩,⟨Z400,(R Z1311 u154 154),(R u101 Z2304 101),Z3663⟩,⟨Z698,Z1515,(R (R Z2591 u113 113) u122 122),Z3975⟩,⟨Z924,Z1640,Z2815,Z4045⟩⟩,⟨⟨⟨Z88,(R Z4134 u48 48),Z88,Z88⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z3298⟩,⟨Z491,(R (R Z1366 u59 59) u155 155),Z2368,Z3854⟩,⟨Z753,Z1539,Z2654,Z3992⟩,⟨Z959,(R u37 (R u1 Z1677 1) 37),(R (R Z2880 u64 64) u184 184),Z4063⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4155,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1199,Z2009,Z3375⟩,⟨(R Z538 u43 43),Z1405,Z2413,Z3917⟩,⟨Z791,Z1560,(R Z2698 u124 124),Z4009⟩,⟨(R Z1015 u148 148),Z1763,(R u57 Z2918 57),(R Z4080 u36 36)⟩⟩,⟨⟨Z287,Z1225,Z2057,Z3557⟩,⟨Z621,(R (R Z1445 u76 76) u124 124),Z2485,Z3957⟩,⟨(R u85 (R u65 Z862 65) 85),Z1586,Z2777,Z4028⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1857,(R u123 (R u121 Z3041 121) 123),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4104 u36 36) u43 43),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1065 85),(R Z1869 u108 108),(R u57 Z3118 57)⟩,⟨Z333,Z1230,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3612⟩,⟨Z650,(R u21 Z1462 21),Z2541,Z3964⟩,⟨Z897,Z1596,Z2793,Z4034⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4122 u42 42),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),Z1905,Z3226⟩,⟨Z406,Z1331,Z2339,Z3701⟩,⟨Z714,Z1520,Z2613,Z3981⟩,⟨Z932,Z1649,Z2838,Z4051⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4140 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u37 Z1961 37),Z3306⟩,⟨Z504,Z1394,Z2373,Z3902⟩,⟨Z773,Z1544,(R u60 Z2665 60),(R Z3997 u43 43)⟩,⟨Z971,(R (R Z1734 u36 36) u42 42),Z2888,(R Z4068 u42 42)⟩⟩,⟨⟨⟨Z177,Z4164,Z177,Z177⟩,Z1204,Z2043,Z3500⟩,⟨Z557,(R u60 (R u12 Z1410 12) 60),Z2418,Z3944⟩,⟨Z813,Z1571,(R u37 (R u21 Z2720 21) 37),Z4016⟩,⟨Z1034,Z1798,(R u60 (R u57 Z2947 57) 60),(R Z4085 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u37 Z1879 37),(R (R Z3180 u64 64) u190 190)⟩,⟨Z346,(R u57 Z1248 57),(R (R Z2169 u108 108) u122 122),Z3639⟩,⟨(R Z665 u69 69),Z1504,(R Z2565 u178 178),Z3968⟩,⟨Z903,Z1609,Z2803,(R Z4038 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4126 u43 43),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u37 Z1911 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),(R (R Z1338 u89 89) u122 122),Z2358,Z3755⟩,⟨Z724,Z1529,(R (R Z2619 u59 59) u179 179),Z3985⟩,⟨Z943,Z1655,Z2842,(R Z4055 u43 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R u37 Z1972 37),Z3318⟩,⟨(R Z508 u76 76),(R u60 Z1398 60),Z2382,(R Z3907 u42 42)⟩,⟨(R u12 Z778 12),Z1550,Z2683,Z4001⟩,⟨Z985,Z1752,Z2906,Z4072⟩⟩,⟨⟨(R Z188 u76 76),Z1215,Z2048,Z3521⟩,⟨(R Z563 u76 76),(R u60 (R u12 Z1414 12) 60),Z2427,Z3948⟩,⟨(R Z824 u76 76),Z1577,Z2764,Z4021⟩,⟨Z1038,Z1809,(R u57 Z2953 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4113 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u101 Z1891 101),(R (R Z3184 u64 64) u190 190)⟩,⟨Z353,Z1305,(R u37 Z2278 37),Z3649⟩,⟨Z671,Z1511,(R (R Z2588 u113 113) u122 122),(R Z3972 u48 48)⟩,⟨Z921,(R (R Z1631 u64 64) u160 160),Z2812,Z4042⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4131 u43 43),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u101 Z1934 101),Z3292⟩,⟨(R u12 Z462 12),(R (R Z1363 u59 59) u155 155),Z2365,Z3820⟩,⟨(R Z749 u143 143),Z1536,(R u60 Z2649 60),Z3989⟩,⟨Z954,Z1659,Z2859,Z4059⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1194,(R u101 Z1996 101),Z3326⟩,⟨(R u12 Z518 12),(R u12 Z1402 12),Z2409,Z3913⟩,⟨Z785,Z1557,Z2692,Z4006⟩,⟨(R Z1011 u148 148),Z1756,Z2910,Z4077⟩⟩,⟨⟨Z265,Z1221,Z2054,Z3545⟩,⟨(R u44 (R u12 Z578 12) 44),Z1431,(R Z2482 u108 108),(R Z3952 u48 48)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1583,Z2768,(R Z4025 u48 48)⟩,⟨(R u21 Z1045 21),Z1850,(R u123 (R u121 Z3038 121) 123),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4117 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R (R Z3207 u122 122) u125 125)⟩,⟨Z401,(R Z1312 u154 154),(R u101 Z2311 101),Z3665⟩,⟨Z700,Z1516,(R (R Z2592 u113 113) u122 122),Z3976⟩,⟨Z925,Z1644,Z2823,Z4046⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4135 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),(R u101 Z1941 101),Z3299⟩,⟨Z492,Z1373,Z2369,Z3866⟩,⟨Z755,Z1540,(R u60 Z2656 60),(R Z3993 u36 36)⟩,⟨Z967,(R u37 (R u1 Z1678 1) 37),(R (R Z2881 u64 64) u184 184),Z4064⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4159,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1200,Z2011,Z3428⟩,⟨Z550,(R u12 Z1406 12),Z2414,Z3940⟩,⟨(R u12 Z794 12),Z1562,Z2700,Z4010⟩,⟨Z1027,Z1765,(R u57 Z2923 57),(R Z4081 u42 42)⟩⟩,⟨⟨Z288,Z1226,Z2060,Z3598⟩,⟨Z622,(R (R Z1446 u76 76) u124 124),(R Z2486 u108 108),Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),Z1587,Z2778,Z4029⟩,⟨(R u85 Z1060 85),Z1860,(R u57 Z3106 57),Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
