import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2733394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (lf 18143888220177) (lf 70922862583869) (lf 9076843046387410583718)) (node (node (lf 42333143965709) (lf 136349106503696) (lf 42333143965709) (lf 42333143965709)) (lf 162730271342600) (lf 14832771277) (lf 2040053)) (node (lf 99516339626117) (lf 11289668611578937106450) (lf 12617996332616565440534) (lf 3162371)) (node (lf 32437673631771) (lf 12819325083) (lf 9298167940976811278492) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (lf 123705863954585) (lf 7121298999747529801888) (lf 16040714415)) (node (node (lf 96217938927759) (lf 126454307012636) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 7449862223) (lf 16577781943)) (node (lf 47832446984211) (lf 103915996881045) (lf 136904298930391) (lf 3547567)) (node (lf 51129237020685) (lf 33538661785629) (lf 122609976598687) (lf 3359031))) (node (node (node (lf 79187223900077411688054791) (lf 3211631) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1351717) (lf 5839052807) (lf 974931)) (node (node (lf 1543675923) (lf 1474612) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 12396644407632502292496) (lf 1121530463204868280)) (node (lf 118208171532435) (lf 101717107957927) (lf 14967087323) (lf 3277077)) (node (lf 52231030431771) (lf 106115557073053) (lf 12987084341976316379168) (lf 3408193))) (node (node (node (lf 1677795335) (lf 3187075) (lf 1677795335) (lf 1677795335)) (lf 3691307015) (lf 647245) (lf 2023635)) (node (node (lf 29138736029701) (lf 136354877866086) (lf 29138736029701) (lf 29138736029701)) (lf 4362477585) (lf 14698602707) (lf 114852675792889672121417788)) (node (lf 1261021641035644936) (lf 136902151184565) (lf 15101305051) (lf 3522845)) (node (lf 8191075032088930599054) (lf 34638307647519) (lf 1603345246266867780) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (lf 53328528777233) (lf 11806208975238779502624) (lf 16644907238)) (node (node (lf 86321394720901) (lf 98966247473176) (lf 86321394720901) (lf 86321394720901)) (lf 483373) (lf 13758931085) (lf 2007221)) (node (lf 6641530511650192507012) (lf 12550856883) (lf 122610110881943) (lf 3252619)) (node (lf 10404368998033204142098) (lf 35738222026805) (lf 53332690001999) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (lf 88521223381137) (lf 869299194036617376) (lf 130857723298000)) (node (node (lf 113811198828687) (lf 100066161770526) (lf 113811198828687) (lf 113811198828687)) (lf 12684992677) (lf 14027448463) (lf 1693423836756623476)) (node (lf 47832446984199) (lf 9002839869819446395028) (lf 15101272217) (lf 3244301)) (node (lf 85837127663781805736230924) (lf 95509714830349899919687724) (lf 53332690051153) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (lf 434213) (lf 127008023109831) (lf 1007667)) (node (node (lf 82814444134824463330082835) (lf 136351656640566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 15101206733) (lf 8255135803)) (node (lf 118209782210711) (lf 9076653869361651925158) (lf 16846119067) (lf 3293463)) (node (lf 86441664369572614550798358) (lf 139100905971885) (lf 8302034753247350751392) (lf 3522881))) (node (node (node (lf 1677795333) (lf 3441021) (lf 1677795333) (lf 1677795333)) (lf 56628540137479) (lf 1695949) (lf 2056371)) (node (lf 10182836931262867980292) (lf 11879702673) (lf 16443482329) (lf 139104127525053)) (node (lf 119307817394327) (lf 1116998273120780468) (lf 14832853149) (lf 3211559)) (node (lf 8191210140077751713934) (lf 106115691405495) (lf 1892455) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 53330676293657) (lf 11806492703664571285536) (lf 1639378441399271468)) (node (node (lf 112710479093893) (lf 123155503644696) (lf 112710479093893) (lf 112710479093893)) (lf 1532077) (lf 1695823) (lf 8121147447)) (node (lf 47830433718291) (lf 11363464594523139899412) (lf 8191327264458147414166) (lf 3318163)) (node (lf 102815008792731) (lf 68723570860085) (lf 12913153249393756454942) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (lf 123705863938193) (lf 565253) (lf 130857454665904)) (node (node (lf 114910844559503) (lf 136350046027806) (lf 114910844559503) (lf 114910844559503)) (lf 15906218125) (lf 14966972559) (lf 206716776947828)) (node (lf 118207768879251) (lf 34638307680279) (lf 6376104027) (lf 3326223)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 70925010329633) (lf 3277117))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 99517413499013) (lf 126457663250566) (lf 111830139851395718072385586)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (lf 16040452239) (lf 1728595) (lf 68727732019293)) (node (lf 7896026205551422750854) (lf 9076653868811560468630) (lf 53332555816989) (lf 3473689)) (node (lf 122606352326807) (lf 9298023808194401697964) (lf 1013430876934635680) (lf 3293511))) (node (node (node (lf 139273) (lf 3211649) (lf 139273) (lf 139273)) (lf 100067236438150) (lf 5436448837) (lf 9224480056518695862450)) (node (lf 10537312403) (lf 12953460881) (lf 1098999269854691476) (lf 1139548160517701820)) (node (lf 101715631349909) (lf 4228358203) (lf 15101304989) (lf 3326247)) (node (lf 35736342749213) (lf 106115691307167) (lf 13208400242012120989734) (lf 3277139)))) (node (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (lf 106113677910173) (lf 106115691323553) (lf 1957999)) (node (node (lf 43432789811215) (lf 86871887822876) (lf 43432789811215) (lf 43432789811215)) (lf 3288703013) (lf 5436465167) (lf 16712130791)) (node (lf 30238247673863) (lf 11363716799950764670996) (lf 9076798001593970114710) (lf 3449251)) (node (lf 981886983818403986) (lf 68723839311925) (lf 123710025162959) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (lf 123708011454617) (lf 1630279) (lf 958547)) (node (node (lf 7674638256168252850316) (lf 105565196386356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719375) (lf 53331750412305) (lf 1121531563521933496)) (node (lf 100615582834823) (lf 11437512784544503578662) (lf 6376087635) (lf 3490067)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 12987084341976450695248) (lf 3244351))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 12080947332) (lf 180325276237892) (lf 2007251)) (node (node (lf 29138736029715) (lf 1753174) (lf 29138736029715) (lf 29138736029715)) (lf 3288719377) (lf 1522266157846519826) (lf 68726792364093)) (node (lf 18143619751945) (lf 106115288719513) (lf 68725987057693) (lf 3244315)) (node (lf 105014032031887) (lf 35738356211759) (lf 7315677253) (lf 3424585))) (node (node (node (lf 79174032212100) (lf 100065222246416) (lf 79174032212100) (lf 79174032212100)) (lf 2617548809) (lf 7315497029) (lf 1024117)) (node (lf 10537345173) (lf 3959857203) (lf 1761367) (lf 70926889590849)) (node (lf 7969822190145161576596) (lf 4228341787) (lf 16980353229) (lf 3457321)) (node (lf 53328528793625) (lf 864796144299262110) (lf 131407143297191) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (lf 35736342732825) (lf 35738356162593) (lf 9076870068535266164902)) (node (node (lf 9887797121270329483268) (lf 138548129792016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 162730942447624) (lf 15906513101) (lf 16712114357)) (node (lf 10537312389) (lf 12282405043) (lf 12618104422856248672278) (lf 3187075)) (node (lf 50029859676187) (lf 16845856923) (lf 1826911) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (lf 106113677910161) (lf 869299194305118384) (lf 131407076245678)) (node (node (lf 113810124972175) (lf 136349911810076) (lf 113810124972175) (lf 113810124972175)) (lf 11879686309) (lf 14027448519) (lf 16577650871)) (node (lf 30238650327047) (lf 6936804533563976614036) (lf 123709622509721) (lf 3358983)) (node (lf 85835946946058649289785356) (lf 68723570810925) (lf 1008928926708973774) (lf 3408183))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (lf 3557138469) (lf 6912794631) (lf 974899)) (node (node (lf 1812111379) (lf 105565330604086) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 15101206735) (lf 2056315)) (node (lf 118209782145171) (lf 105015777091751) (lf 14832853147) (lf 3293461)) (node (lf 52228882882575) (lf 139101174472877) (lf 123710025212113) (lf 3440961))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 6912663591) (lf 745549) (lf 2023603)) (node (node (lf 29139004465157) (lf 1884262) (lf 29139004465157) (lf 29139004465157)) (lf 11215908654132681342992) (lf 14430134419) (lf 114852565098911132447113276)) (node (lf 1261025489527685128) (lf 136901614280857) (lf 139103322218715) (lf 3359007)) (node (lf 8191210140627843104918) (lf 11732417495893935570990) (lf 1603345246266867748) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 53330676293661) (lf 11806492703664705601584) (lf 1941613)) (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (lf 483375) (lf 15906611405) (lf 2023543)) (node (lf 1237015) (lf 12282388627) (lf 119311441649815) (lf 3260675)) (node (lf 10404369013426501156891) (lf 35738222026781) (lf 53332690001951) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 106113677893785) (lf 869298094524989600) (lf 130857723297968)) (node (node (lf 927837190414786694) (lf 105563719991326) (lf 927837190414786694) (lf 927837190414786694)) (lf 11611185293) (lf 14966972615) (lf 1693423836756623476)) (node (lf 84023517546408279781031942) (lf 9002857884217955877012) (lf 16711884953) (lf 3162383)) (node (lf 103914386186381) (lf 95509714816837451367415836) (lf 70925010329693) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (lf 303109) (lf 118211393151111) (lf 811091)) (node (node (lf 10134659219) (lf 1490998) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 123709085556881) (lf 16980599003)) (node (lf 118209782145159) (lf 9076653869361651925142) (lf 9224371956933029675162) (lf 3375385)) (node (lf 86441664369572614550798350) (lf 139100905971869) (lf 1013431976714764448) (lf 3547567))) (node (node (node (lf 73733) (lf 3506557) (lf 73733) (lf 73733)) (lf 10847144912193109417990) (lf 1794253) (lf 1859795)) (node (lf 99516071190675) (lf 106114751766673) (lf 14832836757) (lf 1139548161054703836)) (node (lf 101715094462601) (lf 1116994424628740248) (lf 139103053766813) (lf 3227943)) (node (lf 1318945) (lf 106115691405471) (lf 13208400242012121219142) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (lf 53330676293649) (lf 106115691421881) (lf 16980484301)) (node (node (lf 918828891648401540) (lf 126454038577176) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 5436465223) (lf 7986798679)) (node (lf 17044108140551) (lf 11363716799950764785700) (lf 9076798002144061571222) (lf 3326211)) (node (lf 120407194837147) (lf 68723570860061) (lf 12913148743045081579550) (lf 3326257))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (lf 123708011454621) (lf 5167947781) (lf 129757943038128)) (node (node (lf 6493974569610265067656) (lf 138549069316126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 8781650092566125265038) (lf 136905775325369)) (node (lf 87421443301511) (lf 30239992635415) (lf 6241869907) (lf 3522833)) (node (lf 8117288054694580748428) (lf 139101174472891) (lf 70925010313297) (lf 3326269))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 98967590576260) (lf 5436399685) (lf 2023669)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715618958) (lf 6107619411) (lf 68727732019261)) (node (lf 1253401) (lf 106115288719541) (lf 68725718605853) (lf 3490073)) (node (lf 122608365609119) (lf 1564735) (lf 1859683) (lf 3342663))) (node (node (node (lf 204809) (lf 83572547584016) (lf 204809) (lf 204809)) (lf 126456052433063) (lf 6241787981) (lf 8389599349)) (node (lf 12147925139) (lf 864788446912544912) (lf 1098997070428668052) (lf 9335178535360133824700)) (node (lf 119309428007049) (lf 4094124083) (lf 139103322218701) (lf 3375401)) (node (lf 53328528793629) (lf 105015911309471) (lf 131407277777063) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (lf 123705863954589) (lf 106115557171377) (lf 201218077605934)) (node (node (lf 9961593105863934074886) (lf 100066027552796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094042157) (lf 6375989319) (lf 16712130775)) (node (lf 47830433718279) (lf 103916265447589) (lf 15101272279) (lf 3482023)) (node (lf 981886983952621714) (lf 35738221912093) (lf 123710025162911) (lf 3473717))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (lf 123708011454609) (lf 5839118407) (lf 958515)) (node (node (lf 7674638256168252850312) (lf 123157382692916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 6510223437) (lf 1121531563521802424)) (node (lf 118207768879239) (lf 11437512784544503578646) (lf 8255168603) (lf 3178773)) (node (lf 1302559) (lf 106115557138605) (lf 12986944728738600452128) (lf 3277119))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 13745036271623) (lf 13745036271623)) (lf 1368103) (lf 180324605132808) (lf 2007219)) (node (node (lf 29139004465171) (lf 126458870415456) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622097) (lf 1761491) (lf 114852675792889672658419804)) (node (lf 10330320810210796666888) (lf 136902151184567) (lf 68725718491165) (lf 3293467)) (node (lf 122606218043535) (lf 35738356211743) (lf 7315677221) (lf 3457353))) (node (node (node (lf 83572078723204) (lf 105562780467216) (lf 83572078723204) (lf 83572078723204)) (lf 3288653833) (lf 7315628109) (lf 8389566517)) (node (lf 99516071190661) (lf 3557187603) (lf 47834326425623) (lf 70926889394241)) (node (lf 7969822186296669536392) (lf 94905178124558541550665754) (lf 14832738461) (lf 3506473)) (node (lf 35736342749201) (lf 1581121) (lf 9076870068535266394310) (lf 3539287))))) (node (node (node (node (node (lf 141838207991812) (lf 3293533) (lf 141838207991812) (lf 141838207991812)) (lf 53328528777241) (lf 70922862583857) (lf 9076870067985174806694)) (node (node (lf 9887797121271134814221) (lf 1179664) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 162730942431240) (lf 14832738501) (lf 2072821)) (node (lf 12147990677) (lf 12550840499) (lf 12618104419007622332438) (lf 3195139)) (node (lf 32437673615379) (lf 9224227824150620029082) (lf 53332690034775) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 123705863954577) (lf 869299194305118368) (lf 15906709713)) (node (node (lf 96217938911367) (lf 138548935098396) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 14966989007) (lf 2039929)) (node (lf 47830836371463) (lf 9002857885867424759972) (lf 136903762043033) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 68723570810909) (lf 1008928926708908190) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 368677) (lf 56630687883271) (lf 1007715)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 123709085573265) (lf 8389615707)) (node (lf 100615985488007) (lf 101717107859607) (lf 14967070875) (lf 3162391)) (node (lf 52231030431767) (lf 139101174472861) (lf 123710025212065) (lf 3473729))) (node (node (node (lf 1140924421) (lf 3391869) (lf 1140924421) (lf 1140924421)) (lf 6912532487) (lf 745551) (lf 2056419)) (node (node (lf 10182728842672787832836) (lf 2031736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751783057) (lf 14832836819) (lf 114852675792886373586534460)) (node (lf 1261025489527668744) (lf 136902151184537) (lf 123709890977949) (lf 3522847)) (node (lf 8191210140627843104910) (lf 11732417495893935505438) (lf 1603345245595533348) (lf 3244363)))) (node (node (node (node (lf 9798992004) (lf 3244383) (lf 9798992004) (lf 9798992004)) (lf 35736342700049) (lf 11806492703664705601568) (lf 8389501005)) (node (node (lf 112710479126669) (lf 105563317338136) (lf 112710479126669) (lf 112710479126669)) (lf 163831125229612) (lf 15906480269) (lf 8121147495)) (node (lf 17044108140563) (lf 1482805) (lf 135804250415255) (lf 3285391)) (node (lf 10404369013426501148690) (lf 68723839311931) (lf 53332689936415) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 123705863938201) (lf 1613893) (lf 1071986469257216176)) (node (node (lf 927837191354310790) (lf 123155906297886) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218149) (lf 16040714439) (lf 206716307161204)) (node (lf 87421443301523) (lf 9002857885867424645268) (lf 136904298930329) (lf 3244303)) (node (lf 121506572230797) (lf 95509714830349899516968988) (lf 53332690051105) (lf 3178813))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 3557138469) (lf 127008023044231) (lf 811059)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 14027432081) (lf 16980598971)) (node (lf 6715326495144419672198) (lf 9076626847213796245654) (lf 1810525) (lf 3408153)) (node (lf 86441664369572614550765582) (lf 139100905906333) (lf 1013431976714698912) (lf 3162439))) (node (node (node (lf 1677860873) (lf 3539325) (lf 1677860873) (lf 1677860873)) (lf 100617059360903) (lf 1794255) (lf 1859763)) (node (lf 10268876947) (lf 12953460909) (lf 1098999269854691524) (lf 1139548161054703804)) (node (lf 119307280507017) (lf 1116998273120780440) (lf 15101305037) (lf 3260711)) (node (lf 18144022470681) (lf 106115691372719) (lf 13208400242012121219110) (lf 3293521)))) (node (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (lf 88521357631641) (lf 106115691421873) (lf 16980484269)) (node (node (lf 918828892453707908) (lf 136349643374616) (lf 918828892453707908) (lf 918828892453707908)) (lf 12483674284) (lf 6376005711) (lf 7986798647)) (node (lf 30238650343447) (lf 11363716799950764785684) (lf 9076770979996205891734) (lf 3350935)) (node (lf 981871590655615122) (lf 35738221977645) (lf 123710025195735) (lf 3227955))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (lf 106113677861009) (lf 13758931077) (lf 974965)) (node (node (lf 7674566190327676371080) (lf 1294366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719399) (lf 1712209) (lf 136904835801273)) (node (lf 100615985504407) (lf 34638307581975) (lf 8255152219) (lf 3358995)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 53332555735073) (lf 3162431))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 12081004709) (lf 4765294601) (lf 2056437)) (node (node (lf 1220629) (lf 1572928) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 5839151123) (lf 68727731888189)) (node (lf 18143619768341) (lf 101717107974297) (lf 68725987057741) (lf 3522841)) (node (lf 87421577519247) (lf 35738356244535) (lf 843875) (lf 3375433))) (node (node (node (lf 84122371432583) (lf 85771570872336) (lf 84122371432583) (lf 84122371432583)) (lf 126455515504774) (lf 7315529805) (lf 991349)) (node (lf 86321931657349) (lf 1466419) (lf 1098999269451923604) (lf 1139544861982818492)) (node (lf 6789122479188201341064) (lf 8254890043) (lf 123709890863261) (lf 3408169)) (node (lf 18144022437905) (lf 105015642808479) (lf 128108608413863) (lf 3408215)))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 88521357598865) (lf 106115557171361) (lf 16040911055)) (node (node (lf 9961593105864873598982) (lf 105563585773596) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288702989) (lf 7449731143) (lf 16712130743)) (node (lf 47832447000599) (lf 103916265447573) (lf 16711885015) (lf 3514795)) (node (lf 1286173) (lf 68723839311917) (lf 123710025097375) (lf 3506485))) (node (node (node (lf 4764917767) (lf 3342701) (lf 4764917767) (lf 4764917767)) (lf 7084274890716363292816) (lf 6912860231) (lf 1007735)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 53331750395921) (lf 9187586568371679461560)) (node (lf 118209782161559) (lf 11437512780695877238806) (lf 6376087579) (lf 3195157)) (node (lf 34636831121435) (lf 106115557138589) (lf 12987084341976450695200) (lf 3350935))) (node (node (node (lf 1140924423) (lf 3506553) (lf 1140924423) (lf 1140924423)) (lf 3691372583) (lf 180325276237832) (lf 2056439)) (node (node (lf 15944596496389) (lf 136354475212896) (lf 15944596496389) (lf 15944596496389)) (lf 4362477613) (lf 1794259) (lf 114852675792889672658419772)) (node (lf 10330320810210796666888) (lf 136901614297241) (lf 12839366271999406604316) (lf 3391773)) (node (lf 122608365592727) (lf 35738356146207) (lf 6644342821) (lf 3490121))) (node (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (lf 3288637449) (lf 7315496973) (lf 958517)) (node (lf 10268876933) (lf 3959873587) (lf 52232641372183) (lf 70926620958785)) (node (lf 7969822190145161576584) (lf 12819341499) (lf 16980353181) (lf 3522857)) (node (lf 53328528793617) (lf 35738356260913) (lf 9076870068535266394278) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (lf 35736342732817) (lf 35738221944865) (lf 16712016103)) (node (node (lf 9887797121271134789636) (lf 86871619387416) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 385069) (lf 15906480325) (lf 16980549813)) (node (lf 12147925125) (lf 12148170899) (lf 12618104422856248573974) (lf 3227907)) (node (lf 50031738740763) (lf 1548349) (lf 53332690034719) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 123708011454623) (lf 869299194305052832) (lf 15906709681)) (node (node (lf 113810124955783) (lf 1277980) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 16040730831) (lf 1693423836756623476)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 16711950553) (lf 3195149)) (node (lf 85837127663781805736280076) (lf 95507501207548606221221916) (lf 1843297) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (lf 3557072901) (lf 12027736550504854511622) (lf 1007699)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 14027448465) (lf 8389615675)) (node (lf 118208171532423) (lf 7010591510958326464662) (lf 14698569883) (lf 3277079)) (node (lf 86441664234464075638292494) (lf 103915996946589) (lf 1013431976714764496) (lf 3506497))) (node (node (node (lf 1677795333) (lf 3416479) (lf 1677795333) (lf 1677795333)) (lf 56628540203047) (lf 181425459019852) (lf 2056403)) (node (node (lf 10182836931263069331474) (lf 2064508) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12953460911) (lf 14564352149) (lf 139105067049149)) (node (lf 101715631349911) (lf 864792845495992472) (lf 16980353243) (lf 3162407)) (node (lf 8191210140627843072142) (lf 11732412989545260630046) (lf 1603345246266621988) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 53328528744465) (lf 11806492703664705503264) (lf 8389500973)) (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (lf 1433773) (lf 8707854109071898083468) (lf 8121147479)) (node (lf 30238247673875) (lf 33538661720085) (lf 9076798002144061571270) (lf 3293443)) (node (lf 87421711769747) (lf 33539064504349) (lf 52232909938719) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 106113677893777) (lf 630853) (lf 130857723101360)) (node (node (lf 82209907356971112272592904) (lf 126454441230366) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906349229) (lf 13893165199) (lf 206716776947830)) (node (lf 100615582834835) (lf 1499191) (lf 1117015867454570648) (lf 3260687)) (node (lf 103914654638229) (lf 106115557187765) (lf 70925010329681) (lf 3244349))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (lf 3557072901) (lf 117661570228358) (lf 679987)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 15101206673) (lf 2072701)) (node (lf 7895918115861830975622) (lf 9076653869361651826838) (lf 68725987057755) (lf 3424537)) (node (lf 88521357615247) (lf 7084401006900703232156) (lf 1013431976446263456) (lf 3211591))) (node (node (node (lf 1677860873) (lf 3383707) (lf 1677860873) (lf 1677860873)) (lf 127005875364007) (lf 14631420108) (lf 1728691)) (node (lf 99516339626131) (lf 11879686289) (lf 990910679371776148) (lf 1139548161054572732)) (node (lf 119309428007063) (lf 1116998273120764056) (lf 16980386013) (lf 3309863)) (node (lf 18144022470673) (lf 106115691372703) (lf 13208400238163494748198) (lf 3162451)))) (node (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (lf 88521357631633) (lf 106115691421857) (lf 138554371571884)) (node (node (lf 17043571204103) (lf 1245208) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 7449747535) (lf 7986667575)) (node (lf 47830836387863) (lf 11363716796102272647188) (lf 9076798002144061472918) (lf 3416479)) (node (lf 981886983952629915) (lf 35738221977629) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 123705863905425) (lf 13691822212) (lf 1007733)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228259887) (lf 6510223439) (lf 1121531563521933528)) (node (lf 118208171548823) (lf 11437260579116744491030) (lf 6241869851) (lf 3391763)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 70925010313249) (lf 3211583))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11544076420) (lf 5436399625) (lf 2007267)) (node (node (lf 15944596496403) (lf 136353804124246) (lf 15944596496403) (lf 15944596496403)) (lf 4362477615) (lf 6107586579) (lf 68727329366109)) (node (lf 18143619768329) (lf 136901614297269) (lf 53332555702301) (lf 3195163)) (node (lf 122606218076311) (lf 35738356244511) (lf 1884387) (lf 3408201))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (lf 3288653861) (lf 6241755205) (lf 8121131061)) (node (lf 99516339658901) (lf 3691421747) (lf 1098999269854576788) (lf 70926889590881)) (node (lf 7969714099905612644488) (lf 4228341811) (lf 139103322218653) (lf 3424553)) (node (lf 35736342749209) (lf 864796144299327662) (lf 127008828350631) (lf 3473751)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539297) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677910169) (lf 106115557105825) (lf 16040911023)) (node (node (lf 87420906365063) (lf 123155772080156) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 5302181903) (lf 16577781975)) (node (lf 30238650327059) (lf 101716973625493) (lf 14564384921) (lf 3522821)) (node (lf 33537319477269) (lf 68723839311901) (lf 122610245099679) (lf 3522869))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (lf 8264866511433774596240) (lf 6912925767) (lf 974947)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 6510223377) (lf 1121531562716496056)) (node (lf 100615985488019) (lf 11437512784544503480342) (lf 104576584825608357357961242) (lf 3227925)) (node (lf 52231030448159) (lf 139101174472885) (lf 12987084341976450596896) (lf 3375425))) (node (node (node (lf 1677795335) (lf 3539321) (lf 1677795335) (lf 1677795335)) (lf 6912598055) (lf 180325276221448) (lf 2023651)) (node (node (lf 29139004497941) (lf 1835104) (lf 29139004497941) (lf 29139004497941)) (lf 3288702993) (lf 1728659) (lf 114852675792889672658288700)) (node (lf 1261025489527685140) (lf 106115288703129) (lf 12839492372788972978204) (lf 3490077)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 7315431461) (lf 3539273))) (node (node (node (lf 24740957921293) (lf 126453501706256) (lf 24740957921293) (lf 24740957921293)) (lf 162730942447652) (lf 14027432133) (lf 16980582645)) (node (lf 12147957909) (lf 3691405331) (lf 12618104422856248672326) (lf 14167680481138641207360)) (node (lf 7969822190145161560200) (lf 12685107355) (lf 139103053652125) (lf 3162411)) (node (lf 53330676293663) (lf 35738356260897) (lf 8781695141208057757862) (lf 3391835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c4474c3db0819 0x23b621f84fe91d7 0xd1e1a38663069d 0xc8e191865b0659) (w 0x6c21a7c3030695 0x208a477c2a90556 0x1904280482390ce 0x1c943f985018a0e)) (q (w 0x162c283c1630e96 0x24e244809291e3 0x1bc637a86550de1 0xc9a37ac58b0a01) (w 0x1fca479c3bd06be 0x1f563ea88f590de 0x193419e48f78a02 0x1c7441787a70bde))) (q (q (w 0x14043fb87f90e36 0x1c6e34b843f04c6 0x1d2c47cc86f0f41 0x23f6433886491f7) (w 0x19c00248ff902e 0xbc21b490180be 0x137434284ed09e2 0x6e41bf819a9207)) (q (w 0x23d43a549058366 0x241e03781630a06 0x2426321864f0a05 0x13be27b865909dd) (w 0x1a14375866709e1 0x242e17b833a89ef 0x198428b490d824e 0x37c18a45118a22)))) (q (q (q (w 0x1bd608b86f48a2f 0x1baa3b6c8450ed9 0xfc414a490f8cba 0x87c0be43eb87d6) (w 0x244e2ea85ea9223 0x13c23aec8670eb9 0x219c3e0491581fe 0x1b0432986be922f)) (q (w 0x1b0643187e28d7f 0x20e640188451071 0x246611c821f1159 0x194240ac86f1029) (w 0x1ada426c725109a 0x8840bb491b8d02 0x20bc42587f6923b 0x1fce40a87f28fef))) (q (q (w 0x1e6240ac81d1035 0x1a8c1a5491f922e 0x248e33f86ba9243 0x2452492c59b0a25) (w 0x1c3439749158d12 0x1cbe43187568e1b 0x1efa3abc22b1131 0x198c193492791f2)) (q (w 0x24ae10a81e09253 0xc5a496c7a10671 0x18ec188492f85ee 0x1a6c46c43118632) (w 0x1c4638887488633 0x1bc238ec71d0ebd 0x23023a4c8c1077e 0x20443f4475f81fe))))) (q (q (q (q (w 0x24c614684670f0e 0xc9a499c69d0d75 0x1aaa49ac0f3060e 0xefc37749378cea) (w 0x1c543c449398d0e 0x219c42a4789851a 0x24f6355893b8f32 0x136c278493f925e)) (q (w 0x24fe348893e9283 0x1bba4a1c64d0bc9 0xa524a2c3cb0d0e 0x8540bb49478d9a) (w 0x24fe33b893e9293 0x252e2be868509e1 0x1e624a6c2a30529 0x184c378494f90ce))) (q (q (w 0x20743ce457f8afe 0x254e33b86aa92a3 0x22ee45d82391171 0x215a4aac60b0de1) (w 0x25663e1895790b2 0x8b40bb495b8d52 0x257e437882a92bb 0x2586330866f0699)) (q (w 0xa324b1c5730b8d 0x196c37547878f0e 0x8ac07b817e92cb 0x4e4097800c92cf) (w 0x21a24b5c8cb12d3 0xd5c445486990b2 0xd8c45b496d9112 0x219245bc96d06ba)))) (q (q (q (w 0x1f0a48bc40d122e 0x168a4b6c77710b2 0x77c255896f8a8a 0x21643ec497183ce) (w 0x1c643ec845c92e7 0x21ca38cc81900e2 0x214438347d980e2 0x25d6002878310e7)) (q (w 0x1dda4bbc3c90529 0xedc4bb477790b2 0x1443987e492ef 0x23fc36f487388ce) (w 0x25e617b831291ff 0xca24bdc6450bc5 0x15ac2a5497d8606 0xbdc19c456b8326))) (q (q (w 0xee41e6829492ff 0x7841c083f68773 0x1c54389498183ce 0x1c5618380d28e27) (w 0xc9c1f982a90529 0x260e181834f0652 0x1fe24c2c3090ce1 0x9fa3fcc7a7103a)) (q (w 0xc2414a49878492 0x262e12485e49313 0x1b7a4c6c3e90849 0x247c2064917922e) (w 0x23fe47f85bc923f 0x263e31882a70c51 0x2646340851d0d6d 0x185a486c6971219)))))) (q (q (q (q (q (w 0x9c24c9c629131e 0x1a0435c49958586 0x1fe63fc833c932f 0x113c4ccc4a30c61) (w 0xd6c13882c31337 0x25c4455499d80aa 0x25c62d381eb03f2 0x1d32478c11711e1)) (q (w 0x19ec0b286e511fa 0x230406f8559073e 0x9c40c88357114e 0x18a416182950c16) (w 0x1bec1088631131e 0x1f7640e87dc933f 0x9c41a2834303d1 0x22d4318899f0586))) (q (q (w 0x128c255807311e2 0x2354108844f095e 0x17e402a8439133a 0x1d524cec8d90bea) (w 0x267e0b287558e42 0x17d434c89911339 0xf041f5499d912e 0x86421584291343)) (q (w 0x1a644ce89969347 0x1c1c00249978bea 0x1c94496499d8e12 0xb241618422925b) (w 0x269e25a8630934b 0x58a4d4c19103c5 0x1cc22d49ab80da 0x9bc4c4834a935b)))) (q (q (q (w 0x26be18183249313 0x1ea23bec7210ef9 0x1c843cf47a98e42 0x1e7e4ba828c8e43) (w 0xa324bac35712f9 0x193419c47838f06 0x26c632285e092fb 0xa523f2c7e508cd)) (q (w 0xed414a49b3875e 0x26de44e89b5878e 0xa5413886cd1309 0x18c6318898f0586) (w 0x26163cc88670e99 0x208c3eb498f82ca 0x26ee41187749373 0x1ea4dec02d064d))) (q (q (w 0xaa419349bf804a 0x1f6e42587da9383 0x27160b289c38ea2 0x26ba4e3c2f50655) (w 0x1c1c48049c986ae 0xd5c1a747078e12 0x844102889c8e13 0x1c0c38080049203)) (q (w 0x1c0e42587788e03 0x8142de47798ea2 0x1fe63fc85049397 0x58a4e6c5830b79) (w 0x7e447849cf8232 0x1f0c42c874e93a3 0xcfc32183368e9f 0x23341ad88c4866f))))) (q (q (q (q (w 0x26644c8844e867f 0x17d434c85f900aa 0xabc1e748598586 0x1bbc37583b906fe) (w 0xc5a4ccc67109ca 0x1a40b249d3930a 0x1cc47888b493ab 0x18c4333899903d2)) (q (w 0x9c41a18341068a 0x12bc25184ab0422 0x15427c8439089e 0xd5c35b88970bee) (w 0x1ae402a885904e2 0x1a642fc867f0bea 0x22ac4cc81e893af 0x25c431888f10cce))) (q (q (w 0x113c25784a30956 0xd0c1a089d700e6 0x10e41388357068a 0x225c2fb85f900aa) (w 0x17d434c86b90d6e 0xd0627c88590cfe 0x1adc1a0851d11b1 0xd0633f85f50d32)) (q (w 0x266a1a1c2f70679 0x265433f86b70a3a 0x1a6435c834106b6 0x19fc2fc85f500aa) (w 0xd1603981628683 0x17de208874f02c5 0xa022fcc0e102c9 0x1e8419e46318492)))) (q (q (q (w 0x63c0da47258e4a 0x216604580b88f43 0xc54478c6490dbd 0x1c5c3cc886512e3) (w 0x1d4c4a883148e2f 0x1fcc2df47998c6a 0x270c0b148658a02 0x265617780b892a3)) (q (w 0x5924ccc0730c61 0x63c069499b80e6 0x239a4ebc0f11387 0x207a1a0c341132e) (w 0x265e2de80d5133e 0x19ec435879d12e1 0x25c603b80b490d7 0x267e29586810d79))) (q (q (w 0x13c24ecc86f0ee5 0x64c0da49db8afa 0x1fe634b87f893bb 0x25fa4efc0d502f1) (w 0x247c18949e187b6 0x278e26d8512923f 0x207425f881b0b81 0x206e17084110f8e)) (q (w 0x164c23386c11015 0x27961bf83d08d83 0x1042055c2cb0155 0xeec4d949e785c2) (w 0x267e1ae899e9367 0xd044f4c52b1235 0x1ae21a0c5f50d32 0x13ba2fac68306ae))))))) (q (q (q (q (q (q (w 0x15c445349eb885a 0x27be26d84f293db 0x27c618b864d0bc5 0x5924f9c2cb0159) (w 0xa0a4fac2830ef2 0x192c2f549f780e6 0xb944d949f98a0a 0xc924fdc429084a)) (q (w 0xa9c37686690546 0x27fe05080ba93fb 0x6060c081831261 0x280634085270d75) (w 0x1a64501c6070d71 0x24003814e940b 0x281e2cc850e829f 0x26f618189bd1391))) (q (q (w 0x282627085950a1d 0x1a8c0a184e30a29 0x18bc2f986329417 0xec41e082948be7) (w 0xc1412b83248763 0x26e422d43c18522 0x283632585ee9373 0x9d23eac7d508b5)) (q (w 0x2584507c34b0592 0xfb41d84a118cde 0x2632509c4290856 0xbb417382950762) (w 0x2074413498d9426 0x285e30586ec942b 0x109421582ed07d5 0x20be425882e9433)))) (q (q (q (w 0x173a50dc4c30b9d 0x16642e74a1d8b36 0x15942e54a1f8986 0x27644154a218b2a) (w 0x209642588249057 0x212e0be802302f1 0x26cc1f582c30851 0xbac1f542c38776)) (q (w 0xb4a4ecc4250856 0xfac1728a238142 0x27641dd89b30586 0xfb417682948587) (w 0x2896212842b07d2 0x215a513c26f0691 0x215e35386df10d2 0x214a434ca0d0a09))) (q (q (w 0x28a6353850311ea 0xe12515c3e90529 0x146c4f14a2d8322 0x28c621685e4945f) (w 0x28ce01180250645 0x253251ac1910369 0xc9c1968305058a 0x3fc279432d8856)) (q (w 0x195c3368328929b 0x1a2426d894c946f 0x1c4e38980049473 0x6940d4807f0301) (w 0xb3c317407f83de 0x117a0c0c2e70852 0xb9c4d941a580e2 0x10a41f689b29477))))) (q (q (q (q (w 0x2840f34a3d8856 0xfe61be83f8947f 0xc0c1a782c90699 0x29062ea85ec8593) (w 0xfe2521c6a1144d 0xca21fcc34f0592 0x1c0a849c19382 0xf4c1a34a458012)) (q (w 0x1f263e587c8948f 0x17ba524c0290371 0x293621f8a4b8baa 0xc9c164898307f1) (w 0x1a4c52643f98606 0x285650a8752949b 0x293e11383eb0851 0x13c2528c0510691))) (q (q (w 0x160c2e54a538ade 0xf0c1d9829494ab 0x296601384f294af 0x198432980fd02fe) (w 0x1d963e5876494b7 0x103a52ec68f11c9 0x29863558a5f92b2 0x28f651e8a3b1449)) (q (w 0x298e1dd82ed0855 0xcb61df832d0849 0x546181830702a1 0xa4532c2ab04ad) (w 0x24e015809294cf 0x2aa4f9c04d13e5 0x1a0c4e440ab809a 0x1c2634e87089393)))) (q (q (q (w 0x25d24c8c69b1321 0x1a742fa49758d06 0x28e628f8a388beb 0x24ba479c0f711e5) (w 0xd7c4b3492f8cee 0x26f61ab89bc92cf 0x23b24a6c6891299 0x19f44c548ed8d26)) (q (w 0x27f61e489fc9317 0x27624c4c6a11311 0x198450849d98446 0xb0e11182c29423) (w 0x124c1c2c91305 0x1c14002470f8e1e 0x1638580048e0b 0x10200fc71f003d))) (q (q (w 0x1cd406440418e46 0x1c7e39b80c88e17 0xa32064c7390191 0x1e0414647238efe) (w 0xa363c2828c8e6b 0xdea180c7950601 0x1f84233437b8f56 0x1ce63f184668e6f)) (q (w 0x119a3bfc7e708cd 0x1fac23347818fd2 0x1e163f884d888cf 0x14fa26cc7ef09b1) (w 0x1ffc29f47958ffa 0x14fe400853e8f57 0x1d8a328c84f0ca1 0x21bc020476390de)))))) (q (q (q (q (q (w 0x1c2e437870a8083 0x1c7a3cac86f0f29 0x219c3d5471f90ce 0x194643386508f57) (w 0x3223a9c81d0ea5 0x1f2c3b040c9903a 0x1cce3e587328ec3 0x1ed200fc7cb003d)) (q (w 0x218439547b590c2 0x1d1643087448e57 0x1f323b3c8610ecd 0x218440447cb90c2) (w 0x1f86430883e8f9b 0x1cda391c8610e45 0x218426c473790c2 0x1c9e431872689b3))) (q (q (w 0x20d239ec8630e79 0x218c38247e390c6 0x1cd643187348e0b 0x1cfa39cc8630e71) (w 0x21443b5473f90a2 0xc0642883008ed7 0x123c8c8450f21 0x21141464005908a)) (q (w 0x1dfe422877e851b 0x1d6a3a1c8110e85 0x20443e8475b9022 0x1f9e40887ec8fa3) (w 0x1c3a3f4c8111009 0x20443c0470f9022 0x1cc63de87308f03 0x1eca3b8c7bd0ee1)))) (q (q (q (w 0x1ef43c947b38f7a 0x1ef634189bc8f27 0xd1a3f5c68713f9 0x11ac48147ed9312) (w 0x1fc612489f08fdf 0x10223fec95b0821 0x1ffe1ed890d124e 0xc4a400c2490bcd)) (q (w 0x2292402c2491286 0x1e7a404c3970732 0x91c408c2fb05f2 0x95a40ec311062a) (w 0xca44e08835804a 0x253c4118804907f 0x208c2f148058cfa 0xf6c093833a908b))) (q (q (w 0x214649d8314909f 0x1032430c2f70d52 0xe5c3fe486392b2 0x21be43186a890cf) (w 0x179414f84791261 0x11044ce49038bc6 0x140c28084d5124f 0x26f61ed88ca9313)) (q (w 0x239a475c95b11d5 0x130c2e3495b8df2 0x245426f800c93e3 0x1ffe1cb87fe93fb) (w 0x29a637c839f11d5 0x29ae3cd88250bc5 0x109417282eb1455 0xfb42144a2b8856))))) (q (q (q (q (w 0x29be21684f494db 0x2ca538c2f50675 0xc92539c2c5059a 0xf041828a75805a) (w 0x1fac16282950783 0x29de196842b084a 0x1b6a53cca670371 0x208c47e85e30c8a)) (q (w 0xa9c4a34a7b8cf2 0x1aea153c6f10dde 0x251e34d86810a3a 0x29f612f82650f3d) (w 0x29de1df868714ed 0xc9c01682ad04ad 0x1bc43778669064a 0xc141e0832694ff))) (q (q (w 0x2a0602c80bc8783 0x592541c10f1339 0x98c5204a8581ba 0x2a262c385bc950f) (w 0x2a2e0b183350505 0x1e7a546c10f10e5 0xa0419c824b05fa 0x167c270856a951f)) (q (w 0x1d54545456b8d96 0x143a346cb8efa 0xec545c12b0e8f 0x554538832a9523) (w 0x17c3894a7181aa 0x43c19d4a9380ce 0x9743c4871305fa 0xa0c125824504c2)))) (q (q (q (w 0xbfc19d4a95850a 0x2a5254cc10f152f 0xd2a549ca991526 0xc0c1a9814907de) (w 0x1c0c42d4a958d46 0x232c1f788b49537 0x2a7e086815e953b 0xcea550c353135d)) (q (w 0x1b343774aa38c9e 0x2a9e0028740954b 0x2a42554c4890129 0x58c14180d701ba) (w 0x2a463be875502ca 0x18d635786350d61 0x1abe43d82171139 0xcac358c031086d))) (q (q (w 0x1bc427a8669090e 0x1a1c2be81050dde 0x35c0af4aab89b6 0x98c2f74aad821e) (w 0x1ea43be8a92955f 0x2ac603986ca9527 0x1c3a559c10509e1 0x98419e4ab581ae)) (q (w 0x2ae610288a6956f 0x226a55dc3530695 0x2af61028901152a 0x2afe02f811302c5) (w 0xcf4541c1191505 0xbfc07481609583 0xa041258ac10662 0x52445543318e7e)))))))) (q (q (q (q (q (q (q (w 0x2b0e08a833a8e7f 0x8140fc8abd1131 0x1c8c3d683a6957b 0x7540d84ac586ea) (w 0xce2564c0b3158f 0x9f413b87830662 0x192432286c70bc6 0xf9414687ba8663)) (q (w 0x17541354acb86e2 0x2b3e06a84f0959b 0x2b163728ac50db5 0x2b46244802b086d) (w 0x1a2408281b909ea 0x1b7c36286c095a7 0x2b5e2d0851095ab 0xe4c56cc6c70dbd))) (q (q (w 0x2b6e2b4846e8727 0x59256ec11310e5 0xc0c1b64adf81aa 0xa02570c3230656) (w 0x1d5402f81630076 0x2a544594ae38efa 0x18443f1878c9167 0xa7c23a8ae585c6)) (q (w 0x1cdc419861095cf 0x2bae033828095d3 0x109a576c3bf1555 0x2bb455c4aef87d6) (w 0x15f41e58ad29573 0x7ac55c890109b6 0x2bb614f8ae89573 0x2bc617187230f15)))) (q (q (q (w 0x239a579c01b0bcd 0xa7c3084ab99572 0xc0c1a9832695eb 0x288e1fa8a2295ef) (w 0x1ea40b1827b0679 0x6c0b24af98eaa 0x92c03385e715f7 0x2bf608781190e0a)) (q (w 0x2bdc57fc07315bd 0x1a1c42f87551196 0x92c3894b01877e 0x184415a883d0502) (w 0x2c0e1fd829f15ce 0x178c3288241138d 0xa6c0d34b059046 0xa0415a82e3053a))) (q (q (w 0x1e343a080e90bba 0x1df42188705000a 0x1c4c3e94b078ec2 0x179c4d6824b088e) (w 0x14ec58285d5160e 0x2c0c36085390a7a 0x3540608119022a 0xc34039816502c6)) (q (w 0x217c3be87550cea 0x21743ee88551046 0xefc1fd8687092a 0x12fc58084bb0d22) (w 0x217440a85bd0b82 0x9bc4bb4b018c6a 0xf42ef89ac9607 0x161c3a2812b15c6))))) (q (q (q (q (w 0xa7c3088ae91066 0x594060885d0fba 0x217c3aa807302c6 0x179c218887295d3) (w 0x10341c38ae10482 0x54c36081c50226 0x10c43a34b078d0e 0x208c57185e70256)) (q (w 0x58c0b280c110aa 0x1d1e42f875500e6 0xdde1bb83010f05 0x1a34581cb0311c5) (w 0xf44d685dd0ca2 0xc0c1a883771516 0x10341e988cb0d46 0x9041258ae1070e))) (q (q (w 0x161c29c853b0e8e 0x235416b82dd160e 0x354060810b15d2 0x1cc25d816502c6) (w 0x1f2433a830d02a6 0x2154411885f0eaa 0x125431a885d0fba 0x10c4380453b8d0e)) (q (w 0x186c5438447135a 0x1f2c3f088d505ae 0x257c14f86111066 0x21743ee849510a6) (w 0x58c08c81650182 0x1d1e42f875500e6 0x3a2574c4310e09 0x1c3c3a087870716)))) (q (q (q (w 0xcd4218840d000a 0x2c1e06082810bce 0x2a3c38783d50f0d 0xb7458382770496) (w 0x4643a388d505ae 0x12ec0b281630182 0x2c0429d869100e6 0x1ea43e48675061a)) (q (w 0x208c42f877d0eaa 0x2ae42e085bd10aa 0x14ee31a885d102a 0x1d1e0a581430019) (w 0x239a547cadd0d81 0xd4c465453b8a76 0x2ae654e83bd0842 0x2b7615b82b5066d))) (q (q (w 0x7ac55e8ab911a9 0x2672580c1f90422 0x55c0aa8119003e 0xcec04285d90bb6) (w 0x1e3c1b987270ca2 0xb8c5788a990f1a 0x217c3d488551596 0x92c1404373853e)) (q (w 0x1ec40ab8119000a 0xad41d38a99066e 0x14e41b9828b056e 0x18343608ad50d8a) (w 0x1df43d48675053e 0x217c348885511fa 0xadc19c4ad58c6a 0x19241988277160f)))))) (q (q (q (q (q (w 0x1b9436d8a7b0536 0x1362198c8fd1046 0x1b7c1b98acb1532 0xb8c578878b0d8e) (w 0x215447e885f0f52 0x1eba584c60d053e 0x1b7c12583a7133a 0x55c08c86490502)) (q (w 0xad454c83370672 0x2c24585c28b056e 0xcc414f8ad508ca 0x1df43aa87a90cea) (w 0x217c348885511fa 0x7e41078b010c6a 0xb5418682050422 0x183c14d86e48663))) (q (q (w 0x2c261c68ad895ab 0x26b43488a87088d 0x600084310256 0x1ce406080e90b0e) (w 0x1834039816502c6 0x1f2c3f086db0c36 0x1b1c1c9873d0e8a 0xb8c578878d0f16)) (q (w 0x214c4af885f0eaa 0x215447e8ad50fba 0x20542e084950cea 0x26b239ec63510ba) (w 0x92c2ef8a8b007a 0x5940b182810182 0x1f7442f877d0eaa 0x111c4d6474590ba)))) (q (q (q (w 0x2a1c38987d3161b 0x92c2ef86910232 0x58c1408745021e 0x1b0436286db00e6) (w 0x257c42f877d0eaa 0x23f442e87dd10a6 0x125433a863510aa 0x44c125899c8e8b)) (q (w 0x1cc0b18281021a 0x1d142c38b0f8fca 0x125442f877d0eaa 0x18d442e88150b82) (w 0x11c44d886da8e8b 0xad43a249b18c1a 0x26c4186873d0576 0x217440a83310b82))) (q (q (w 0x18d442a882311fa 0x4074473d8cea 0x1b142c386df073e 0x5940b189310182) (w 0x1f44424861b00e6 0x1e1c3c487430e22 0x214c4af885f0eaa 0x17044d884950fba)) (q (w 0x2c24411885d102a 0x19d431a885511fa 0x2b54186873d05ae 0x18d442a88fd0662) (w 0x2a9c07440018cea 0xa0456685e48e7b 0x170425f80008e8b 0x14ec42e88150662))))) (q (q (q (q (w 0x1ea458540018c6a 0x23f456a885f0efa 0x2ba42f2433190aa 0x135c19c827704c2) (w 0xdcc39c8acb0c96 0x1b1c17e84b70dbe 0xb8c5628af10f1a 0x2b5442f87a90662)) (q (w 0x83c0fc8211040a 0x215441188fd1362 0x16f42dc8b010d22 0x217440a853b0002) (w 0x19d416a830d0c6a 0xcc654a88b48003 0x23521b9c03d0bdd 0x2902198c8cb0662))) (q (q (w 0x2be226bc2bb056a 0x1e3417e87050232 0x216a29dc2e315e2 0x175435685e3104a) (w 0xc8a3e8c6750d1a 0x1f4254ac3531366 0x118c5208af504ee 0x257c26b85930c36)) (q (w 0x1a3433a86ad10a6 0x126c25085ea9483 0x1f8c3e687e11482 0x135c171878d0f16) (w 0x1754356885312be 0x1792250c6750d1a 0x1b044ce824b0866 0x4643268593101a)))) (q (q (q (w 0xad454c83370672 0x203c3c882e3056e 0x208c42f87a90b26 0x2bd457e46c190aa) (w 0x1e3417e87e315f2 0x118c3aa82e315e2 0x1f86223845c8f23 0x92c406c7130fa6)) (q (w 0x1cc1404aa784fa 0xcdc08c8aa7159b 0x1ea415b82b51532 0x21743ee885f0efa) (w 0x1e4433a86910d5a 0x208c42f84a10d82 0x19d434886ad10aa 0x1c14033845c8943))) (q (q (w 0xbf457c8119021e 0x1b061718af10f1a 0x21743ee827d08b9 0x1b0415a8acd0f23) (w 0x1df43ee84a10936 0x1a44356885f10ba 0x266a250c6750662 0x19c57d46c18e7a)) (q (w 0x2bee0d386c0954f 0x2bea57ecaa70a7a 0x26743ac8afd031a 0x193457c810f154e) (w 0x2b8c41185e30bce 0x217c42a87550ec2 0xa6c19886910d5a 0xa2414f829d0532))))))) (q (q (q (q (q (q (w 0x63633a830d0942 0x5940b180c10e25 0x2b3414ec27d0496 0x119c3c982e3056a) (w 0xacc54a88ca8943 0x3044ce878f05c6 0x92c0b2816301aa 0x22923acc24104fa)) (q (w 0x2bda3c9c3bf077a 0x1d1257dc687077e 0x1c143b380670866 0x10ce171878d0f16) (w 0x10cc3a2c2b51599 0x12843ac8345021a 0x1d543be8823157e 0x19d4356885f10aa))) (q (q (w 0x11bc225850e8867 0x15e42b384eb001a 0xab43a484db01e6 0x2bec192802d04ae) (w 0xd4c4738687077e 0xc3434588cb0606 0xc9401682568943 0x239c34383bf15f6)) (q (w 0xa5c465830306a6 0x10ce46a84a10866 0x217c3a4c7550689 0x45457ec6ad0eb3) (w 0x161c2c684330d22 0x16bc2d88675031a 0x437e86f70b06 0xdce01d8372831b)))) (q (q (q (w 0x1c3400b809d015d 0x10ce405880f0e0a 0x210c3e98a410fc1 0x1f744ce8713106e) (w 0x217c399843310ba 0xb6433a86910d5a 0x274398883c8fc3 0x5c2f380af0c22)) (q (w 0x118c3f0824b0036 0xb6416f84330b26 0x2154411885f0e66 0x27633a86910d5a) (w 0x27416fc49b08b9 0x58c0b28119021e 0x217c42e87550fba 0x19d419886910d5a))) (q (q (w 0x204547409d80da 0x43405780170e7a 0x2afc0b181650386 0x1ab442f87550e66) (w 0x19d418688d50942 0x70e04e806d0b06 0x58c219c75510bd 0x1a4408a84a18d5a)) (q (w 0x161c2c681c30e63 0x16bc0c6806d013a 0x1bdc37e86750b62 0x12fc2dd409d8002) (w 0x70e55588a6831b 0x23543f0c79311ce 0x2b9c2f1480f840a 0x2be456e827d0c9a))))) (q (q (q (q (w 0x210e3aa87a902c6 0x239a520c47515e9 0x271c19c4b0b8dee 0x26743c782e3056e) (w 0x90414c82770496 0x22d41118aee938f 0x14ec14b8aef910a 0xad457385e7154e)) (q (w 0x1a1c1df89c70502 0x1ea416a88d511ce 0x210c08781190efa 0x1bf437b88551046) (w 0x217c3aa816501aa 0x1cc33a86910d5a 0x12fc37e86f7101e 0x217440a880f0b76))) (q (q (w 0x19d419886910d5a 0x20da4e3c6f70dfa 0x9ac5664b11933a 0xb8c14c87d11627) (w 0x2674382878f0ed2 0x92c5794b1595ce 0x11c43ca8b0e95e7 0x12642f185e70c8a)) (q (w 0x58c0e3827d04f6 0x2c5406380c3021a 0x2b9c4cd8af3157e 0xa7457547958cea) (w 0x2bae419883d0e02 0x234c34389770655 0x1f9254ac303152a 0x26740c184bb096e)))) (q (q (q (w 0x29044cd8af30e7a 0x7340e5810d15d6 0x1e5415b82b50572 0x208c40a8abf0b76) (w 0x21743aa877d0eca 0x1ab442f885510a6 0x60e0fc8675061a 0x58c0e5c10d0e09)) (q (w 0x179413e824b0f2b 0x1e343f18af508f2 0x205c411829f05c6 0x2c3e40f8755157e) (w 0xb8c0b181cb0f19 0x178c14c827d0496 0x2afc40b8823161e 0x232a0e5c81f0eaa))) (q (q (w 0x9f40b280d5152a 0x2bd423c85e50482 0x205c411881f0eaa 0x2b7e56f8a94961f) (w 0x2c3c2f1824104fa 0xae40e6810d15d6 0x72c15982b7056a 0x205c41187650efa)) (q (w 0x72e40f8755157e 0x7323cacabf0f29 0x61425b83e30136 0x12dc04d41858e3e) (w 0x4340c280c3038e 0x26ba0c2c1f90e0a 0x1c7e1a98687077e 0x2bc439b81870a7d)))))) (q (q (q (q (q (w 0x1020c3c2e30f16 0x44c0c384930932 0x1d2c3aa8763030a 0x1ed439587950e9a) (w 0x11c4171878d0f16 0xa6413e82770496 0x7e457385e30bc2 0x61655f829c8083)) (q (w 0x73408681131339 0x92c0c2874b0ec6 0xd120c3c837107a 0x2afc5538701021a) (w 0x44c033899c853b 0x1c0c0e68281021a 0xa743a587510ec6 0x20cc41b81870bca))) (q (q (w 0x1c7c47341879482 0x22744db8aaa853b 0xea40d4829d11a6 0x35439487af0106) (w 0x4340898a95133a 0x1d2c3ae8763039a 0x92c2388adf0e9a 0x178c2f0824104fa)) (q (w 0xadc15a82b9030e 0x104159828b050e 0x7e40e585bb061a 0xacc3c682e28083) (w 0x9f41258adf0f2a 0x26a0c3c2410532 0xa241f181cd0932 0x1ee4396878f05c6)))) (q (q (q (w 0xb8c14483e2850f 0x1cac386878b0f76 0x7240e384990136 0x19c143899d0186) (w 0x26e55f816302be 0x434387876f1625 0xd341a988d48187 0x19c140825b0393)) (q (w 0xc0c04d810b0186 0x61c3a28abf1196 0x1d543be87651196 0x72c2dd80411052) (w 0x190434688cb03f2 0x1a2c321863d0c7e 0x2352020c6750306 0x1c3c3b7409b853a))) (q (q (w 0x17941408aa704d6 0x1a34465809b0482 0x58c356810d0c7e 0x1df44118957157e) (w 0x207c40b88190eaa 0xc0c0e440c38cea 0xa343dd83e28307 0x61e0e681c706f2)) (q (w 0x1b40fc80c30319 0x210a020c04105b2 0x20540b185bb00da 0x215442e87551046) (w 0x1a4408a86ad10be 0x2744e381f90082 0x19d400086fd0dee 0x11dc23d85e68003))))) (q (q (q (q (w 0x200c06b855e8083 0x2763f2877f133a 0x30e29980c709b1 0x22aa0e3c29f15c9) (w 0xd441a4814906a6 0x1c120e4c3030d46 0x2be20e5c119021e 0x179c3268aa7151a)) (q (w 0x2b8c0208aed0bc6 0x68404342878eaa 0xcac33486ee810f 0xea634383bf053b) (w 0x20f21f1c47b15d9 0x3a224ccaf50f12 0x1ca404344d98aa2 0x46429d899d015e))) (q (q (w 0x58c0b280c10e66 0x1f342c940878eaa 0x1cf407481130e76 0x30429884610aae) (w 0x14fe32685e08a67 0x14cc547849b0f21 0x92c0b181650182 0x16a42d6830d04fa)) (q (w 0x18d442f87550a62 0x2bcc547449b8b56 0xb7c060853107c6 0x10416fc16302ca) (w 0x1f743aa85a900e6 0x126c42f85ad10ba 0x16ac31a88551046 0x72c19e43e38cea)))) (q (q (q (w 0x2bc417182fd0f1a 0xcf413d81608397 0x164e2ef845e8937 0x73204dc09b1195) (w 0x1cf20e6c2b70572 0x1d0426c84670aae 0x43c08c8713000a 0x217c3aa816302ca)) (q (w 0x18d215cc6910d5a 0x1a1c14e45ab8866 0x23541d488e6853b 0x217c3aa816501aa) (w 0x9f404d86910d5a 0x26e2a686750482 0x1b404b826b0501 0x20cc0c381c70ece))) (q (q (w 0xcc414f8af5039a 0x1ab431f868d0bc6 0x1d8c381885d0082 0x1d2c3a887531046) (w 0x22ca04bc6750e9a 0xd120c3c8d515f6 0x2a9c4064097812e 0x16cc31f868d0bca)) (q (w 0x61c31a86ad157e 0x30441187dd10b6 0x1dd43bd870301aa 0x61e33a828102ca) (w 0x1a8c46a8a9d1575 0x1cc0c341c78606 0x2a9c5888af4830f 0x1ab431f85e50bc6))))))))) (q (q (q (q (q (q (q (q (w 0x1dd4381882310b6 0x61c2308acd0cea 0x1a8c0c1825b157e 0x232c08581c7021a) (w 0x178c41b8af4830f 0x1ab4033863f133a 0x1c0c42e80410502 0x1d343a887531046)) (q (w 0x71c08681870226 0x25c085818304b6 0x26c33a88cb0d46 0x1ecc1d6409787c6) (w 0x2bd424c883d06f6 0x37429b8535053e 0x255c15c828715e6 0xad43aa81650082))) (q (q (w 0x1df41408333066a 0x217c42a88230e92 0x60e33a86910d5a 0xa5c47383bf15dd) (w 0x68424f80af010e 0xc3436084b708ba 0x104571873305aa 0x5943a48115021e)) (q (w 0x1df414082b50eaa 0x2bd441c855e810f 0x11940438af301ba 0x1d5418681650306) (w 0x2354020885d0fba 0x1ab442f88551046 0x14ea043c6910cea 0xce415b83e50512)))) (q (q (q (w 0x1eec57a85e30c9a 0x1b413d800515d6 0x43c08a808700ce 0x2b8c41180410e92) (w 0x21543d487550efa 0x25c34886ad10be 0x433a880f0136 0x1a342ea8372810f)) (q (w 0x19d42d482de812f 0x1f7442a88230002 0x217c3aa827d10ba 0x21c10886fd0c6a) (w 0x60e26d84f48137 0x10341e98b0306a1 0x239c181829d070e 0x2a2c04b88cb0d46))) (q (q (w 0x136423340978216 0x2afc0c280050e82 0x1f242a6830d012e 0x92c120885312be) (w 0x58c0b280c101aa 0x18d442f875504fa 0x16fc25b82110dfa 0x217440a80010136)) (q (w 0x21c10886fd0c6a 0x11cc29985be812f 0x92c0b18165012e 0x844000830d04fa) (w 0x217440a885f0eaa 0x25e04386fd0c6a 0x9aa04dc7590c69 0x1da457a81858fa2))))) (q (q (q (q (w 0x3043898705107a 0x178a0c3c28102ca 0x1a3452541a18ba6 0x1d540398186838f) (w 0x10442f8ae30efa 0x19d431a88551046 0x1bf410882d70136 0x20cc3b3826a830f)) (q (w 0x179c2f28af50baa 0x61c0338aa70502 0x19d404b8ae30082 0x1d5416b82110002) (w 0x2154411885f0efa 0x25e04386fd0c6a 0xe1c20683d50f05 0x46406a899d0646))) (q (q (w 0x92c0b18165021e 0xb7416b824104fa 0x10341c586c0830f 0xb5c387878707aa) (w 0x119458641cd85ba 0x20ec3e587e90abe 0x98c06e8af51066 0x2a9c14081650bce)) (q (w 0x26c08781cd00ce 0xdb40c38ae30082 0xc340a98097065e 0x8441fd80010cea) (w 0x217c3be87550f92 0x21743ee88551046 0x10604386fd0c6a 0x1b72043c07308b9)))) (q (q (q (w 0x29ba04bc60f0536 0x1b7204dc4db020a 0x19243d883a70b26 0x2a6419c8119000a) (w 0x72c14582b715ba 0x83c2da8b010d22 0x217c3d482d5061a 0x1f7433a885511fa)) (q (w 0x156437b863510ba 0x92c13b827d0532 0x1b442ed884c830f 0x7361818aba8397) (w 0x1cdc13dc4b708b9 0x3a439e873b007a 0xf60b181650182 0x153c2aa830d030e))) (q (q (w 0x21743ee885f0eaa 0x9f42ac86f70c6a 0x84401e40e98496 0xc3413e824b01d2) (w 0x217c3aa854f0aaa 0x1bdc31a885d0fba 0x30439e403d8ab2 0x61e018800c81d3)) (q (w 0x1cd438883d70255 0x9ac20687690ede 0x17942f385d50db2 0xc0338aa70502) (w 0x9f6074899a8007 0x1d543e4830d0006 0x156442a88230efa 0x217c1088ae30cea)))))) (q (q (q (q (q (w 0x1032001c6f70c6a 0xd12143c38d07ae 0x217c10887550006 0x1b02001c6f70c6a) (w 0x1b642064289821e 0x2a9c14085e7066a 0xc3a4828900ce 0x84416b82dd15c6)) (q (w 0x1df43aa87c9061a 0x19d442a882310be 0xf42ac86f70c6a 0x9f2001c0010082) (w 0x1dac3c74289861a 0x175414f826b05c6 0xa042f285e7056a 0xa261448067154e))) (q (q (w 0x12e40958099015d 0x1da43b787390e22 0x2a9c2f285d504d6 0x594060873d002e) (w 0xa2403682d90502 0x2c045718345061a 0x1ccc3be875505aa 0x1e343978188802f)) (q (w 0x1b6457882e306f6 0xccc19a8645053e 0xa042f285e7056a 0x45413e8067154e) (w 0x12fc22f4099821e 0x1b40b280e9154e 0xc3457187490132 0x15643be87550a9e)))) (q (q (q (w 0x183c4bd80968133 0x214218801e812f 0xb8c3c687270e0a 0x43c08c8281056a) (w 0x2163be815702aa 0x213436e85d908bd 0xcec06181591596 0x1b1c17e878b0936)) (q (w 0x21456e8af105c6 0x7e410785b5012e 0xc00b86910132 0x208c47e87dd007a) (w 0x21744ab87a90eaa 0x18d442f885510a6 0x1bdc2aa854f0ab2 0x633a80010082))) (q (q (w 0x95a001c3cb1555 0x17c4e740178c2a 0x1060e283e6807b 0x1edc02084b70b7d) (w 0x217440a89310e6a 0x1f24208840f06e2 0x10637e863510be 0x104042c2bd13ed)) (q (w 0x217c3e4840f0efa 0x1d541a286fd0c6a 0x217c3e48411073a 0x60a020c6fd0c6a) (w 0x153c0204099885a 0x2b8c0c240418aaa 0x1db412282a104fe 0x1df43db87bb0e6a))))) (q (q (q (q (w 0x103c208837107ce 0x1bf431a885f0f92 0x92c0338284815f 0xeac06b8a9e8187) (w 0x1c8c3c387ad0e1e 0x55e03982848257 0x2bc55f812b048a 0x104420783710eaa)) (q (w 0x217c3be80c30f92 0x212057c6fd0c6a 0x217c3e4840f0efa 0x10405786fd0c6a) (w 0x1f242078ab1061a 0x437e863510be 0x59401d80e88083 0x1cc042c28302c6))) (q (q (w 0x4ae35181cc815f 0x1d440acc7030505 0x42c1a4816304b6 0xc0c46a812b06a6) (w 0x2a6c142412b8d46 0x234c001889c830b 0x5943bc82848007 0x73606a82410313)) (q (w 0x217213ecaf7135e 0xa2e22f82898fba 0x4ac1f689b304f9 0x1a2446a835300e6) (w 0x10602080011196 0x2be061830d015d 0x59422f80d50131 0x26743f28073096e)))) (q (q (q (w 0x155c5568689007a 0x1f7406180af0aa2 0x217c42e87550efa 0x402086910d5a) (w 0x1ab2020c54d0cea 0x208c42d85e50c7e 0x26614287750e06 0x13d2057c2190335)) (q (w 0x117a095c4db020a 0x18d442e87dd0136 0x8142da8073114e 0x10434485b70a9a) (w 0x26633a80988083 0x1bf420889590c69 0x1d543be80848137 0xc37b863510be))) (q (q (w 0x92c57083870136 0x4ac21680990482 0xe1868153020a 0x1d543be80c30109) (w 0x227437e863510be 0x418680730006 0x1b2c0e28a908007 0x205420781630b7a)) (q (w 0x217c42e87c90eaa 0x4ae03986fd0c6a 0x1ca429e8083034d 0x12fc4ce871308ce) (w 0x30412284bb096e 0xa0c2e085bd0076 0x58c0b280c3050a 0x1d543be8761102a))))))) (q (q (q (q (q (q (w 0x1cc31a885f10ba 0xc09588d4834f 0xe34480410002 0x146413186a31195) (w 0x1f3c22d8439088e 0x160c0c18705085a 0x304085803b096e 0xa0c2e085bd01aa)) (q (w 0x20540b281630186 0x21743aa877d0fba 0x136c039863510be 0x90414e88e68257) (w 0x3540c1842d0132 0x2a84465409982ca 0xa1435682410d22 0x1d443a9870310ba))) (q (q (w 0x239a04cc6750132 0x4ac37b8099077e 0x4020800300e6 0x84446a40038d12) (w 0x1b2456586de8133 0x1f4c39c87351526 0x117c25b84470f9e 0x2b142ef860d08b6)) (q (w 0x1a44131825d04c2 0x1f740fc8211040a 0xa14122828310ba 0x23f4039885f0efa) (w 0x4ae33a863510aa 0x2a740e482f110f1 0xc340958abd1572 0x83c0fc821103d6)))) (q (q (q (w 0x217c3be828304b6 0x2b4a095c0730c6a 0x1e4c0e188a509b6 0x4ac0f582050387) (w 0x402080030132 0x71437b81c2838b 0xc10281eb0132 0x70e17888848007)) (q (w 0xcf20e2c3dd081d 0x97454841c9822a 0xe4c23387870b0e 0x2c12125c77d0506) (w 0x1e0c1c383750a72 0x215433a81a708ce 0x170425d85bd092a 0xa1412280d5102a))) (q (q (w 0x594060899d0e26 0xa0c3aa81630076 0x1df4061885d00e6 0x26b42ee863510be) (w 0x1a44131825d088e 0x184438287cf1522 0x1254389870f0496 0x19d442a88fd0b7a)) (q (w 0x59406087011066 0xa0c3aa81630076 0x170425d80c30fba 0xa14122885d102a) (w 0x18d442f877d00e6 0x69c2c38466834f 0xec06087130d12 0x58c0b28283010a))))) (q (q (q (q (w 0x16f424a80730976 0x1df440a80c30b82 0x18d442f885d0eaa 0x2160208001061a) (w 0x1792061c57d1131 0x12142c041a78ba6 0x1bf446a424b89e6 0x159c224846e84fb)) (q (w 0x11ba150c51911c6 0x150445a82b98b42 0x19bc376848b0542 0xefc19586630cd2) (w 0x354120826311ce 0x59414282830216 0x217c3aa877d02c6 0x19d419886910d5a))) (q (q (w 0x2bea150c0730d12 0x736473871f039a 0xa840e687311195 0x1bf437b807304fa) (w 0xc33a8001010a 0x4aa042c0990007 0x404280030082 0x21400182050fc2)) (q (w 0x437b87e08003 0x60428003040a 0xe05184c70171 0x10643a857d1105) (w 0x21616b82dd0f0d 0x4ae30f826f0bf9 0x108a000c00111b1 0x23920e6c35307de)))) (q (q (q (w 0x1eec1f340018002 0x103c4b682828543 0xb8e06a89c485bf 0x2a1a198c74f02c9) (w 0x20ac14143338d2a 0xdee218845a86eb 0x98c2f289bb0501 0x41457b43a78baa)) (q (w 0xa021d5c689077a 0x88c21343ad84c6 0x12742f743e385e2 0x98c34a85d5150e) (w 0x111e21c851087cb 0x10da232c357128d 0x122e27884f3090a 0x2d224dc00901e6))) (q (q (w 0x28c2638581042e 0x28540b2449d88da 0x25dc30a86ec893f 0x14c0a644d9852a) (w 0x126c0a6c5130a1e 0x1a6c34184db0a3a 0x14ce000846502a6 0x1f6c279842d08b5)) (q (w 0x58c0068751020e 0x143c08581470872 0x136c28e849b0a26 0x1cc299869b0d06) (w 0x121423745338002 0x232a29ac4f109e6 0x20c2232c00108ca 0xe7c48b45378f52)))))) (q (q (q (q (q (w 0xcda29dc6fb0ab2 0x1dca2afc16311f6 0x15344cb4593925a 0x136c28e84ed09e6) (w 0x35420289f48b67 0x136c28e84f30b66 0x15e423745b78b06 0x150437d84ab11ce)) (q (w 0x147427685b30a2a 0x16dc2af810b09b6 0x10b42c1869b0d06 0x1f6c21c845a8b67) (w 0x5940a387510a2a 0x14d406a8107001a 0x126c45a859f0b42 0x1a0c1ed84db0a3a))) (q (q (w 0xb8c29a45b78d36 0x10e4255859f135a 0x136c28e8515116a 0x13c2171c69b0d06) (w 0xb8a2ecc4db0a3a 0x16dc2af810b022a 0x238a171c0010b66 0x26422d9c9910c0e)) (q (w 0x98c2d945b78c0e 0x1cc46a800105c6 0xae2171c53308ca 0xdd42f742b98b3e) (w 0xdd62ea869504c6 0x26ca232c77902c5 0x276416189fb059e 0x12f42e042c38446)))) (q (q (q (w 0x14ce2ac85bc897b 0x16ce17682e70529 0x41718361128d 0x176e334832885c7) (w 0x177608584390a31 0x2d22f3c44d0a29 0x22401380a30946 0xae421b846f0a1e)) (q (w 0x13cc2ec84850ad2 0x1a0c26d851d020a 0x2404455887b0d36 0x8440f5894706c2) (w 0x4171820f03f2 0xae634a8aae8003 0xc9a171c2e90171 0xe1c50b461194ea))) (q (q (w 0x1b26271800c8d83 0x2ca365c7551061 0x2340dc46d18546 0xba405080b88e1b) (w 0x1c8e1fa8a268e23 0x1c9e08289b5064d 0xcaa000c00111b1 0xc92395ca670cde)) (q (w 0x198c3768611002e 0xb6c0e240178cba 0x10bc30685e0838b 0xf6c19d42db8cf2) (w 0x121c21b4325822a 0x1cbe30d85ea8e5b 0x1a541ec82670671 0x2a0c134833c8673))))) (q (q (q (q (w 0x1cc63c387830e1e 0x125e24b84930bd5 0x16fa399c8410c35 0xf6c19b47378b1a) (w 0x1a543984741822a 0x190432388568e63 0x18f44ab86a68c83 0x1d162de88ff1032)) (q (w 0x66a3a7c3990db9 0x149435d475d819a 0x205442e47638d36 0x16fa3b3c5bd0ecb) (w 0x2523b5c20f097e 0x8605c80bb0042 0x1db612d810b068d 0x12c4025c04b0159))) (q (q (w 0x1dee34084f28ef3 0x1bba196c6870659 0x1a74491478b8b8a 0x15bc277478d8a5a) (w 0x295c2d98a6c8f1f 0x24923c8ca250766 0x140a3c9c523026e 0x1d123cac5bd0fe6)) (q (w 0x1eb633b8559074a 0x5fa3d7c26d068d 0x2840ef47b180ee 0x1af630386bc8f67) (w 0x1ed609e89610a29 0x144c3dcc4ab08a1 0x1f2e01882568f77 0x1f360bc804502fd)))) (q (q (q (w 0x1f3e47f86470f29 0x13d23e9c9c104ad 0x283447647e189ba 0x1fce34c86b88fd3) (w 0xd062fd83410bf9 0x17ee0ff858b0b7d 0x203607a807702e9 0x1c22407c4db0a29)) (q (w 0x1c26181869d14a2 0x9d2419c4b50c5d 0x96c1a3483780a2 0x20ee31384229073) (w 0x20f6088811b0e25 0x210e3f284671312 0x2da3fbc7f70bdd 0xb3616682571466))) (q (q (w 0x1f2a426c42d09d9 0x146c4a0485b9382 0x23d44af89f89107 0x22ce2b786f0914b) (w 0x6ca47dc14b101d 0x1e520e8c1d103ae 0x75e2a7858509a6 0x1e561ce8ad50821)) (q (w 0x214a47fc11d0a09 0xbc278491791f2 0x2496340802f89da 0x61a496c2050b81) (w 0x61e1918327060e 0x24524b0c0df02bd 0x133c2e649158a52 0x265e17480b292f7)))))))) (q (q (q (q (q (q (q (w 0x6524dbc36902f1 0x14520cac22b043e 0xf1437849bb8d3e 0x271e10f8178938b) (w 0x18d24e7c3c50ddd 0x1a1452949f58512 0x27e6390882893ef 0x27ee28984ab0a29)) (q (w 0x283634d851d0a25 0x285e28a84ab0b49 0x2b0a513c361064d 0x1dd41424a3385ee) (w 0x19fc2938a529483 0x13c424284f29497 0x92e12584f094a3 0x29b629586810d75))) (q (q (w 0x10a253ac2e1081d 0x181c35b4a8387a6 0x8cc2e64a878d32 0x143c02985129517) (w 0x112e225851080a7 0x1a6c26d851d00a5 0x1460288514951b 0x2a3e25a85830b8d)) (q (w 0x289a548c613086d 0x19ec18a4a278d06 0x245c3554a9385ee 0x1a4432486370676) (w 0x1a1407c89da952b 0x2a7e26d851f13b7 0xcb2553c3eb0841 0x199c377432d86be)))) (q (q (q (w 0x2ab617b83149557 0x3ac18384e301a5 0x1a4435640eb8262 0x13b433386ea955f) (w 0x120e342847f0906 0x2f2558c2390b9d 0x1ae255cc4cd011a 0x16f255dc68306c2)) (q (w 0x147c4a04abd8b16 0x96c141494181fe 0x2b0e2708512957f 0xd424fac9f508b5) (w 0xafc30d4ac58d46 0x2b8633f86b895bf 0x2b8e2b7868509d9 0x2b9607f86890651))) (q (q (w 0x1a8c02380490f69 0x11ae23585a48f6b 0x2b924cfc69d133d 0x1a8c4f1485b90b6) (w 0x2b9e34784fe93c7 0x2b82575c0ff15f5 0xaac1294ae18c0e 0x2bce1cc840c95df)) (q (w 0x1b2257cc9090679 0x1a7c2888513089a 0x15d404681b28d93 0x2c0e35083489603) (w 0x2c1623d853108cd 0x1c5248dc5271235 0x66238ac4df01e6 0x19dc3564b0d8702))))) (q (q (q (q (w 0x2c46484833a961f 0x2582589c6fd0b79 0x204418a496183da 0x252609989489023) (w 0x13ca0f0cb0d03c1 0x1984329852b01da 0x12fc0fe85be961b 0x2ade0948ab6962b)) (q (w 0xf4258bc7870e1e 0x141258cc28f0526 0x1ea447a833d007e 0x2c6e094885f10a6) (w 0x2c760af84330d59 0xd5c34e86830d75 0x1cc21f89d0963f 0x2c8e21981649643))) (q (q (w 0x15a592c1f10819 0x1b40b24b278872 0x2cae3da817c9653 0x2cb6343856f1281) (w 0x140a597c66f0651 0x1dfc3c24b318c72 0x1a0c1b187628eff 0x19cc34886aa8ec7)) (q (w 0x2cce25f85c08f0b 0x592553c21f154d 0x7e455e4b358402 0x2ce637b86aa966f) (w 0x1e324aac38712a9 0x199c27a478d86ba 0x27ae06a89ea9677 0x294a59ec6fd0d55)))) (q (q (q (w 0x1a14294856f1556 0x2cfe25285d09557 0x188a5a0c3651245 0x129e3158633094e) (w 0x18ca49ec93d0625 0x173a319c6130992 0x146c5294b43899e 0x13ba529c4db0d0a)) (q (w 0x2d1e0dc8b4595a2 0x1de24c6c3591319 0x1a042ec41db83b6 0x1c261ab87088bb3) (w 0x25023bcc4db1419 0x1a641a049418d12 0x1c8e35087228683 0x120a506c675155d))) (q (q (w 0x1a8c47d44838902 0x2c061188b0091f7 0x213a3f7c5670fdd 0x19f4400484f8d2e) (w 0x1ffe0f887fe9003 0x71224dc6890935 0x1a5c47f41c583f6 0x2cf63478b3c91ff)) (q (w 0x218251ec3531479 0x82c29d48618d22 0x1c9e34487268a77 0x5a320c6390c81) (w 0x1a1c53f40178ca6 0x229634988a494ff 0x219a58dc6971635 0x1a4447548678cee)))))) (q (q (q (q (q (w 0x1fc633e87f091d7 0x1362534c67314d1 0x19e44d844d98d0e 0x25e14c80969363) (w 0x12720e5c6d70395 0x1bdc3d6449d88d2 0x1eb634b8af88daf 0x180a3a2c6730e89)) (q (w 0x126a2ffc5ff0cbe 0x19dc430449b89be 0x197e3488a688c07 0x25a430c4731361) (w 0x1bdc3a240978cf2 0x26c6124893e8e8b 0x2bc24c5c5d51315 0x2ad2534c3910746))) (q (q (w 0x1f2c27a4ab581ba 0x1bc433382ad15f3 0x4141e58945053a 0x1f6214ec6850afa) (w 0x1cfc46143cb80e6 0x19dc4288b0e8e7f 0x3041b9879e8fb3 0xc5c18982b706e2)) (q (w 0x1c844bf833d04fe 0x1a5417b87a90efa 0xa6c189437184c6 0x1df4390837104fe) (w 0x9fa1b8c26305ee 0x1a5426b82c10b26 0x1c3a26bc33304c6 0xcf400d83730182)))) (q (q (q (w 0x208c47c83170bca 0x19f43ba8773129e 0x92434a85d505ee 0x4418b437384c6) (w 0xdc617b872106e2 0xdc441484550bc9 0x98c2f782810cfa 0xc5a22ac5d50d2a)) (q (w 0x17c1404593849e 0x18741a0485184ca 0x24ce1ab8932928b 0x1984331885b1299) (w 0x14ac1b180ff0d76 0x15e42b3846e90b7 0x23e447a87ac9693 0x269e30c89a68f5b))) (q (q (w 0x10fc26a81110a09 0x27e42f24b4b8d26 0x17b25a6c67d062e 0xaee15d82b712fa) (w 0x17aa2f6ca510d61 0x5822f5c5d5087e 0xf24378497d823a 0x4c400643c98c2a)) (q (w 0x1d942e04b4f8276 0x202c2c84b518d4e 0x10fc282480b8e72 0x14dc19e4b538d26) (w 0x2d5e34b8b55949a 0x2d6609082ff0679 0x2b9207dc0fb0f61 0x1ec607f86890fa6))))) (q (q (q (q (w 0x1f4e294823902fd 0x23625adc4bf16a1 0x232a5aec8b50b16 0x1a444624b5f8d22) (w 0xa2c3534b618d1e 0x232434b88d68517 0x82444c48d796c2 0x7f443a4b6190ee)) (q (w 0x172a5b0cb6103e6 0x15d42e64b3f967e 0x146c5714b638992 0x2d9e41187f096cb) (w 0x144602280490a21 0x163e08b858f0a05 0x131626584c508dd 0x132e32b866b09e9))) (q (q (w 0x2da608b81f702c5 0x11ce2df84730b79 0x223a5b5c4b71261 0x1692447c51d0a56) (w 0x14844914b6d8a82 0x2dc634c88e296df 0x103420883d50109 0x14ce105853296e7)) (q (w 0x18d25bac249062d 0x19a44b24b778dfa 0x2de634688e292cb 0x2dee15882af0371) (w 0x6622f0c9b90bc1 0x278a068c0d10a8e 0xa4c1e749b9827a 0x16143f243cf851e)))) (q (q (q (w 0x47419d49e38b12 0x18125bec2f70d2e 0x924142427184e2 0x61c337894c96ff) (w 0x1a2407f87cd064e 0x1f2e3e584f2929b 0x2a6e3568a9b0505 0x2e060be80cb02fd)) (q (w 0x58a5c1c26312fd 0x98c1414b8583ea 0xd2441b834a970f 0x2e2607e87d2906f) (w 0x2dfa5c5c4390bfd 0x3543014b8d80e2 0x2e460908502971f 0x2e4e09880ed02f5))) (q (q (w 0x1ec259cc6731671 0x17323d8c30306aa 0x297c5bb4b958ae2 0x47455188fe94bf) (w 0x214c47a885f0f52 0x2d9626d8b649547 0x15bc34284db005d 0x28c651884f496ef)) (q (w 0x29f25cbc3d91261 0xb7a5ccc2f905f6 0x1fa216fc21100e6 0x4a443447e9887e) (w 0x8442074869888a 0x2e76093871a9737 0x9d4139805511f5 0x14602a805084e7))))))) (q (q (q (q (q (q (w 0x1fa647a895f0fd1 0x104202ac05508a1 0x1d4c4cd48fb861e 0x3e40bc4b9f8f3a) (w 0x2e8e03a817c9743 0x2e96124867d0625 0x10444b6c96d0509 0x13e0278450974f)) (q (w 0x11725d4c54f0b71 0x36443942898512 0x2eb617c83129757 0x3a2534ca6915e2) (w 0xb7414240e98036 0x4fc4eb4245848a 0x17024ebc4df0616 0x11de25d845f08ee))) (q (q (w 0x2ebe3c182611339 0x2ec636383910db9 0x272a579c21115e5 0x9c27749cb8ab2) (w 0x15de2bb89c49767 0x18ba4a4c0751291 0x20fc0ba4bb5899e 0x2ede1708866907f)) (q (w 0x17025b5c54f16d5 0x213a5dcc5550976 0x2eee2c581271212 0x267225ec5550979) (w 0x9a44344bbd8252 0x218e431863484d3 0x102c4bf82770625 0x102e3e487a90e42)))) (q (q (q (w 0xa02434c4b91261 0xdc612485d506e2 0x29d24bfc22b1741 0x11142824ba18426) (w 0x9d2222c83d0e26 0x238a026c04d0596 0xad41354bbf8d42 0xa025e0c281050a)) (q (w 0x1b1c36e4bc3807e 0x2f1e3b88bc0978b 0x9361ca824d0621 0xa525e4c38d1789) (w 0xd2c1f4c3e907da 0x4400c82848697 0x88411b88769797 0x2f363b48bc090ef))) (q (q (w 0x18125e7c29f0509 0xd641a54bd18c3e 0x226c1e288c297a7 0x2f5e1ac817897ab) (w 0x1e0a5d6c3911759 0x9aa5ecc3d707ba 0x10ec21f84670ee2 0x2f6e1e284268ee3)) (q (w 0x2bee4608afb1195 0x229c465822b1319 0xd7c1914bdd912e 0x2bee57d88e697bf) (w 0xa025e1c0391785 0x2f0c282803b006a 0x2f865ee88d49787 0xc42577c02915dd))))) (q (q (q (q (w 0x116a5f1c2430742 0x17c25f2c44100c6 0x20c0d145f184c6 0x68e09c800c8107) (w 0xa0254bc121152d 0x2d64389801d002a 0x235411c832c802b 0x5d2196c89711be)) (q (w 0x225c4658b5d026a 0x4b6096800c97cf 0x221a5f4c2d504fd 0x224648c8891044e) (w 0x232c45383bd15ed 0x2fae0a283469233 0x288a5f6c3d90f0d 0x86443a4bef8c3e))) (q (q (w 0x2d0a357c6af0446 0xbdc58d4b438476 0x2fc61de88a69637 0x2fce42f87a91219) (w 0x118623084630b21 0x178a231c21f0ead 0x7840f345918baa 0x24a20f0c133014e)) (q (w 0xe6437247578ca6 0x2fd632483129253 0x2fde1c483950f0d 0x21d25facbf50dbd) (w 0x2ca5fcc215043a 0x45c4b04bfb8142 0x118c10a88aa97fb 0x22c0c8829497ff)))) (q (q (q (w 0x30061dc81b9036a 0x300e08b81ed1639 0x8b444e4c058d1e 0xfcc14a4c078472) (w 0x196c5164c0987ea 0x8b411b88749817 0x303e30585e2981b 0x322f0c60b0bc1)) (q (w 0x11ba09fc13f028a 0x130c2e64c118b3a 0x30244d482949827 0x10fc3ea84fe9353) (w 0x30562d984268fab 0xc0c4e0834b07f1 0x17f630f85fc87f3 0x23fa60bc2131665))) (q (q (w 0x4740af47f78fee 0x306605089b291ff 0x304a60dc4cf0ba1 0x18843174c138b3a) (w 0x1f562c187d4983b 0x3de07b89b50645 0xcea60fc99d13c5 0x83c442453f8a7e)) (q (w 0x2116422874c9843 0x4b2611c06f08b9 0x1104439412d8266 0x30964c2815e90e7) (w 0x2b2a5cbc3d5172d 0x30a619e8c27857a 0xd425ecc99d17b1 0x13242e84c2b87ea)))))) (q (q (q (q (q (w 0xcc6198840c985b 0x231a617c1f702bd 0x2c9a618c6930d2e 0x113c3024b2784b6) (w 0x2fb61ea8bec889f 0x19b418485fd0529 0x30ce3508c0906a2 0x1e36463878d11b5)) (q (w 0x30ba2e7c52d0b9d 0x257c22a4c2f822e 0x30de16282a6986b 0x30e613084410ff1) (w 0x30d20d2c4bf0349 0x178c41488210efa 0x26aa410c5d50492 0x83c5944c35841e))) (q (q (w 0xd841df80169877 0xd244d28836802f 0x20765f1881c906f 0x1c8418849a58e42) (w 0xc444aa87f0987b 0x14b62968b4092ab 0xfaa516ca2d0529 0x30fe37684230c2a)) (q (w 0x1fe0d4808100fd 0x1a841a8826f1459 0x28b601682588103 0xc4260ac3eb1829) (w 0xb844b64c41930a 0x2fa612d8be892db 0xa524a2c6651289 0x199436683410c3e)))) (q (q (q (w 0x18742374c438c2a 0x2066048080988b 0x1bc4623c6150529 0x1bbc33286cd0256) (w 0x27fe17489fe9893 0x224a625c61308dd 0x4ac14a478d8f1a 0x238a626c6650d9a)) (q (w 0x313e12488cb08aa 0x79a4cbc0a1132d 0xd7435d4c519812 0xe1c61e4c538d3a) (w 0x182c535831298ab 0x16742e34c57870e 0x1fb660487ec98b3 0x5f225cc4b90b7d))) (q (q (w 0x2fda62dc35d026a 0x17c0b14c5d8e1e 0x30ae1378c2a98bf 0xc4a0c5c53d0315) (w 0x1a84615453d8486 0x18e03182829857 0x113a141c1291871 0x30e605480a505a2)) (q (w 0x2dba554c02b1551 0x147c4dc4b6f8d36 0x2dde28d8b769373 0x2d625ffc19d17fd) (w 0x19dc5574b598d2e 0x2e4e28f8b92955f 0x2ab254bc697152d 0x1a840954aad8cee))))) (q (q (q (q (w 0x126614f84988257 0x164a2c7c4d30b1d 0x1a4c2f54c618cfa 0x216e340885a8bd7) (w 0x2e0a299c6fb0a65 0x1a542f84b838d2a 0x1d3e33d874e8be3 0x310a494c67b1251)) (q (w 0x1a4c3f44c438c0e 0x2a8e34b8aa28fd3 0x782134c69704d1 0xb2c61c41e18016) (w 0x28a63478a288597 0xaea42bc67310ad 0x37c602426784ce 0x115612484548577))) (q (q (w 0x11123b8c4410ee1 0x1a5c58b44458d26 0x121c4928436962f 0x149c3308c0589da) (w 0x280432e856f0dd6 0x1a3c59c4c398cfe 0x2bce37d8af29673 0x99a0f0c46d03c1)) (q (w 0x19f441042678d2a 0x2b8634c8ae09043 0x29524bec07312f9 0x1b346234a5583d6) (w 0xee4623c6ef0de2 0x2ca61068b2898c7 0x31964af870308a9 0x319e32e866906a1)))) (q (q (q (w 0x26a66048a3f1351 0x1d2a2f7c5370bdd 0xd643c847258e4a 0x1fdc32687f88f23) (w 0xf023fbc11d0d2e 0x5da1dbc687076e 0x4d441f43c180ee 0x29da41fc3550606)) (q (w 0x31a611c8a3f86be 0x158e2b185970b95 0xa52635c43302bd 0x1a1e3438977154a) (w 0x195e33286570ddd 0x1fc423b83890931 0x208c3ed881f0622 0x1d443aa82d7129e))) (q (q (w 0x9240b281890e9a 0x2a9610888c100e6 0x2a92636c4570b7d 0x246c4724aa58d9e) (w 0x2a943508c6f91be 0x11dc17c8498954b 0x1f6c40f83170fe2 0x1d5416b894f1046)) (w 0x5940c4874d0ea2 0x92433e80730422 0xfe3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,99512312578073),(1,7637744768021773295756),(2,220453289377796),(10,8296273140182754614099922039128070),(11,1139547611499864245),(15,130868728892618215167950853),(16,515044718053547161499015979150),(23,1098999269854691461),(30,1261038134381191175),(32,995374690807808016),(37,927837191354376335),(38,15436406927),(39,126457663250575),(40,9076770979996205637767),(41,9076798002144061571207),(42,126457663250599),(49,162730942447623),(63,47189460025184831154822283122685673489),(64,5071174386037333283627667467509910),(65,386605299501656585157741767432309592686596),(66,222105711362097),(67,180325276237849),(73,108313439240333),(75,14021128847863736311853),(76,105559626096665),(77,4464548950739721256992),(78,2515249074903823188992562502352900),(85,113260906021007),(87,65893578449967793822720146),(97,1139532212363051036),(100,129660319644891343849947155),(104,116010960257179),(116,2545884884747247853574),(117,968373436022988947),(123,6789217066326187810969),(125,65288783476248604302254213),(149,1044962122311065775),(150,87421443301508),(159,100615985488004),(166,4990022473165680938130737479221394),(167,963857191877664901),(168,7896021713497137275014),(171,162730942431257),(172,233649442439176),(192,8707800057628622971040),(193,1098999269787467924),(194,207261163356168),(195,73751743860435318383739014),(196,1771049578256566222856),(197,10404391531424638009371),(198,12986944728738600058897),(202,8043649699386536173714),(208,1603406269699162148),(209,824242854582960260),(210,180326417072145),(211,1603406269698834468),(225,12953460752),(226,11806492703663698731025),(227,1612355193964904486),(228,93696104699460626340372505),(229,1022576255735509609116017770533),(230,7121289989799294664863),(232,67405731727066671241920652),(235,316950433342788808128812285974),(237,122607224676495),(240,67103020661321796974485639),(290,162732083355656),(293,623995532539951399430811517076),(294,1387144422915153940),(307,13209264929289064030255),(308,13209409044479287418887),(312,609138438938087850119729102982),(313,1035946675980845223),(317,1477234009393643528),(318,105561774301281),(321,391858251249369095),(323,96718788498638895130607647),(324,207263311118344),(325,38690090871222504375484424),(326,220455974060076),(334,16980025501),(336,14757679017633627095070),(339,9335151500565008490670),(348,1612345298024710199),(349,36574286079809939870818329),(353,869295895300268177),(356,9076626847213997645974),(357,74357461319992923332534415),(358,283146668410168788599351691120461246242956),(365,195721459155021),(367,38689205188786497104691225),(369,7674633752568625479820),(384,14646976032994075500562),(392,1387141674136010772),(396,16712130646),(401,846777897163456660),(402,93696104744499372198453273),(406,9334867734199890608152),(408,316932297389292586809755336712),(409,196819964190775),(411,1396149973036613654),(412,11437445232199360462895),(415,9187442420738211446838),(416,9187550532977523703905),(417,11437512780696078565398),(418,153933775577110),(419,855785096552431766),(421,74356059178275094828253334),(423,9076653869361651949718),(440,1072164283802989793195147567142),(441,14943475151655724834869),(442,463909248217513992),(443,19042574141505591390339090),(445,180324604641285),(457,114852675792886372512522269),(467,4280108533249321762824),(468,9335043399330074755220),(469,106115154485405),(470,1333122118241779720),(472,106115557081245),(475,139100771778741),(476,139100905914525),(480,65287897906426778783719557),(484,139102986346669),(485,10201726985),(487,864795044384989340),(497,869299194304913553),(498,196819494232119),(500,106115691372716),(501,106115691282591),(508,74357940746170613403664532),(517,71947061712476749553207377256276992050),(537,3088665),(546,1012738319093439253095324467204),(547,999917878961684551),(549,8191327264457945694343),(551,609138438938087858917432672390),(554,1612451401232212021),(560,1576312652513779742),(561,869283249036443676),(562,1337586683192983560),(563,224306412503116),(565,1008928925903593630),(569,12987084341976450572320),(571,106397573766713804625018888),(577,139102718140621),(581,1098997070428274820),(587,13208400238163494838351),(588,4575283464424686755886),(589,14496997523),(590,623989487800123290906336002184),(591,1607802660835196936),(592,36574359997379078627966984),(595,1062977070844739758),(604,106390194929471083222663185),(606,106390195055573521922261009),(610,123709689569425),(613,124809335308436),(619,13208332657777583710244),(620,1139548157161939118),(631,120960776175764),(635,1139540462862532756),(640,1540282755446259734),(643,28412966809682178847457288),(648,999917878961578119),(651,93091568025196665124397081),(662,9335174032859279663257),(665,12987070831177568362525),(666,9002993011450378305684),(667,2941239),(669,37783433390982034291671069),(670,11363716799950764785709),(671,7221305377391943416378467497205782),(687,18740379517029239962648584),(689,9335065931624211546271),(693,1139531116677685405),(699,1139540463197888669),(703,139101979771037),(711,12618104421206980812825),(712,1603345246266908708),(713,11363716796102272516101),(725,18858639481),(729,12953534641),(731,16711999703),(743,9187491980683265704089),(748,136903963369620),(749,9261364504478491115668),(750,9076798001593969074199),(752,8744279162375870382088),(755,74357461274957479163379847),(757,196819964190807),(758,9002984000951715930260),(759,11474406295234796896294),(760,1612349146650951735),(761,1062976519612530855),(762,136904768413877),(763,316932297315451567319388700680),(764,10330415389651463372805),(765,106390194929467234999345183),(766,9076843046387410395302),(767,1071984270166769830),(769,4722911451413597298708),(776,9002857885867424759941),(792,162731277991944),(793,1139538264174731440),(794,25233981561),(800,4722929499349694701628),(808,126035018231867610875183154),(811,139103456428220),(815,4612230989720118878237),(835,1139531664151920812),(855,725166955476254736),(856,13691822245),(862,9187586568371612352696),(863,136904768684216),(864,1139548161053663293),(868,8523395679932774531204),(869,2941209),(872,52292129844532700460974216),(875,37783396411923843879534621),(888,139104060407996),(890,12618009843414641926169),(896,213856219611140),(897,3481897),(898,216055242866692),(899,218254735982601),(900,1121500773102297223),(901,124824616366432827151122451),(902,66498484090639526938181777),(903,222652312633348),(904,7674633752569565028492),(905,224851335888900),(906,99516138307731),(907,1032480683002443303965184925716),(908,194069171585041),(909,463922444504588310),(910,3514653),(911,1139516820879220900),(912,3547445),(913,8523224525002509770911),(914,10367601624420723245078),(915,828761849185288349),(917,9002961470857877291149),(918,15906414724),(919,906280311971649396575673303086),(920,51509674068472335329081600336944316420),(921,215511728767022),(922,216057927548972),(923,106390194929463386641268767),(924,216060075294796),(926,1918587496001439842308),(927,7932964725840985636894),(928,11437274089914821238809),(929,3318037),(930,37783396411923846497009696),(931,118209782145156),(932,238046415101974),(935,114852675792889672121196597),(937,3514649),(938,3547417),(939,1112492474403037332),(940,207260089524246),(941,3318043),(942,981886983952621719),(943,10268876852),(944,3547421),(945,136903627546777),(946,3088737),(947,13909421545661928276000),(949,12987084341976450146321),(950,855785096551391255),(952,27204041017110589860069415),(955,3449129),(956,136904097587350),(957,1121515068565520532),(958,3547433),(959,3320801288470640820242),(960,222657145061452),(961,217707194990636),(962,1693423837025083447),(963,222105241501740),(964,224854020571180),(965,76473782561664169179316385),(966,76473745605057998487994392),(967,1139534415279980692),(968,1139516820879048857),(969,9076811512392851906713),(970,7708107969703015840630590578991136),(972,10367606130769331109908),(975,2140029502323630850052),(976,66497856775239681491239059),(980,3547447),(981,126035018123768025208995866),(982,15237433991081509568534),(983,7010591510958125006983),(984,100617461899396),(985,57430433512784046031290513),(986,65289927187904617560219783),(988,126458804101254),(989,609136020532996765652402487430),(990,1121499673590669445),(996,3547457),(997,9002984000950038208660),(998,7969822190145161560199),(999,174245343444566197243692767159547836235798),(1000,66527702081572),(1001,8301904129062719357064),(1002,67401968339035567822503944),(1004,4464643523582647222292),(1005,3481929),(1006,3514697),(1008,1098999270055903380),(1009,3219821),(1010,217709342736460),(1011,3318097),(1012,1860043277261791270),(1013,1139511872942645421),(1014,8523224525002106986646),(1015,16980336856),(1016,38690201457083315099213844),(1017,1121530463204991160),(1019,31133049957879182753316889),(1020,26297162157928486757777430),(1022,316949224417054747597094649888),(1023,26296534901074886576562205),(1024,195720318058549),(1026,229252738285621),(1028,1134992872366907445),(1029,3542202753600092471326),(1030,55616491367525793297211525),(1031,1108004270018969750),(1032,6247269378149671555080554283057156),(1034,3514721),(1037,38689205310385337116393489),(1038,762606125262411078500037591046),(1040,59380540563509),(1041,3416421),(1042,3481957),(1045,2941225),(1047,3481959),(1049,130857722839121),(1050,11544076425),(1051,609136019684333936175444582578),(1052,855785096552300583),(1053,8744806135767129096376),(1054,1842020078028251140),(1055,73751227320062861508812948),(1057,6936876266711220201467943093215236),(1058,1265575274214080548),(1061,7969822190145161576581),(1062,1098999269854691397),(1063,11437373174605322534943),(1064,1333122116966621191),(1067,38690238463192243890782268),(1068,62870636653085369849487502),(1069,16711590041),(1072,14021128847863736574029),(1073,4722911454162846187552),(1074,316941969976562748141802356758),(1075,316949224416825057418223550493),(1076,240187571441019947888413081617),(1077,129359785628248726321930260),(1079,316949224417054747597228965920),(1081,27204041026120539034501124),(1083,1013398437112299536),(1089,1099002018902237332),(1095,136903760986136),(1096,869283245211238424),(1106,15237506057473788264470),(1113,139104060448956),(1115,1121498015665127448),(1117,6641553030194527731764),(1131,136353804632183),(1140,96718788228420168440872991),(1141,316949224343038084972145795101),(1142,1540287703718486098),(1143,6383316631413488566420),(1144,114852675792886372512530483),(1145,9002880402216092672153),(1146,3383639),(1147,1481735960290443286),(1148,3383607),(1149,792320313167186490822284804117),(1150,3416445),(1151,10330568524683647590420),(1152,864776896871931929),(1153,7220825050611112224953340615049252),(1154,544759509646406076895413289100),(1155,292182262238213470250569220113),(1156,1540282755446104086),(1157,11437512784544503603222),(1158,11437373172956055117855),(1159,1139546511787262172),(1160,65289115531152180200521864),(1161,1612353545167495238),(1162,1013430876531761305),(1163,3088695),(1164,9002880402214078562332),(1165,136905708339425),(1166,68010047062919197062496392),(1167,2596435651003860257737006890909728),(1168,7932955736791659724950),(1169,1139547611432943800),(1170,1121517267991543941),(1171,1787976885586771972),(1172,114852675792881974466060341),(1173,67101249760377172994998414),(1174,106390194929469983778119705),(1175,11363739315200122454036),(1176,3320765255823988736044),(1177,1121530462130856117),(1178,1098981675520925843),(1179,206716776947830),(1180,1139548159443738805),(1181,3088693),(1182,316949224417054744847845834788),(1183,4722911448664683872276),(1184,120960708944025),(1185,1603345243582128164),(1186,9261387048868262830177),(1187,16711868600),(1188,65287861030954679141539975),(1189,1139529467074683028),(1190,7969840217739689722009),(1191,3416373),(1192,1481701871268839432),(1193,1693423836756623413),(1194,107605762279583057193500692),(1195,3449209),(1196,3088705),(1197,138547123134529),(1198,68010047053911997807755400),(1199,3383655),(1200,10330415389101976133654),(1201,9335065933273479381197),(1202,139104060407987),(1203,7969862734086948462728),(1204,100615582834820),(1205,84122774044726),(1206,1445691216929890312),(1207,1008928926440472731),(1208,62870046267194771252543621),(1209,3449161),(1210,1121496924677243028),(1211,139100905971886),(1212,11363716799950899028004),(1213,1013431976714305681),(1214,1261055728110739476),(1215,7969862735736215904406),(1216,549703412597448901392638066830),(1217,609140250592629665003423842452),(1218,2531609),(1219,162731278073894),(1220,119998505701174801837768708),(1221,195719982514229),(1222,869295344135151769),(1223,1391629878721413128),(1224,16712007895),(1225,1135037963552030924),(1226,7674624745369370738828),(1227,6457081089159628685448),(1228,162731277991961),(1229,153933775577108),(1230,218254266122244),(1231,136904768413849),(1232,869299744127836317),(1233,869295894964723869),(1234,1072091135083756147224818647046),(1235,127555160891473),(1236,549700692145356836058130727057),(1237,1261025489527685137),(1238,180324605132825),(1239,9002857885867559002276),(1240,576527276448325652),(1241,106115557138606),(1242,103915996954781),(1243,5030572429837740316498609529077908),(1244,122060220588185),(1245,8523368657784919343254),(1246,100059920719903),(1247,90719910961286),(1248,9002839869819446468756),(1249,63475173286816934754680979),(1250,1139540462862344349),(1251,65289115531152180200521876),(1252,1121499673590669476),(1253,106390195055573523063087129),(1254,12987512200983682449440),(1255,9335178535359059861661),(1256,3579060201952221798408),(1257,10367592616121956859924),(1258,1261025489527668741),(1259,100615985537171),(1260,869298094524850321),(1261,1139529467074683033),(1262,66499000599473590939918484),(1263,7969822190145161576469),(1264,93696104744499372399837215),(1265,1783478785128718412),(1266,9298023808193998979227),(1267,11806492703664571154449),(1268,136905708339353),(1269,120960775135253),(1270,15101304860),(1271,1098997070764212372),(1272,1013431976714764495),(1273,113260906135695),(1274,576527277455081480),(1275,1139534415280095380),(1276,2924853),(1277,9076770979996205965462),(1278,8117540269467785805956),(1279,7674633752569565028488),(1280,136905708282040),(1281,1121531563521925304),(1282,136905574113464),(1283,74357239914028594649227462),(1284,9076811514592278274246),(1285,972895730301067411),(1286,25233924151),(1287,609136019352261012152581800070),(1288,8486452634595120824454),(1289,7121271975400449507485),(1290,2924825),(1291,4990027427041568971481623584555158),(1292,869298094524858527),(1293,1013431976446255264),(1294,8302007728900270194847),(1295,1013428677844263072),(1296,8302021240249377882269),(1297,71937838568131166416920721),(1298,869298094525046944),(1299,9187347846801680384148),(1300,38690090862203210962714646),(1301,7121289990349184565393),(1302,12080947349),(1303,1108009218291196054),(1304,881487060563700477833429925924),(1305,93696104730988573517668377),(1306,66497856896837421320347796),(1307,1022418282630906004),(1308,118210654806169),(1309,106115557138609),(1310,106115154485408),(1311,1139516820744831129),(1312,228701640097800),(1313,8523251547150365376687),(1314,963870386419851397),(1315,828762947891413055),(1316,66497856797758229383905413),(1317,1139547610023608468),(1318,196819494297638),(1319,8301904129064263057567),(1320,1098997070428741780),(1321,139103322169492),(1322,1013430876933709857),(1323,139101174472878),(1324,9002984000948427366533),(1325,9113664451097838952581),(1326,16643973207),(1327,38690090776618873446072352),(1328,316949224417054747597228867616),(1329,869295895300382880),(1330,11074117764),(1331,1351821),(1332,51177813426141151448497196557270286352),(1333,1391676063780454436),(1334,136905707946137),(1335,1098999269451530309),(1336,421990680249376323979755741746935156121621),(1337,7047444454062500708488),(1338,11806492703664705372177),(1339,1139516820946329760),(1340,8117414159882596360340),(1341,15385161086952794718244),(1342,3800290512154428325892),(1343,1139531664621764789),(1344,7674638256168252833801),(1345,869295894964731967),(1346,10330320812410021150725),(1347,136905574113496),(1348,106390194929469984516341791),(1349,8302034753246813757597),(1350,136904097587335),(1351,1013430876933709905),(1352,139104127328388),(1353,11363757332347545362452),(1354,4722920492148426465302),(1355,1396163717401862163),(1356,11437512784544503373843),(1357,4464643554368637157384),(1358,106115690315806),(1359,139102650605721),(1360,9002880406064719110308),(1361,13909236883231651323929),(1362,42041541457709624815618703594604404756),(1363,58337607600936672474423449),(1364,108313439338637),(1365,1139534413400580244),(1366,11363739317949035880468),(1367,206716306645045),(1368,8302034751047790502041),(1369,9003002018649632841885),(1370,1823973793681547270),(1371,11437512798288398925831),(1372,7563957791726800871560),(1373,1121531562716307637),(1374,106390194929469984247906335),(1375,162738928484360),(1376,983018087297291398896244957188),(1377,9076798003793396162710),(1378,7932955736241568268438),(1379,465513817670859332133254717580),(1380,31240428001224638872843214172353298568),(1381,2361467001749538963486),(1382,162730271342617),(1383,1098999269854691349),(1384,1613965),(1385,8117513251720191541405),(1386,114852675792886372512440365),(1387,7969961827575153287318),(1388,114852675792886372512530491),(1389,121509860966557),(1390,1396146124343336982),(1391,201218077605927),(1392,139104932913336),(1393,1139534415280095428),(1394,828761849185206425),(1395,12618117933655130783814),(1396,216058665517062),(1397,1139516820879220889),(1398,4575283472122610548785),(1399,12080947341),(1400,2361444477154332344336),(1401,96718677692073663508422681),(1402,1639378441399271473),(1403,9002880406064719110292),(1404,9003002015348547690644),(1405,869276100264902708),(1406,4464643554367563309078),(1407,153941627371545),(1408,8301958157414907936913),(1409,8523251547150365376678),(1410,1837528577726980174),(1411,93696104699460627078701094),(1412,114852675792886372512571451),(1413,138547123134561),(1414,1121532110055874707),(1415,206716307161141),(1416,846844682976075229385384714262),(1417,106389936675054052161626144),(1418,12987084341976450195473),(1419,6287762396230307239056984519098372),(1420,1135012671898681519),(1421,13909236889828251312135),(1422,36574359997379078627966996),(1423,136903694672053),(1424,463924093771833369),(1425,1697874653382606856),(1426,96718788228421268288036893),(1427,5534662808035803062311),(1428,1261043631469527057),(1429,534855083523314630902685024391),(1430,1139534415212748953),(1431,9002961468658854166676),(1432,12618104435501102194710),(1433,12987084341976315985937),(1434,10330307299411780313096),(1435,106390194929469984247898137),(1436,1693422187489009751),(1437,1130537661654139028),(1438,13872496542762679328833),(1439,1013430876934627488),(1440,9335174032858675683481),(1441,1013431976446140561),(1442,120960775782541),(1443,8117540273316546453652),(1444,16980353230),(1445,1540287703248216083),(1446,3615868112362147184660),(1447,118207768879236),(1448,316949224417054765191428440096),(1449,1540287703248683030),(1450,35667112099754152328216598),(1451,3800421122591674384406),(1452,1396163716931960851),(1453,316949224417054765191428046865),(1454,117658348167263),(1455,12214804599),(1456,711654512695975969),(1457,1013431975707672733),(1458,139103322169540),(1459,1878170376652365844),(1460,10330568530181138620424),(1461,309514329703929954547395837996),(1462,1008928926910234782),(1463,1139547610023649464),(1464,16712130662),(1465,122113314273781211216666656),(1466,1387172460461703188),(1467,139103322169477),(1468,15436030071),(1469,8744747577974843482260),(1470,11437373172956055117849),(1471,162731278073864),(1472,7969822190145161552008),(1473,1396172513494884405),(1474,10330316306611169271816),(1475,1333122118241878024),(1476,8301904129062719258757),(1477,1071984270166507591),(1478,162731278073873),(1479,5497706261242230267957),(1480,103367511432038389123571731),(1481,968375085223272584),(1482,1013431975908999325),(1483,27203708975713965157310508),(1484,3800267998004917886980),(1485,96718788372538105765691417),(1486,463922444504588319),(1487,169876694179860),(1488,11806492721257092988945),(1489,65288783381669163635449991),(1490,169328817643570),(1491,38688024574640084169785352),(1492,106390195055573523063595088),(1493,222852783928994738480156295172),(1494,11363757363134139375652),(1495,17531453733450005816164356),(1496,114852675792886373586264117),(1497,990910675210543237),(1498,1071986468787191953),(1499,316949224416825057417149784081),(1500,12987084357369814687776),(1501,103374594995273491332653087),(1502,14647106637931078631428),(1503,16577388646),(1504,89471357796394751366332422),(1505,103374078581015020780683271),(1506,114852675792886373586272315),(1507,123623585987484320389988358),(1508,114852675792886373586313275),(1509,162730942308357),(1510,118485651254122146397487110),(1511,1333125416105574408),(1512,9076838540037124907174),(1513,74356059173768746019004566),(1514,9334903781686459678748),(1515,65289115526649130328965268),(1516,19647369056666438735020036),(1517,9334921800490532733085),(1518,106106496188440),(1519,7121289988698641997972),(1520,35187996196888),(1521,1387137825308385300),(1522,180325745983495),(1523,4340891265478408124039741680566296),(1524,162739600547876),(1525,7010591510957521100935),(1526,1819489987813892140),(1527,69822218383805565361184913),(1528,106115557138460),(1529,13909236878833135034399),(1530,7708078259142072991503992664530980),(1531,1819489987679658030),(1532,725166961448943632),(1533,53199193144132843315757192),(1534,10330568523584068886553),(1535,725165861937610782),(1536,626464157218668824716580651153),(1537,299617157098777113398815694868),(1538,9187577557323328717010),(1539,1013398437112578076),(1540,105015642783903),(1541,75566903486297736943493277),(1542,1013398437112283152),(1543,1603411767257219108),(1544,1013432526336262303),(1545,1013430876330262687),(1546,7121289991447957995679),(1547,12987084341976316256273),(1548,7121294492297933758607),(1549,1013430876934242449),(1550,1062963875161702575),(1551,29319956398883712532529156),(1552,79171347030041),(1553,1477224662940459025),(1554,1391629878721429524),(1555,2361467001749404704798),(1556,51509978319474088833070657420919029782),(1557,8523220018653901873302),(1558,1013430876934611104),(1559,10330568530181138620436),(1560,126456051982423),(1561,70126220757663846895968406),(1562,1261061223655587857),(1563,9335151500565209907377),(1564,139104932864184),(1565,1261061223655571473),(1566,1950091627557322772),(1567,626473226745008739487162171551),(1568,1265544484197007380),(1569,9335183041708607463521),(1570,131407143452876),(1571,1139544860908814510),(1572,626472017819364788885370929335),(1573,139104127500494),(1574,76473819464163364680687788),(1575,1612451409756078133),(1576,67102135271650004401569934),(1577,1121530462130856089),(1578,1950162546057314324),(1579,71635828203898077213769764),(1580,8302025743848535875743),(1581,75263602088697212062343304),(1582,19647295310230786880356356),(1583,1261025489527685127),(1584,1387137825643855877),(1585,1139544860908699805),(1586,1914256897696260149),(1587,1130507972356915350),(1588,1139534413736353945),(1589,1697874653382623252),(1590,106390194929471082685792265),(1591,135255500456032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733394,get4 s2733394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9244a7882312a9 0x1fb41478c6292ab 0x80c458810b1146 0x1d344cd8c2f02c2) (w 0x1fc446e856f12aa 0x181c1b788bf00e6 0xfec34286cf154a 0xd9c5704aa5912e)) (q (w 0x2a961fd8aa51192 0xbec0888c25062d 0x270e26f89c2984b 0x252a5b3c94f16cd) (w 0x232a638c0f109be 0x1a1446a87f306b6 0xbe415a849898e7 0x207c18b863108ee))) (q (q (w 0x253c5b387030fb6 0x6243a687510eaa 0x92433e807302ca 0x2a943038c728933) (w 0x31d62be89c498e7 0x2f6a24cc6cf0931 0x220445183ef05e2 0x7e410782051162)) (q (w 0x225445f849903d6 0x2f6e01684ee8933 0x2324552849911a1 0x1d344cd449998e6) (w 0x266e2b788bf12aa 0x31de21382e5054d 0xb4a4cdc99b11b9 0x19b452b861f0596)))) (q (q (q (w 0x22c41f78351084e 0x42c08b825b05aa 0x1dd40b08631050a 0x92403989550e9a) (w 0x15bc35088bf09f2 0x31e61f68c76917f 0x23744cd81eb117d 0x225446488d10932)) (q (w 0x59224ccaa518e6 0x225603985ab8b56 0x255442a48bf8932 0x22e448086350afa) (w 0x9bc5f748dd8422 0x109c552ca571337 0xfbc367804105e2 0xb9c21340c38186))) (q (q (w 0x2a925f7c3c518c6 0x2fbc43a8c7705e2 0x30c45a868507de 0x83c0fc81eb11ba) (w 0x2f544ec40c3840a 0x230c1b588a910f2 0x7e410782050186 0x126435288bf0422)) (q (w 0x22fe1c480848187 0x1fb41dc86150de5 0x2a96039816091bb 0x2552061c0c3112d) (w 0x30c42a88df0ade 0x30e46084990c6a 0x126604481030371 0x31ce2ce80a303cd))))) (q (q (q (q (w 0x28c0f384a50175 0x109461b842a98f7 0xa3614682a0986f 0x1bba150c2c50529) (w 0xe6c3c342c59886 0xe843c3438b8716 0x10c44a1439b871e 0x10da127c24f18c2)) (q (w 0xbe418a494388fe 0x1e8607887a098fb 0xe5418882990821 0x2dd633e8b74872b) (w 0x25f463fc74d129e 0x30e46080c305ee 0x4a419e803f0a01 0x120c2374c818d2e))) (q (q (w 0x22442b18b3f0ba2 0x158e2b785a7110e 0x25ea061c0c3112d 0xb8414248878462) (w 0x25ee1378c629123 0x304c3368145089d 0x1a8410d87230fda 0x113e30f826f051e)) (q (w 0x21ca609c21110c5 0x21ce22f845d085e 0x320e03084410a0d 0x2f3261bc233186d) (w 0xfa463b4bcd8e0a 0xf140dc8b7b0126 0x113e1b7844e8127 0x320a5bdc11b18bd)))) (q (q (q (w 0x24c59d4c5f8236 0xf1411985770dde 0x90c58b40938afa 0x2c5e1e28c368aef) (w 0x15f421082e51801 0xa12210c223078a 0x10b42f048fb91f6 0x174c26586eb0872)) (q (w 0x132e33e8c4d0bfe 0x31d22f0c61f1715 0x19fc2be83c5058a 0x19fc2938a86858b) (w 0x15de17b85769717 0x36407083ff0626 0xf5417b87210cee 0x217c3d48b7d07b2))) (q (q (w 0x2c5e1b58b1687ff 0x318a600cbf716e5 0x113e342857d089e 0x232c08e83ff02c5) (w 0x23545b488b5089e 0x217c3aa88e509f2 0x24c58b43ff80e6 0x239452e895307fe)) (q (w 0x229c2be868501aa 0x24e46f80c301be 0x199c337872311b9 0x14bc0b1894b0216) (w 0x8442be868500e6 0x217c3aa88d506de 0x37c453868f12a6 0x30c06a80930b4e)))))) (q (q (q (q (q (w 0x8645f743ff89f2 0x229c2be83ff153a 0x1a1406180df0376 0x124c04e43ff865e) (w 0x58c2df84730072 0x7e437a858f166e 0x13e45ae88b5022e 0x2762a68b368073)) (q (w 0x38436783ff0071 0x217c3aa80930186 0x217440a885311ea 0x252a1ffc68f12a6) (w 0x13e458d84d10a5e 0x844600444f8b4e 0xdac442842111aa 0xaf4227870f186a))) (q (q (w 0xbdc5be833d07a6 0x35445388cb023a 0x30c06c80e101be 0x1d543d487c90126) (w 0xffc347895310be 0x1d5447a88150072 0x254c42f885310ba 0x30c07086cf0d1e)) (q (w 0x23ea01cc8e50126 0x17f2049c7c90efa 0x25ec147861f0996 0x1a64039860718c6) (w 0x19fc06f88a70afa 0xaf606180d50072 0xd9a1ffc749103d 0x229c15e8ae1058a)))) (q (q (q (w 0xe45c580df11be 0x2d201cc8c10186 0x30e21b802b004e 0x39215ec4d30a05) (w 0x2e42072c7010e76 0xe444b442189aa 0x25c425885c88073 0x10d401584c508de)) (q (w 0x14a427884dd09de 0x132e04f80b4889f 0x11ba2fec0d512a9 0x2cfc3f787018992) (w 0x14a42b7873b8ba2 0x10b41c388048e93 0x255406a878f1556 0x215401c85290ade))) (q (q (w 0x23764728a5d12a6 0x1b3430a8c2b0529 0x23ee37786f10cd2 0x20144a5c0d514dd) (w 0x13ba4b8c68512aa 0x27ac1884a6f81aa 0x185460a49eb900a 0x2c5e37786f10d9a)) (q (w 0x2c6e06d80e30e1d 0x237646088dd11bd 0x2a1a5c8c43715c5 0xe446e86850a56) (w 0xe6e58d839a91bb 0x1eba58dc2f71749 0x30723d7ca57082e 0x300652b86e9083e))))) (q (q (q (q (w 0x2c0978275068d 0x1b341848385032a 0x1e4417385b30832 0xd9446a419586b2) (w 0x208c2c84275912e 0x38c63043858c16 0x305613187ac8833 0xbdc131872502bd)) (q (w 0xe846134725823a 0x23e45568b7d067a 0x57c3a6874b129e 0x37c347811d05ee) (w 0x1c0c4178454983b 0x20cc2dd44558f4a 0xc523d2c54d0dd2 0x1d2c4a788f51662))) (q (q (w 0x81406f815f0e9a 0xc52417c2f7023a 0x23d428189090c72 0x20ce3a6874b129e) (w 0xb9c0ca8567054d 0x20cc0af41958d0a 0x207431c88ec854f 0x1d343a5894f11ea)) (q (w 0x81406f807302ca 0x2cc610f87909067 0x10c421d855110e5 0x12fc0d2845d0b76) (w 0x86458b4c3780e2 0x9c2626c6850afa 0x199425284a303c2 0x1854376862f0cba)))) (q (q (q (w 0x87c21383eb07e2 0x2aba0f0c61d1662 0x49c60a427197e6 0x1e94310846e87e3) (w 0x2b3a5f9c5670af2 0x2424281831509a2 0x20745088ace982b 0x305408581250f5e)) (q (w 0x225c3c8835917e6 0x16cc15981f30576 0xf141d98a57114e 0x217c3908685070e) (w 0x232c42e881511ea 0x19dc356885307e2 0x13e45ae88b511c6 0x1bc42a6818c824b))) (q (q (w 0x108c44283e90c2a 0x1e441ac8195046a 0x19dc0f982bb112e 0x65645a84f916ba) (w 0x182c60a830f0b21 0x271408b81f9163a 0x6544538be10afa 0x20541f888cb024a)) (q (w 0x2174390882311ea 0x1ab442f885510a6 0x19dc1fd868511c6 0x49645a84f916ba) (w 0xc442168bf314dd 0x9244028721102a 0x1ab442f885510ba 0x295c45385b303e6))))))) (q (q (q (q (q (q (w 0x19dc1c383c50766 0xaee45a84f916ba 0x178c229864b15cd 0x18bc30582491002) (w 0x15e42b38c450cee 0xc3e2a685bb096a 0x16ec18784bf0385 0x17f4278430f8a9a)) (q (w 0x178e34286ef0cce 0x15f418781f3114d 0x23d440a85e30bfb 0x2154429885d1046) (w 0x22d409282bb0d5a 0x49633b84f916ba 0xaee06f811b1039 0x225c5988b1b1195))) (q (q (w 0x1a1460a82bb0f5f 0xf1445383870cee 0x1c8452b82b3024a 0x207642988f510be) (w 0x188444284c70c5d 0x1ba45f9846f0412 0x295c40e85670af2 0xecc2d983c5114e)) (q (w 0x2c7240ec85d102a 0x217c39080df0576 0x1ebc15dc6770d5a 0x217c390881d0b62) (w 0xe1c09286770d5a 0x295c15983c5114e 0x2a741f188848f5f 0x37c60e8c3b103b)))) (q (q (q (w 0x1fa2508c1bb07f6 0x29be59888cb04c6 0x225c567c2051421 0x217c429875514de) (w 0x29be33b88e30d5a 0x82444b81c303c1 0x15e4187846f040a 0x178c47a88150ace)) (q (w 0x2154429885d1046 0x19dc3428a6f0d5a 0x4943d78c4d114e 0xcf427e81c6861f) (w 0x2cc446582f704c6 0x1d544af8a11112e 0x1ab442f88530f52 0x70a27ec67711c6))) (q (q (w 0x11bc0f082d5171a 0x159c2bc889703c3 0x1d543be85e31422 0x13f4356885f10aa) (w 0x3134453830f0b62 0x239433b81250f5e 0x2392092ca5d0d0a 0x496092827d84fa)) (q (w 0xc3e06f82050e49 0x6543f484171071 0x1e441ac8be102d2 0xfc446583fb02a6) (w 0x13e45ae88e3116a 0x318c1178c7882d3 0x229c442857d078a 0x225c08b8bfd186a))))) (q (q (q (q (w 0xfc440a88cb02d2 0x217c429885d0eaa 0x238c33b86850d5a 0x297445a84f916ba) (w 0x186c00a884882d3 0xb042d7858908b2 0x17c45c182690fd2 0x2cc4465843f04c6)) (q (w 0xaea00ac95f11ea 0x295c45382b3040a 0x229a0cac387078a 0x225c0ca8c4d159e) (w 0x1d543be87dd002a 0x217c429885d0f52 0x49447181690d5a 0x2f4a00ac67714ba))) (q (q (w 0x25c4465810b0cc2 0x1e9417a82f71212 0x16cc30f81f3174a 0xf0c1d98a57114e) (w 0x13e45ae8387078a 0x2d742fe4169916a 0x2002134c8b509f2 0x182c3338b671296)) (q (w 0x5a413486f10dde 0x1c8441188f5102a 0x217c42a885310ba 0x13e42978685161e) (w 0x5452e81250b4e 0x5a61c38ba4824b 0x2c5c2b3857903c1 0x1df43908169189a)))) (q (q (q (w 0x232c58782f710be 0x5a6342821f1662 0x229c3568433159d 0x5a444b8195189a) (w 0x297433b8015024a 0x13443258a30802b 0x77c4b781e6824b 0x23920b4c0a118f6)) (q (w 0x1fa43cb4015802a 0x78617b8263174a 0x2f4200ac01504f9 0xf2432b86870cba) (w 0x109a134c3bf1272 0x70c4428897046a 0x16ec22b8c3702c6 0xcec13483d30a9a))) (q (q (w 0x2424210825b0872 0x1eb43ee88150a02 0x21743d4875511ea 0x1a3c506885f10a6) (w 0x230414e88a7077e 0x7cc0938b9d11c6 0x9a6460829d114e 0x225c08b86751639)) (q (w 0x232c57d8aeb01aa 0xa7445381f304d2 0x1b3c4608b5d116a 0xaee347801509f2) (w 0x214c3d488f51621 0xb0634786ad10be 0x28fa15dc2bb04f9 0x8141a243f1843e)))))) (q (q (q (q (q (w 0x1d541f88897023a 0xa744538a0d10be 0x1fac12b43f19182 0x1c7c0e681070867) (w 0xfc44658afb06a6 0x5436788c1077e 0x2eea00ac27d0576 0x10ca13ec8f911ea)) (q (w 0x1c7c18181cd0c22 0x23920e6c3bf06a6 0x14ac5a04015802a 0x10ce3cb8ba48577) (w 0x18ba22bc0090e59 0x226a22cc615054a 0x224a27ec8c3072e 0x1e622b3c8a1105e))) (q (q (w 0xa9e153815f0c86 0x16c63a588f50de9 0x98c08e87ad0865 0x2e7c188443385ee) (w 0x1a1460286ea8b77 0x17c641d86ec8bc7 0x13e45ae81e116e1 0x21e425a871883c3)) (q (w 0x188411a8c010f4a 0x295c0f9843f0852 0x11bc5ea88c70b66 0xe1c1d981e11152) (w 0x19741b283fb0be2 0x1e8a2fec4f916ba 0x19f412486ed070a 0x2dc40f083871706)))) (q (q (q (w 0x1d8403f41e18cba 0x1dec43c881f01aa 0xb3c21b84c70f4a 0x295c52d81810566) (w 0xe1c3748417082a 0x1fbc23784910a9a 0xd9432e85e30af2 0x1a14629889b03e6)) (q (w 0x14ac15d866113b6 0x20540c6887880ff 0x16442158827046a 0x1fc376860b0c4e) (w 0x226c33e824903e6 0xf4c0f088a9118e 0x2a1c27c8b5d0bfa 0x1fbc35f868518a6))) (q (q (w 0x178c2bc854d13b6 0xd9415d865d0cc2 0x11545c1407f8a56 0x1bb4313842a8303) (w 0x295c05281de831b 0x664096800d07d6 0x2c340c683c30766 0x1fc10f8a5b086e)) (q (w 0x1fbc4ed85e30af2 0xaec35f865d0cc2 0x1fe342852b06ca 0xf142b38433112d) (w 0x63627c8b5d070e 0x1bb4305882116e1 0x1a2c32e8685031a 0x37c153418d8d32))))) (q (q (q (q (w 0x25820ccc38717aa 0x182c44d8591142a 0x66437786ed0afa 0x45c0fc867d0492) (w 0x634454888b118e 0x1a1432e869d0d32 0x63627c8b5d07f6 0x66634b830f114d)) (q (w 0x78606f8c7f12c1 0xa9e08e82f7114e 0x37c1028c7f02c5 0xa9c44c82bb80e6) (w 0xa9e44b811d05ee 0x2714305882111c5 0xa9e153857d058a 0x1d2c0f088f51211))) (q (q (w 0x229c45a8bfd022e 0x225c27c8b5d03c3 0xfa41ad8836859f 0x22a21c2c88b061f) (w 0xe1418788c71642 0x271437786150cd2 0xb3c2be82c5078a 0x1fc342818d054e)) (q (w 0x209430581a0831b 0x187c3cd862b0682 0xe1c52b841b0626 0x6863038ae10cfa) (w 0x2112153c2bb1141 0x1041a08c350ba6 0xfac5a483e30c3a 0x182c62186150dde)))) (q (q (q (w 0x10634286070d9e 0x1bc437689451691 0x92415d81a10082 0xa9c34286070cfa) (w 0xbdc44b811d0332 0x8641e28b168083 0x1a1402081998afa 0x68634e88ca8083)) (q (w 0x81406f83870b75 0x17c43348836854f 0x232c1ad83ef0d72 0x1a1412485e9054e) (w 0x10444b81a1114e 0xa9e15a8af08343 0x232c1ad8ae111c5 0x1a140cc80410342))) (q (q (w 0x2304020c07f031a 0x1b045d2418d802a 0x2e920ccc2f71042 0x1ea43908b830802) (w 0x2bd44c341a185ee 0x210442387e306e6 0xf9426b84790c36 0x20a4418898b0666)) (q (w 0x98c17b88d50342 0x1b3c0d0c8210492 0x1a142958c531196 0x14ac54388e3002a) (w 0xb160c680150d0a 0xd9c57081a111c5 0x63400a86cf065e 0x2c8444b41a1858a)))))))) (q (q (q (q (q (q (q (w 0xb5c0c442cf916a 0x9241cb80df1066 0x84421f85070236 0x315c377430f80e6) (w 0xd4463382f512ca 0x20ac31843338cfa 0xfd41994341949a 0x42c453857d18c6)) (q (w 0x9243428507061e 0x96c21f82110baa 0x2bb2187c0730682 0xa144c58591085e) (w 0x1f7c3eb877d1046 0x16bc2c48585010e 0x225c21f8073061e 0x92433e86cf11aa))) (q (q (w 0x232c00a869d059e 0xdce0c682c50342 0x15f4631897b0bc1 0x2d7445a81e113a2) (w 0x5920f0c68509f2 0xe5c06f83859882 0x25c43a681628767 0x30cc1c3866b0216)) (q (w 0x25ec624828f0256 0xecc453857d18c6 0x225c108807303c2 0x181c124868511aa) (w 0x232c34e837311c6 0x63400a82c50342 0x15f44e7412b9182 0x1acc2f1418d8d0a)))) (q (q (q (w 0x11720d0c65d0cc2 0x192c2f741e192a2 0x225a162c7f9067a 0x16bc0f0437390b6) (w 0x10fc039871b07cb 0x10140ac4401823a 0x5660b1855f0ea2 0x10163fb864f0589)) (q (w 0xa7445382050801 0x2d2432b44018256 0x180430e861f12ee 0xf9428044158bfe) (w 0x96c47a84150872 0x1cc0b181590e96 0x2dc43038abb11aa 0x5408e840111c6))) (q (q (w 0x4ac14e88a7040a 0xf961f2850682b3 0xd3c27583c91811 0xb3c1f2810b1306) (w 0x24cc14e88a7040a 0x181c471843f06ae 0x1a74039812b0bea 0x1a1400a81591196)) (q (w 0x54095885b06e6 0xd8400b86ba802b 0x1894166823e8257 0x1bb461f84d90c2a) (w 0x289c191866914ce 0x2aec2d984eb0846 0x29dc00b83b714fe 0xd84095885b053a))))) (q (q (q (q (w 0x5e46a8685077e 0x20020acc2390e91 0x182c27a823f885a 0x1bbc37882cd8cce) (w 0x193460786ea8647 0x1a144b88ba50cce 0xd3e12488230ade 0xe1c45982cd0ddd)) (q (w 0x1a144aa80d5069e 0x1c84166c8230ade 0x1ab41a7c85f10aa 0x15bc20e873a876f) (w 0x17ac4d3808687cb 0x10564fc83108803 0xeda20dc01511bd 0x106c1dbc6750d1e))) (q (q (w 0x253c166441d9182 0x107447242cd8cfa 0x108e0398b68883b 0x95a215c2631499) (w 0xc0c38f83530c22 0x2c5c45a4257877e 0x1cc0b181eb03da 0x474356885f0eaa)) (q (w 0x229c46588970cea 0x1a141e48257053a 0x2be41d44433877e 0xea649c86670d0a) (w 0x15bc52e8c690865 0x10ce472841b083a 0x1efc41488f90a7d 0x49c1ed84090f92)))) (q (q (q (w 0x221445a867505c2 0x10b41c3860b11aa 0x13dc0f582370442 0x14a43a4878f1556) (w 0x225c347856f01fe 0x10cc20d841d08ab 0x1ec40188ae489af 0x1e3c33788cb06aa)) (q (w 0x15bc07f8529122a 0x107426b889709b3 0x1d6450644d78836 0x47446a88a70406) (w 0x30ac471453f853a 0x58c21f88b50216 0x10b403989ad16d2 0x157e2b7868509ea))) (q (q (w 0x312c054859d03d1 0x42c08b88b51812 0x137406886eb068a 0xa4c2b786850cce) (w 0x34457f855e81a3 0x217c42e87550fba 0x80c34386ad0606 0x19d446a88a71196)) (q (w 0x15bc1e4829d0a7e 0x106c26b80d18d1e 0x4920f4c433083a 0x7a447242938c72) (w 0x107652b8c4683d3 0x2ab2219c2011355 0x312c27b44d781be 0xbc5c8453f8fde)))))) (q (q (q (q (q (w 0x10122afc56f0d0a 0x159e1318405823a 0x1016131843f0809 0x4222bcc0df114d) (w 0x1a5c20245af8196 0x16ee05781b6880b 0x25f22e9c52b18a5 0x9241d945e193a6)) (q (w 0x1b9c33845e38406 0x1a4c2b345ef864e 0x1a741ad86ba8acf 0x49c17b8b568be3) (w 0x149c29685631112 0xb34416842a8ac7 0x158e13185631172 0x17f64498159119d))) (q (q (w 0x14b629685f11115 0x14b444685d31185 0x2352296c5270d0a 0x17f42b185ff86c2) (w 0x30e42938685150e 0x30e42b781a10a5a 0x184c333855e8a5b 0xf942b1c8b30dde)) (q (w 0x26b21f2c56f0d0a 0x10fc5a5885115d2 0x1dd43eb87f510e2 0x2a1c16686ff119e) (w 0x1a9400a86850d9e 0x9240f4841b0a4e 0x149c61c83e51172 0x560f4841b0a5a)))) (q (q (q (w 0x1bbc396866715c5 0xc7618e81071166 0x106c61c85ff0029 0x2084460401583d2) (w 0x228417087fe8bfb 0x17f445e88af10fe 0x8b40b884f70c16 0xd9c3a48221046e)) (q (w 0xfec61c856f065e 0xd9e3428527150e 0x26f417087c10811 0x13f44548879059a) (w 0x7ac1108237045a 0xfec34287490ba6 0x10b4412898a8813 0x225a2fec4ed0f36))) (q (q (w 0x30e41b388b70812 0x17fe00a81e90836 0xc4c1228b990501 0x20a405b87210796) (w 0x9c01583870962 0x1bbc2e38591001e 0x130c30586270e5a 0x14fc27b878f0cce)) (q (w 0x15bc0d086b71496 0x92433e85270d0a 0xf2e61c82cd0eea 0x20a43338c550f15) (w 0x16442af85c70ba2 0x1a1430586130c4a 0x1646124867d0ade 0xe1c33385fd0621))))) (q (q (q (q (w 0x3542c888b30dd6 0x68435b82490796 0x149c61c81530ade 0x306c43f43cb8d0a) (w 0xa1445782e10436 0x1d343ba88a116d2 0x1cc12482cd0bc6 0x149c543856f0796)) (q (w 0x1f542e343cb8d0a 0x1e3c26884c3085a 0x149c2b78a4b0a7e 0xf2c46045918d26) (w 0x7a420d80150bfe 0x17fe2618c588bfb 0x8f401384b1016d 0x189c3968aa90b8e))) (q (q (w 0x1e3c2618b3f0bfe 0x9e2b7853f09ee 0xc762b786850639 0xc74013c3c9004d) (w 0xfec2fe829d10b6 0x15bc0d086b7002a 0x106c29386851872 0x1c840cc401583d2)) (q (w 0x2d4a0ccc42b1062 0xf2434341e98c9e 0x1df413183708837 0x2145e1870e86e3) (w 0x193c17c82fb0036 0x9245d288050622 0xdc442f44f78d1e 0x1aac29fc85312be)))) (q (q (q (w 0x229a2fec68f0cee 0xe6c09285ff8afa 0x9c409383e11452 0x35433b80150d0a) (w 0x9244d88ba5116a 0x1ea427c8b5d1902 0x2154411885f0e42 0x1a3c355885311ea)) (q (w 0x180633b801505ee 0x278a308c3c51899 0x267430ec5bd0976 0x36c071819f16a2) (w 0x313458b88a70a9a 0x1a1400a88d5043e 0x2adc1c386770d1e 0x238c01c89b1174a))) (q (q (w 0x1c843d4830d0c02 0x1aac42e881510be 0x19dc00a82f70d1e 0x38c46e88da81c7) (w 0x38e18680150bfa 0x2c543c882351109 0x232c45a82cf033f 0x13e45ae801511aa)) (q (w 0x19dc355885d102a 0x2b3a2fec0150d1e 0x31d444b88a7032a 0x1d5446a88cb1662) (w 0x1a3c33b86ab10be 0x9243e8860b002a 0x67c01c41958bfa 0x235447188cb116a))))))) (q (q (q (q (q (q (w 0xc3427c8b5d002a 0x19dc355885d102a 0x67e0ca80150d1e 0x238c4658b310071) (w 0x654186801511aa 0x38e07188df033e 0xe5c453857d0645 0x26c45d280d5070e)) (q (w 0x217c39082f70d0a 0x19dc35588551046 0x79a0cac0150d1e 0x11bc60481df0a8a) (w 0x131c17780b1099a 0x22d44428135043a 0x21c2fd8071112e 0x18a416a84b5050a))) (q (q (w 0x1f4430c860b0c56 0x232c124843f0bd6 0x214c4af885f0efa 0x1aac42e88150fba) (w 0x219a058c68f0cee 0x2154105839709ee 0x23d442f87210efa 0x1a3c33b86ab10a6)) (q (w 0x17a430480b0833f 0x1812058c0150d4a 0x17ec21c8453034e 0x13e45ae88b509fe) (w 0xe1c17a8ba4834f 0x4d447d8c2b0647 0x494631861f034e 0x229c07c857d12f6)))) (q (q (q (w 0x9240cf80390d42 0xc3434288e31196 0x2154411885f0e42 0x217440a885311ea) (w 0x5434786770d56 0x237c07181950162 0x2d7413488b48163 0x225a071c4f907e2)) (q (w 0x2bac1e488b5013a 0x38c4658257039a 0x2304353885d102a 0x1a3c342801511aa) (w 0xa3c1748020813b 0x2c433a809c8043 0xacc1c5409d91be 0x1e041e4868716e6))) (q (q (w 0x11cc25b854d0aa2 0x38e10585bf0b7a 0x170209ac38b16e5 0x103a0cac4bb0aae) (w 0x4d609a83d905ae 0x16242c281950f02 0x54453820b01c6 0x1f24460829d01c7)) (q (w 0x24dc42e881510be 0x22d20cfc0150d1e 0xf5c137861f1446 0x1ff42f5808511c6) (w 0xba41c5861b10c6 0xf2442086870566 0x154439c8781110a 0x16f425b84bf0a9a))))) (q (q (q (q (w 0x214c4af86750b7e 0x217440a820b032a 0x69e00a868f126e 0xb84471899b1109) (w 0x186c3fe85eb05aa 0x257c33a82b30716 0x736347893710a6 0x9a607f821d107d)) (q (w 0x22540b180dd1079 0x2214134889700e6 0x106c2a68b51097e 0x1e042338841039a) (w 0x2d742c485850e72 0x232c1058195034e 0x19d434284f9114e 0x217440a885f0eaa))) (q (q (w 0x5414e868f126e 0x2c404e819f1182 0x2c60388890813b 0x2af204ec09d11bd) (w 0xba414a40dd83fe 0x2b4c39581b8833f 0x7362d3809c834f 0x5d2134c35f1299)) (q (w 0x19c41e42e980ea 0xf5e0338a848717 0x82033c0670bf1 0x213422d40218142) (w 0xfc6476843f09a2 0x114e2c285511625 0x22d22a8c1eb0851 0x2ef22abc8a703e6)))) (q (q (q (w 0xafc39945fd8242 0xafe2f58a4d0e72 0x214a300c7650c69 0xd3c45d462184fa) (w 0xd3c44446258e92 0xd3e33a86a90c4a 0x225c0e680ff0659 0x2743478015069e)) (q (w 0xfec22a432d839a 0x26b21a7c15309b2 0xedc4604455887e 0x1d7c44b43b7813a) (w 0x189606f8b1c89b3 0xdea313c3971649 0x7b40b1437b80d2 0x54c1964639822e))) (q (q (w 0x2741a783b6865b 0xea4068432d865a 0xcb444b856f0792 0x232a1a7c3b7013a) (w 0x1a14068825712fa 0x225c04e856f0792 0xcb431a885f0eaa 0xd3c06a83b7002a)) (q (w 0x2ad44ea870e813b 0x95e06080e481a3 0x237c460807f11a9 0x239203fc09d11ca) (w 0x6645b8432d813a 0x27a4460865d0d0a 0x267c465434f865a 0x232a1a7c34f065a)))))) (q (q (q (q (q (w 0x4d21d4c52b18a6 0x229c3e4870f0416 0xd044ed883100d6 0x199c09481210856) (w 0x10fc1318199058a 0x238c17b8685002a 0x314c61888c111be 0xd3c30486850a56)) (q (w 0x14ac62988cb00fe 0x1fe1a786090d0a 0x1fc4718405112d 0xcb402088d48333) (w 0xb3a020c8c111be 0x42c0f042c5861e 0xfd43f283330976 0x229c2ff8c63133a))) (q (q (w 0xb142c4858516ba 0x364070825b04ca 0x9243f885e30682 0x5427c86cf0baa) (w 0x1cc108843f0d0a 0x225c19688cb0d3a 0x1fc02088df11c6 0x2342020c8c10332)) (q (w 0x290203fc09d0a5a 0x92416682e100e2 0xd9c20441999102 0x1d2411b807f0332) (w 0x10444b809d02b2 0x20b4173840080ff 0x2344166841d0fae 0x15bc04e86850c12)))) (q (q (q (w 0x29541f84159887e 0x1d343eb87f502ca 0x149c2c882cd01aa 0xb16039856f0d0a) (w 0x22c416a86191445 0x108c14285eb18c6 0x1dd441688a304b6 0x178c1a081990e9a)) (q (w 0x23240ac8249059a 0x1a140398405058a 0x1fc020856f013a 0xd9c1e5878c80ff) (w 0x149c61c83e5119e 0x169c04e807f11c2 0xcb2020c8c10082 0x293203fc04106e6))) (q (q (w 0x42c12d81630d96 0x106c60482c90692 0x17ba0acc3030792 0x1a740ac84eb09ca) (w 0xb3c1ab89330606 0x1cc0a986851196 0x175c108843f0ace 0x5c03f88df0082)) (q (w 0x1fe4718041065a 0xc740d080271235 0x149c61c885b0256 0x104342829d065a) (w 0x31ba013c07f0ade 0x38a020c6070d32 0x1d4c3aa87c7103e 0x1cc108811d02c6))))) (q (q (q (q (w 0x17d402083731196 0x181c4f48039053a 0xcb434c809d002a 0x27a401c4041804e) (w 0x1a6400a80170c0e 0x5e013832d0082 0xcb400b8b8b004d 0x10602a8346804f)) (q (w 0x143a02acb230d59 0x4c13f407f8cb2 0x56612e8bae8257 0x13fa0ccc13d06a1) (w 0x68624b84950c96 0x144c28a85a108a1 0x3840ac8ac0858b 0x302a164c2f701b2))) (q (q (w 0x28ec52742cd8caa 0x144a187ca631432 0x177422e431d8ca6 0x21743aa87dd02c6) (w 0x5401c432d90be 0xcce1038bb68073 0x235445a88e91195 0x18541e186f0869f)) (q (w 0x18c415a828486cf 0x2dd21b9c24900e6 0x2c3c321863f14d6 0x2a921dbcb6710aa) (w 0xf0e356885f0eaa 0x18121e4c06d1709 0x194c48743cb8cd6 0x1fe329807e87e3)))) (q (q (q (w 0xffe10283ff0329 0x100637086370dc9 0x57a204c3a509ad 0x2e9a20ec1630022) (w 0x84416e839d0df6 0x135e1f78920892f 0x119a272c3a30a79 0x41444144eb8a9e)) (q (w 0x50c06944ff8d12 0x2b72069c4e30616 0x1a4453086ab122e 0xbf401b879e89c7) (w 0xcec19b841d02c6 0x1ea454c875509c6 0xde34886ab10be 0xb6c5a98539057d))) (q (q (w 0x125441188f512be 0x58c0f0874d0e96 0x138e21f85d50a0e 0x24f2296c20d13cd) (w 0x10aa29cc6730732 0x218a29bcb830a6e 0x1ee428a453d83fe 0x136c351813d1372)) (q (w 0x128c22845918a3e 0x17ae1c386408bbb 0x18d22f7c58d0b71 0x31943cd45ff98d6) (w 0x15c427746058f2e 0x18de24085ca8c33 0x172a31fc10b02b5 0x19762ca86578ac2))))))))) (q (q (q (q (q (q (q (q (w 0xd4227fc57109fd 0x1a1e351814907de 0x1dea359c1491351 0x1a2427646b78a3a) (w 0x186629486188d73 0x1412029c59500a5 0x59231ec63d0c8e 0x1f82074c16301d2)) (q (w 0x2fb420746bf8d12 0x2dcc1c6839d010a 0x4740b187530f8e 0x17d446a88cb00e6) (w 0x36438246c19576 0x2a5c5be873c8d97 0x1f0447e84008dc3 0x1ba620288ca8dcf))) (q (q (w 0x1a7418c86ed96e2 0x23f44788ba48ddf 0x84c4f346ff929e 0x253c47e8bf48e33) (w 0xb840fd84108e37 0x217459c88e68e4b 0x73622e87dd039a 0x19dc2ac83a50dfd)) (q (w 0x1cae59c88550dee 0x267408e89e30a05 0xadc1f3473381ca 0x1b1c36a8411081a) (w 0x3641248c2487cf 0x1ce642d88c08dab 0x1d2c2c2895f057d 0x58c28384b70976)))) (q (q (q (w 0x280a39dc43f03c2 0xc6c39ec6990d02 0x2fc446a474991ca 0x1f2a3acc211040a) (w 0x149c3b2c6bb0cc2 0xaa4340875911be 0x1d923acc3210636 0x1cea3b2c5270d02)) (q (w 0x232c1fc810b00e6 0x1bbc471843f0ace 0x1d9446f894711b2 0xc6c19087490eb2) (w 0x225c47286810552 0x5742d888b48643 0x5721fcc10b027e 0x2d7408b87e90e96))) (q (q (w 0x14ea0aec8d9116a 0x239c33886790d86 0xfbc46a80170bae 0xfe41a6825b02ba) (w 0x229c384820507a6 0x35408284e7001a 0xd5c3de8327126a 0x1bbc2b388cb0606)) (q (w 0x237c34085e9087e 0x1cc28e88d90a4e 0x75c2c4878082bb 0x1bec2998b7307fe) (w 0x207c07188e7073e 0x58c3a987550f8e 0x2354465811d0d2e 0x674039836106ae))))) (q (q (q (q (w 0x237c34086070fe6 0x238c28e88d90a4e 0xa12071c89702ba 0x10ec283432788ca) (w 0x2ee43c043f98b12 0x1d540eb881f07f2 0x239c0b186fb0d82 0x232c14e811d0d2e)) (q (w 0x237c1b0835711aa 0x1fcc28e88d90a4e 0x1a0407188a70c0e 0x5745b888e300e6) (w 0xd844ec40e3912e 0x84410788d5110a 0x225c29388df01c6 0xa7639e88e281c7))) (q (q (w 0x2354465827d0e95 0xa741b0835702c6 0x38c45a81f9022e 0x237c46c807302ba) (w 0x38e44b85270a3a 0x2a1c0aec40511c5 0x232c1fcc681053b 0x129a1ffc00106ae)) (q (w 0x129e14782a3055a 0x225a273c40516e1 0x230439c80e307fe 0x238c5b886bc87ff) (w 0x14ee4728681080a 0x429d89331195 0xc841ff80e3112e 0x239434088c10e72)))) (q (q (q (w 0x14ee2f888d487ff 0x280458f86ed11b1 0x17b42794567928e 0x136c1fc88d88b63) (w 0x232c1fcc6810b62 0xc7e2b38357063e 0x237a1abc4e70631 0xc8407183ff063e)) (q (w 0x23944608739112e 0x28b429383f881c7 0xc34516431f861a 0xfe601882588643) (w 0x229c1d9c2030765 0x23541fc84ef0ae2 0xc7c46583210be2 0xc34340824100e6))) (q (q (w 0x16c218fc8970a4e 0xc341ffc681145a 0xe6438d44e791ca 0x15f447386fb0cf6) (w 0x139a2b3c3b3114e 0x15342b344e789b6 0x1a04120853b0acf 0xc7c46f889700e6)) (q (w 0x18742e0453b91ca 0x26742be88e70df6 0x17e445380d90236 0x8441d9816502c6) (w 0x1d3440b85f111aa 0x90427388d90a76 0x225c039854d0d02 0x46e472831f11be)))))) (q (q (q (q (q (w 0x225a273ca8711c5 0x136c1ff429d853a 0x46c465829d11b2 0x46e472830d0d02) (w 0x2f6a14ec2f70bc1 0x46c12c83ff8062 0x25b4296411b861a 0x14ee24e88b48a5b)) (q (w 0x6dc26e82170335 0x14ea2ebc4f50372 0x15ec3a6846f16d2 0x22142eb85670ad2) (w 0xc437d83990a5a 0xa441548009004a 0x5c12a825911ce 0x23541d988a714ce))) (q (q (w 0x237c18686810482 0x1cc28e88d9063e 0x2ca1d9c321112e 0x8bc296c0bd0952) (w 0x129c622862a8baf 0x238a253c2ad0546 0x1ad430389a3059e 0x23642b4857b094e)) (q (w 0xe12167c2a30a3a 0x229c06f8205074a 0x5c12a88e7059e 0xc7c46f830d0482) (w 0x225c039851d11b2 0x101440e42cf8766 0x2cdc47184bf116a 0x239c00a80390b82)))) (q (q (q (w 0x207c1888387074a 0x5943a68755129e 0x1cc18680df040a 0xb941d844a7912e) (w 0x129e2ac84a685cb 0x6e427a8547015d 0xaa40048031036e 0x299c12a82590522)) (q (w 0x90447384a7114e 0xc7c46f830d0d02 0xecc190851d11b2 0x147446c8017059e) (w 0x5e472831f0236 0x29b2057c30d04b1 0x3f401884f30cc2 0x1a041b280af0237))) (q (q (w 0x1a0408d42cf8a56 0x46e18682590a56 0x247a18fc59f1585 0x206a190c67b0732) (w 0x8744538885072e 0x239a1d9c1eb042a 0x2d52253c0150df6 0x42c273869704c6)) (q (w 0x232c17b83b302ee 0x2364253854d06ba 0x14ac34084f309b6 0x229a1d9c8d501fa) (w 0x239c3df857d0c4e 0x26f4427832111f2 0x129c1d988b503fe 0xffc27984db11b2))))) (q (q (q (q (w 0x2bc07e80250062 0x46c1ae88cb05ee 0x235429586810482 0xffc057411b859e) (w 0x237c295856f0643 0x14ac19043b38236 0x167426185ce8643 0xc842b6856108de)) (q (w 0x23e442788b50442 0x19ec1cc89790f2e 0x90417b83b311ce 0x46c46f82cf11aa) (w 0xea634083a88643 0x26f447c8b8309cd 0x1e4c4bc88b50f2e 0xc6433d839909b6))) (q (q (w 0xecc19088e711b2 0x46c46f83a9065e 0x5c29582cf11aa 0x5e47286810482) (w 0x46e2c484b710c9 0x32167c4db0d6d 0x38a0a0c141028e 0x179c5bc4017802e)) (q (w 0x1cc1d640e38d16 0x18401d8162828f 0x1cc23286308633 0xea62bd8ada8643) (w 0x55c1b9839115e1 0x1df42b3871b186a 0x18d442f88550eaa 0x153403988e70dee)))) (q (q (q (w 0x142c2d883ff0d0a 0x42c33a84db0482 0xa5c12c802d1182 0xeb627c800104aa) (w 0x16f444281eb0165 0x21743aa8815186a 0x239c37b863510be 0x160c0ed854d0d0a)) (q (w 0x136c28783ff09e6 0x76e01680250216 0x2cc4538ac71169 0xece0f5820503f2) (w 0xe44453857d11cd 0x159c18982bb15e2 0xad43a68643129e 0xc8419381630942))) (q (q (w 0x42c33a88850766 0x31d4473432180e6 0x235415d86f7114e 0xcb417086430c6a) (w 0x83c25f83270942 0xc9e039867509b6 0x239c42e86f70c69 0x13d40b186850ea6)) (q (w 0xc9c44283210766 0xeb40ed850900e6 0xa5c15182ad0552 0xfe4012802d051e) (w 0x4460825904aa 0x299c26d84f90482 0x6c20edc69f0216 0x23542b4822b0eba))))))) (q (q (q (q (q (q (w 0x1c6c1d28399114e 0x239c37b86a910aa 0x95434282910552 0x153451c84f31182) (w 0xffc5af8031005a 0x147c09b813d169e 0x136c12081db112e 0x281a0edca670cea)) (q (w 0x11ba190c69f0892 0xffc2b683ad8ac2 0x294406a83c287f3 0x1a2428d810b09b6) (w 0x119621b86b88787 0x2d7c1e1846f0ac2 0x2d3c3a38259112e 0x237c28d832107f2))) (q (q (w 0x76e33a84db03b6 0x119628d84db08c9 0x7b424580d51639 0xf0c2328571114e) (w 0x96444b88b50d12 0x19d426d8b4f0282 0x146c0ed8b790216 0xa8c156862c8283)) (q (w 0x95425184ad0c12 0x13cc2cc868900fe 0x504018802d07f2 0x76c26d86a50a36) (w 0x30d42eb888480ff 0x15ec2b4889708de 0x313c45388d5027a 0x1c6c4af83a50732)))) (q (q (q (w 0x215442987550efa 0x19d437b86a910be 0x5062a68b790216 0x147c44b82050c49) (w 0x1a142be84f3114e 0x954151814111ce 0x19d426d82411182 0x76c5bc810b14ce)) (q (w 0xc4012807f11be 0x444b4141805a 0x119627c8a390787 0xc9c25083b31109) (w 0x1434284889700e6 0xab415483ff0a3e 0x230412a81410546 0x94018802d08ca))) (q (q (w 0x42c53386750482 0x1fc46f81db16f2 0x2d3c1e182588283 0x13e403f88df0282) (w 0x225c28f848a80ff 0xc34344800109b2 0x50626d84f904b2 0xda40cc85f304e5)) (q (w 0x169424081d3043e 0x144c2a084ab08de 0x13cc329865b0a2a 0x147c0bb817b07fe) (w 0xb4018802509b6 0x229c1d2871a8333 0x11bc31a857b10aa 0x239c2a084ab0dee))))) (q (q (q (q (w 0x194c34285150a26 0x9041ff84f30a9a 0x76e016803109b6 0x9ce23784cd091d) (w 0x22d445381f90dad 0x160c2a2859f036e 0x12c425280b6864f 0x1dac442832704e6)) (q (w 0x152a139c6f70b06 0x12bc23780ad039e 0x123c44280b7017a 0x10e404384b5097e) (w 0x1f7440a82730a32 0x239c37b863510ba 0x194c32a84e90d0a 0x73e23288c109b6))) (q (q (w 0xe44578820f1665 0x1c6c40a815706e6 0x215442e877d0ace 0x19d437b863510be) (w 0x31fa139c54d00e6 0xc9e02a81650c86 0x15f445380df040a 0x73c0c1827311ce)) (q (w 0x66444b81db00e6 0xa5c15182ad0552 0x11944608255051e 0x1c0128031005a) (w 0x1a9412085a70282 0x5c03f8a670cea 0x13cc2cc831c8283 0x146c26d802d07f2)))) (q (q (q (w 0x342cc844a8307 0x15b42b080f308de 0x96434486b909e6 0x60e28d84db0306) (w 0x1a8c4658073074d 0x666364851311c6 0x7b40e7c07300a9 0x38c0cc859b116a)) (q (w 0x41407988a7001a 0x136c12080d509b2 0xc34216851b0cea 0x237c0c1803104b2) (w 0x122c00b807f0282 0x60c01882590d12 0x1fc0a088df0a36 0x30b203fc4db002e))) (q (q (w 0x46425041418ada 0x2d743a2406180c2 0x2bf40f58a3c8233 0x239c339868f0216) (w 0x5c03f88d9013a 0x22143578ac88307 0x1284312806d114e 0x30d444241998216)) (q (w 0x15c40ea88df0166 0x37c45381b90362 0x6640f5807302c2 0x42c33982550546) (w 0x2304587885f0eaa 0x32c06681b08333 0x37c1d283108197 0xb40cc814e83ab)))))) (q (q (q (q (q (w 0x239c02c81530052 0x1d540858161013a 0x1a3c4608b0f10be 0x175c02541db91b2) (w 0xa3c15182ab0166 0x22d40fa888504a6 0x7ac02c81db027e 0xfec3398b1d02c2)) (q (w 0x75445387550216 0x1a3c587885f0e42 0x236404e88e71182 0x124c3f2404b8482) (w 0x12f437a899d0b7e 0x221402d86f716ba 0x8cc11784a111be 0x22d42c7867303d6))) (q (q (w 0x66a02dc8d90d1e 0x23bc06581b90a86 0x94c14882ab00b6 0x214c47a810b027e) (w 0x754453885d102a 0x1a3c587885f0e42 0x90446c809d11ce 0x12c07080d901aa)) (q (w 0x940cc405b9182 0x35402d814f0052 0x274473868f0096 0x12e1fd88d902a6) (w 0x12c02dc2a904a9 0x12e03f80170306 0x7544a78855161d 0x274473868f0482)))) (q (q (q (w 0x58408b8a9c8197 0x217c1518755084e 0xb40398b0f04a6 0x15c411981b901aa) (w 0x1a3c57780cb114e 0x237c02d88c1065e 0x32e04e88e70dee 0x22d444281170791)) (q (w 0x30820a7c219045e 0x160c25285bd016a 0x64414a80a903ce 0x237c2378b37116a) (w 0x150c2a685710af6 0x9401681b10372 0x60e57783e904a6 0x2cdc0ccca9d084d))) (q (q (w 0x6e42a6857111be 0x229c0a7885d102a 0x274473872103aa 0x254c42f87550482) (w 0x6620cdc2a30d1e 0x666036816503ea 0x151425284c50b45 0x27c0f381df0172)) (q (w 0x2a920edc8b5153a 0x66444281db022e 0x35401680f1001a 0x53c0c182a30336) (w 0x7544538aef00b6 0x21743aa8721102a 0x2304065895310be 0x274473868f0482))))) (q (q (q (q (w 0x28f4016c32f11b2 0x1b4111888480b7 0x1a3c6018055116a 0x96c56640cb83d6) (w 0x35457b8417068e 0x1ab442f877d0196 0x19cc347824100b6 0x1a2446c809d11ce)) (q (w 0xb41d588a706a6 0xb603f80170096 0x364070839102b1 0xcf4497897909ca) (w 0xbdc33987a90e42 0x12c42f8b0e8097 0x239c34782411182 0x1ab2025c11d013a))) (q (q (w 0x27447386730d1e 0xef42b881a680b7 0x10cc61a88a711be 0x137427940cb8d12) (w 0x133c266852f08de 0x53e05980bd0952 0x14bc23784dd0915 0x2e426384cf099a)) (q (w 0x299c01289bf0086 0x53c26686b08307 0x32c4428183017a 0x7ac344815314ce) (w 0x25f425082d501aa 0x1a94120807302ae 0x27447386730d1e 0x217c3be8755023a)))) (q (q (q (w 0x232c46c804b00b6 0xb600b807f005a 0x215c36e87891609 0xcec54a843b05fa) (w 0xb7420182c11546 0x55c25082d7080e 0x1df43d4824100e6 0x1aac42a88fd10be)) (q (w 0x274473867312b6 0x5c01688d50d1e 0x12e03f88d9023a 0x1414298843b1015) (w 0x229c08281250a06 0x1a242a682110406 0x32e17b853880b7 0x53e1cc84f702ad))) (q (q (w 0x2f042ae853111d9 0x304c3b788030406 0xddc387800510c6 0x1cc327868f1786) (w 0x44402d8162800b 0x1cc2188b69000a 0x1d5442b815705ae 0x19342f286490096)) (q (w 0x23d40a788c11046 0x217c3be872110a6 0x19cc4ad86ab10aa 0x239c01688d50d1e) (w 0x5c03f88d9013a 0x1cc07440058482 0x141cf8157080e 0x18342f28bc3029e)))))))) (q (q (q (q (q (w 0x1df43aa82410c1e 0x2154411885f0e42 0x256c355885311ea 0x1a3c04e88e70ce6) (w 0xb446a807f11b2 0x16327864d002e 0x57a02dc24102ad 0x1e0c1808111018a)) (q (w 0xe3402d82d7080e 0x1436e874f073a 0x217c3be87550c92 0x256c355885511fa) (w 0x1a3c04e88e70ce6 0xb446a807f11b2 0x55a002c04b002e 0x19cc355885f0efa))) (q (q (w 0x2744ad88e70482 0x2364347802d11aa 0x115202dc01700fe 0xa0418c826b01d2) (w 0xb5c39a876900e6 0x1df43aa838d080e 0x1aac42e87dd10be 0x14e40ce804b0ce6)) (q (w 0x256c4738241000a 0x1a3c01688d5013a 0xa7c00b807f11b2 0x11545df40c580b6) (w 0xc6408580e906a2 0x1cc14084a104b6 0x1f7442f877d0eaa 0xc0c33986ab10ba)))) (q (q (q (w 0x90400285391182 0x235404e895b11ce 0x1fc46c868f005a 0x3a602588cb002e) (w 0x217c3e4840d07a6 0x256c47386730d56 0x1a3c01688d5013a 0x67400b807f11b2)) (q (w 0x1144df40c5818a 0x1c9c60489ff068e 0x41418186891382 0x3024639846e829f) (w 0xaac046813f0326 0xc6c0dc8499036a 0xa04267825b029e 0x22d4442857100e6))) (q (q (w 0x8440fb820d11be 0x1df40a980c503d6 0x232c33986ab10be 0x14e446081050096) (w 0x256c4738241000a 0x1a3c01688d5013a 0x31600b807f11b2 0x191c476808111c5)) (q (w 0xc0c20386dd0d86 0x23f44d4858301d2 0x1aac42988f510aa 0x67402588cb0ce6) (w 0x90400285391182 0x1a3c04e895b11ce 0x31400b807f11b2 0x16c1708885042e))))) (q (q (q (w 0x29ea040c02d11aa 0x90424c80e98a9a 0xaac07481b8829f 0x302404040e98482) (w 0x21540a7813f01d2 0x12c46586730d56 0x1429c88c1020a 0x2744ad88e70482)) (q (w 0x5c03f88d90d1e 0xb844428217018a 0x20601688d500b6 0x8442ae846111d9) (w 0x201c40987b707ce 0x1cd432386c511c6 0x1b7420087230f12 0xe1c18d89b5178a))) (q (w 0x217c3e481bb0102 0x214c47a885511fa 0x230418186730d56 0x239c12080050a72) (w 0x2364347809d12b6 0x12c465801700fe 0xb7416b80c5033a 0x20602d802d11aa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,99512312578073),(1,7637744768021773295756),(2,11073380377),(10,16979599447),(11,1351800),(15,130868728892618215167950853),(16,62871669679760696973426833),(19,2072663),(22,12953362457),(23,1098999269854691461),(27,21270102391342432265003159393470193686),(28,1139537711398584407),(30,1261038134381191175),(32,69520835582720337681768598),(37,11073413145),(38,15436406927),(39,126457663250575),(40,9076770979996205637767),(41,74357239927539943622721671),(42,36574359997379078627950600),(45,11073355801),(48,36574359997391723481473031),(49,162730942447623),(51,1261037034869563397),(63,1761445),(64,90720380887065),(65,386605299501656585157741767432309592686596),(66,222105711362097),(67,180325276237849),(73,1072094762045682432949151244296),(75,14021128847863736311853),(76,105559626096665),(77,4464548950739721256992),(78,16979533911),(85,113260906021007),(87,11074043957),(88,162732083281937),(97,7674764377299790995598),(100,129660319644891343849947155),(101,316950433453563833867445903396),(104,122414069556793613960232966),(105,968374535534575763),(110,106390194929469984248176671),(113,65289927304980064721903735),(114,1033125766064871882756),(117,968373436022988947),(123,6789217066326187810969),(125,65288783476248604302254213),(140,529886093996248542824014250016),(141,38689205287875036232024086),(146,107603400947683256477311012),(149,1333091880530944005),(150,87421443301508),(154,122113314273781210880933917),(159,100615985488004),(160,123709555318944),(163,1333122118241779737),(166,4990022473165680938130737479221394),(168,7896021713497137275014),(171,162730942431257),(172,2140070034721686568964),(174,126449676115993),(180,37222724788103240020365959704943403144),(192,56629010030645),(194,207261163356168),(195,73751743860435318383739014),(196,1771049578256566222856),(197,10404391531424638009371),(198,139104999710877),(202,12987084341975309352989),(207,102266461061265),(208,886468435639804847613475938374),(209,824242854582960260),(210,180326417072145),(225,12953460752),(226,11806492703663698731025),(227,1612355193964904486),(228,93696104699460626340372505),(229,1022576255735509609116017770533),(230,4464548962835691520008),(231,4464643554367563309076),(232,67405731727066671241920652),(234,11363757328497979400217),(235,316950433342788808128812285974),(240,2951794321361308139528),(244,1540287703248429078),(287,195726291075125),(290,162732083355656),(293,623995532539951399430811517076),(294,1387144422915153940),(295,13135468952941662208005),(299,1033125767164584837124),(307,13209264929289064030255),(308,7969862737936849830041),(312,4464503913093844607007),(314,136901613322264),(317,1477234009393643528),(318,15237447501881062907935),(321,391858251249369095),(323,96718788498638895130607647),(324,207263311118344),(325,38690090871222504375484424),(326,2324550991755692310558),(329,13135180779746490998820),(334,35062058750020190508097556),(336,105015844151468),(339,2361444477154198085648),(348,1612345298024710199),(349,3578907068569640706070),(350,12618104422856517148694),(351,13208332677021520478284),(352,36574286111353831040671766),(353,869295895300268177),(354,609136020532996765649718132870),(356,8052884171139521842748726695895061),(357,74357461319992923332534415),(358,9039760383413524357277),(359,136903627669652),(365,195721459155021),(367,38689205188786497104691225),(369,7674633752568625479820),(370,869298643810885777),(372,55616491349509745386070151),(391,8301904129064598503583),(392,1387141674136010772),(396,1261029338288168967),(399,9076784491345179041942),(400,8523409190731657134287),(401,169337475719221),(402,93696104744499372198453273),(403,36574285926676007265402888),(406,7647077554179324191286882767937544),(408,316932297389292586809755336712),(409,38690090871194465016717329),(411,1396149973036613654),(412,11437445232199360462895),(415,9187442420738211446838),(416,463918593932050440),(417,11437512780696078565398),(418,153933775577110),(419,855785096552431766),(421,74356059178275094828253334),(423,96721149938636640634765344),(427,136905773998105),(435,139102986444973),(440,15976492720277657411637),(441,162731278065689),(442,463909248217513992),(443,19042574141505591390339090),(445,180324604780549),(450,18135842811238431282331656),(453,1842020078028251145),(457,114852675792886372512522269),(458,792374717153412948367394471956),(461,2250741493063529701382),(467,4280108533249321762824),(468,14832746653),(469,106115154485405),(470,123709890871500),(472,106115557081245),(475,4464634542771671433236),(476,139100905914525),(480,65287897906426778783719557),(485,9076870067984168173734),(487,864795044384989340),(491,1261025489796145157),(497,869299194304913553),(498,1139534415279956153),(500,106115691372716),(501,106115691282591),(504,139104798736604),(508,1013428677239939205),(511,120960775921797),(512,14020102025498287898684),(514,56630687752217),(516,93091900341310668878880793),(517,71947061712476749553207377256276992050),(522,1607818055877165076),(524,1387137825643929605),(525,139102986346670),(526,1261025489527685125),(528,12618104422856248451091),(529,1261055728781877273),(533,196819494297655),(537,1261023840260243473),(546,1012738319093439253095324467204),(547,999917878961684551),(551,604182749365906949537004658821),(553,871546361242029281760380190749),(554,1477237308465381401),(555,15906414739),(556,1139541561568633005),(561,869283249036443676),(563,224306412503116),(565,1008928925903593630),(569,12987084341976450572320),(571,106397573766713804625018888),(577,139102718140621),(581,1098997070428274820),(587,37782510824066178569412616),(589,14496997523),(590,623989487800123290906336002184),(591,1607802660835196936),(592,36574359997379078627966984),(595,70925010264129),(604,106390194929471083222663185),(606,106390195055573521922261009),(610,123709689569425),(613,62870046294216368882516103),(619,64986884076261718724173974),(620,9999646744),(625,37782732284067107322380296),(626,11363757363133736697901),(629,15053106167432971141196),(631,120960776175764),(638,7084369465202650300469),(639,123709488013469),(640,1540282755446259734),(643,28412966809682178847457288),(648,999917878961578119),(651,93091568025196665124397081),(662,7637744768020833730696),(665,12987070831177568362525),(666,9002993011450378305684),(667,463918594536169525),(668,316950433453563833867311661092),(669,623989487800123283209419030558),(670,38690090776618873446170655),(671,1697920838105751605),(680,869299194036617249),(683,86871888371745),(687,1139534415280095436),(689,9335151503315935363260),(693,1139531116677685405),(699,6287762396230307252567782931447812),(700,85765463941141),(703,139101979771037),(711,12618104421206980812825),(712,1035946124077375622),(713,11363716796102272516101),(725,4722911436018420973576),(727,6641530511650326749316),(729,12953534641),(731,16711999703),(733,36558191927280464109599749622318907532),(745,136905573720217),(747,62569032400989367489888392),(748,136903963369620),(749,9261364504478491115668),(750,126457864577158),(753,292763114783580168),(757,6973445789342111596627),(759,106390194929469983778529311),(760,1121530462130938039),(762,136904768413877),(763,316932297315451567319388700680),(764,10330415389651463372805),(765,106390194929467234999345183),(766,1787976884513071108),(767,4722911436018420989972),(768,23690477689),(769,4722911451413597298708),(770,169881459154997),(776,139101174227101),(780,1013417678835228820),(784,13909281928573975191583),(792,162731277991944),(793,1139538264174731440),(794,25233981561),(795,8302034751047857709216),(796,10330568511489306730504),(798,1540298698364862486),(799,10330856742414945779720),(800,4722929499349694701628),(808,126035018231867610875183154),(811,1013431976647655584),(814,1013430327178879136),(815,4612230989720118878237),(835,7932969247040450379935),(857,549710363957796166458557046929),(863,990912327699570836),(869,14499379546461262888964),(872,52292129844532700460974216),(874,4280036467407403032595),(875,37783396411923843879534621),(880,6287762397439232959580875475959812),(883,11843386224800560807996),(884,100062471053337),(888,139104060407996),(890,12618009843414641926169),(895,126035239624321692378562613),(896,123709689569486),(897,3481897),(898,216055242866692),(899,218254735982601),(900,1121500773102297223),(901,124824616366432827151122451),(902,66498484090639526938181777),(903,222652312633348),(904,7674633752569565028492),(905,224851335888900),(906,99516138307731),(907,1032480683002443303965184925716),(908,11806492721257092972561),(909,1032480683002443303965184925732),(910,3514653),(911,1139516820879220900),(912,3547445),(914,11806492703664571146257),(915,828761849185288349),(917,4612231007314452586525),(918,15906414724),(919,906280311971649396575673303086),(920,51509674068472335329081600336944316420),(921,3813588058344577461730123254366125110352461828),(923,106390194929463386641268767),(924,16711360564),(927,7932964725840985636894),(928,11437274089914821238809),(929,3318037),(937,3514649),(938,3547417),(939,1112492474403037332),(941,3318043),(943,10268876852),(944,3547421),(945,136903627546777),(947,13909421545661928276000),(949,12987084341976450146321),(950,855785096551391255),(952,27204041017110589860069415),(955,3449129),(956,136904097587350),(957,1121515068565520532),(958,3547433),(959,3320801288470640820242),(960,222657145061452),(961,217707194990636),(962,1693423837025083447),(963,222105241501740),(964,224854020571180),(970,7708107969703015840630590578991136),(976,8117414157133750182035),(980,3547447),(981,126035018123768025208995866),(985,57430433512784046031290513),(986,65289927187904617560219783),(989,609136020532996765652402487430),(996,3547457),(998,7969822190145161560199),(999,174245343444566197243692767159547836235798),(1001,8301904129062719357064),(1004,4464643523582647222292),(1005,3481929),(1006,3514697),(1010,217709342736460),(1011,3318097),(1014,8523224525002106986646),(1015,16980336856),(1022,316949224417054747597094649888),(1026,229252738285621),(1028,1134992872366907445),(1030,55616491367525793297211525),(1031,1108004270018969750),(1032,6247269378149671555080554283057156),(1034,3514721),(1040,59380540563509),(1041,3416421),(1050,11544076425),(1054,1842020078028251140),(1057,6936876266711220201467943093215236),(1061,7969822190145161576581),(1067,38690238463192243890782268),(1068,62870636653085369849487502),(1072,14021128847863736574029),(1073,4722911454162846187552),(1076,240187571441019947888413081617),(1077,129359785628248726321930260),(1079,316949224417054747597228965920),(1081,812115869812244589168069509124),(1083,1013398437112299536),(1091,1013431976714281105),(1095,136903760986136),(1098,576527274904592404),(1106,15237506057473788264470),(1113,139104060448956),(1119,1819489987679658033),(1131,136353804632183),(1141,316949224343038084972145795101),(1142,1540287703718486098),(1143,6383316631413488566420),(1145,9002880402216092672153),(1146,3383639),(1147,1481735960290443286),(1148,3383607),(1150,3416445),(1151,10330568524683647590420),(1152,864776896871931929),(1153,7220825050611112224953340615049252),(1154,544759509646406076895413289100),(1155,292182262238213470250569220113),(1156,1540282755446104086),(1157,11437512784544503603222),(1158,11437373172956055117855),(1160,65289115531152180200521864),(1161,1612353545167495238),(1162,1013430876531761305),(1163,3088695),(1164,9002880402214078562332),(1165,136905708339425),(1166,68010047062919197062496392),(1169,1139547611432943800),(1170,1121517267991543941),(1171,1787976885586771972),(1172,114852675792881974466060341),(1173,67101249760377172994998414),(1174,106390194929469983778119705),(1175,11363739315200122454036),(1176,3320765255823988736044),(1179,206716776947830),(1181,3088693),(1183,4722911448664683872276),(1184,120960708944025),(1185,14027366532),(1187,16711868600),(1188,65287861030954679141539975),(1191,3416373),(1193,1693423836756623413),(1195,3449209),(1196,3088705),(1197,138547123134529),(1198,68010047053911997807755400),(1199,3383655),(1201,9335065933273479381197),(1202,139104060407987),(1203,7969862734086948462728),(1204,100615582834820),(1205,84122774044726),(1209,3449161),(1210,1121496924677243028),(1212,11363716799950899028004),(1214,1261055728110739476),(1215,7969862735736215904406),(1216,549703412597448901392638066830),(1218,2531609),(1219,162731278073894),(1220,119998505701174801837768708),(1221,195719982514229),(1222,869295344135151769),(1223,1391629878721413128),(1224,16712007895),(1225,1135037963552030924),(1226,7674624745369370738828),(1227,6457081089159628685448),(1228,162731277991961),(1230,218254266122244),(1232,869299744127836317),(1233,869295894964723869),(1234,1072091135083756147224818647046),(1236,549700692145356836058130727057),(1238,180324605132825),(1239,9002857885867559002276),(1240,576527276448325652),(1241,106115557138606),(1242,103915996954781),(1243,5030572429837740316498609529077908),(1244,122060220588185),(1245,8523368657784919343254),(1249,6567757048903082606739),(1251,65289115531152180200521876),(1252,1121499673590669476),(1253,106390195055573523063087129),(1254,12987512200983682449440),(1259,100615985537171),(1260,869298094524850321),(1261,1139529467074683033),(1262,66499000599473590939918484),(1263,7969822190145161576469),(1264,93696104744499372399837215),(1265,1783478785128718412),(1266,9298023808193998979227),(1268,136905708339353),(1269,126041880880085165851189284),(1270,15101304860),(1271,1098997070764212372),(1272,1013431976714764495),(1273,113260906135695),(1274,576527277455081480),(1275,1139534415280095380),(1277,9076770979996205965462),(1278,8117540269467785805956),(1279,7674633752569565028488),(1280,136905708282040),(1282,136905574113464),(1284,9076811514592278274246),(1285,972895730301067411),(1286,25233924151),(1287,609136019352261012152581800070),(1289,7121271975400449507485),(1291,4990027427041568971481623584555158),(1292,869298094524858527),(1293,1013431976446255264),(1294,8302007728900270194847),(1295,1013428677844263072),(1296,8302021240249377882269),(1298,869298094525046944),(1300,38690090862203210962714646),(1301,7121289990349184565393),(1302,12080947349),(1303,1108009218291196054),(1305,93696104730988573517668377),(1306,66497856896837421320347796),(1307,1022418282630906004),(1308,118210654806169),(1310,106115154485408),(1313,8523251547150365376687),(1314,963870386419851397),(1315,828762947891413055),(1316,66497856797758229383905413),(1320,1098997070428741780),(1321,139103322169492),(1323,139101174472878),(1324,9002984000948427366533),(1326,16643973207),(1327,38690090776618873446072352),(1328,316949224417054747597228867616),(1330,11074117764),(1331,1351821),(1332,51177813426141151448497196557270286352),(1336,421990680249376323979755741746935156121621),(1337,7047444454062500708488),(1338,11806492703664705372177),(1340,8117414159882596360340),(1341,15385161086952794718244),(1342,3800290512154428325892),(1344,7674638256168252833801),(1345,869295894964731967),(1347,136905574113496),(1348,106390194929469984516341791),(1349,8302034753246813757597),(1350,136904097587335),(1351,1013430876933709905),(1352,139104127328388),(1353,11363757332347545362452),(1355,1396163717401862163),(1357,4464643554368637157384),(1358,106115690315806),(1359,139102650605721),(1360,9002880406064719110308),(1361,13909236883231651323929),(1363,58337607600936672474423449),(1364,108313439338637),(1367,206716306645045),(1368,8302034751047790502041),(1369,9003002018649632841885),(1370,1823973793681547270),(1371,11437512798288398925831),(1372,7563957791726800871560),(1373,1121531562716307637),(1375,162738928484360),(1377,9076798003793396162710),(1378,7932955736241568268438),(1381,2361467001749538963486),(1384,1613965),(1385,8117513251720191541405),(1386,114852675792886372512440365),(1387,7969961827575153287318),(1388,114852675792886372512530491),(1391,201218077605927),(1394,828761849185206425),(1395,12618117933655130783814),(1399,12080947341),(1400,2361444477154332344336),(1401,96718677692073663508422681),(1403,9002880406064719110292),(1408,8301958157414907936913),(1409,8523251547150365376678),(1411,93696104699460627078701094),(1412,114852675792886372512571451),(1413,138547123134561),(1415,206716307161141),(1417,106389936675054052161626144),(1418,12987084341976450195473),(1420,1135012671898681519),(1421,169328817659957),(1423,136903694672053),(1424,463924093771833369),(1425,1697874653382606856),(1427,5534662808035803062311),(1428,1261043631469527057),(1429,534855083523314630902685024391),(1430,1139534415212748953),(1431,9002961468658854166676),(1432,1139516820879040665),(1434,10330307299411780313096),(1436,1693422187489009751),(1437,1130537661654139028),(1438,13872496542762679328833),(1439,1013430876934627488),(1441,1013431976446140561),(1442,120960775782541),(1443,8117540273316546453652),(1444,16980353230),(1445,1540287703248216083),(1446,3615868112362147184660),(1447,118207768879236),(1448,316949224417054765191428440096),(1451,3800421122591674384406),(1452,1396163716931960851),(1453,316949224417054765191428046865),(1454,117658348167263),(1455,12214804599),(1456,711654512695975969),(1457,1013431975707672733),(1458,139103322169540),(1459,229255422582804),(1460,10330568530181138620424),(1461,309514329703929954547395837996),(1462,1008928926910234782),(1463,1139547610023649464),(1465,122113314273781211216666656),(1466,169328347856916),(1467,139103322169477),(1468,15436030071),(1469,1261055726567235591),(1470,11437373172956055117849),(1471,162731278073864),(1472,7969822190145161552008),(1475,1333122118241878024),(1476,8301904129062719258757),(1479,5497706261242230267957),(1481,968375085223272584),(1482,1013431975908999325),(1483,27203708975713965157310508),(1484,3800267998004917886980),(1485,96718788372538105765691417),(1488,11806492721257092988945),(1489,65288783381669163635449991),(1490,169328817643570),(1492,106390195055573523063595088),(1493,222852783928994738480156295172),(1494,11363757363134139375652),(1496,114852675792886373586264117),(1497,990910675210543237),(1498,1071986468787191953),(1500,12987084357369814687776),(1504,89471357796394751366332422),(1505,103374078581015020780683271),(1506,114852675792886373586272315),(1507,123623585987484320389988358),(1508,114852675792886373586313275),(1509,162730942308357),(1510,732891332857755795227595030532),(1511,1333125416105574408),(1515,65289115526649130328965268),(1516,19647369056666438735020036),(1518,106106496188440),(1519,7121289988698641997972),(1521,1387137825308385300),(1522,180325745983495),(1523,4340891265478408124039741680566296),(1524,162739600547876),(1525,7010591510957521100935),(1526,1819489987813892140),(1527,76473561092631299206938781),(1531,1819489987679658030),(1532,725166961448943632),(1533,53199193144132843315757192),(1534,10330568523584068886553),(1535,725165861937610782),(1539,1013398437112578076),(1540,105015642783903),(1542,1013398437112283152),(1544,1013432526336262303),(1547,12987084341976316256273),(1548,7121294492297933758607),(1551,29319956398883712532529156),(1553,1477224662940459025),(1554,287228385206301860954808418323),(1555,2361467001749404704798),(1556,51509978319474088833070657420919029782),(1557,8523220018653901873302),(1559,10330568530181138620436),(1562,1261061223655587857),(1565,1261061223655571473),(1566,1950091627557322772),(1570,131407143452876),(1576,67102135271650004401569934),(1577,1121530462130856089),(1581,75263602088697212062343304),(1582,19647295310230786880356356),(1583,423386195876323335),(1585,1139544860908699805),(1589,1697874653382623252),(1590,106390194929471082685792265),(1592,139102717714579),(1593,68009715161141307633746065),(1594,139104060186781),(1597,512564606734553706001419346056),(1598,11363716799951167463444),(1600,103374594981762691779411975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5404084231169 0x239c33986ab10be 0xb446a809d12b6 0x5c03f88d90d1e) (w 0x17c55a80848103 0x1f245b48287185e 0x256c355885f0eaa 0x239c101868f0ce6)) (q (w 0x1c140928bc280bf 0x175402c8bc0818b 0x4945338651017a 0x90406a80c50ed2) (w 0x267439480831046 0x135406b80c88107 0x133c5bd80830222 0x11ec2ac88df044a))) (q (q (w 0x1b1c5e283790a9a 0xf5c442828d1612 0x1d5442e82e105ba 0x215447e87610efa) (w 0xb54344885311ea 0xe7c101840d056e 0x19cc355885f0f92 0x14e4460805f116a)) (q (w 0x1a3c4ad88e70482 0x16c04088a7013a 0xb446a804b000a 0x1600b807f11b2) (w 0xb6339855916b5 0x90406a831109b1 0x1254498404b800a 0x65422985331612)))) (q (q (q (w 0x19cc347855916a2 0x124c24a8ae680b7 0x2a0202fc4750982 0x24c421d845d14ce) (w 0x2143f3805f05b6 0x2c2437286450d8a 0xb5c16a88570c82 0x215447e882305ba)) (q (w 0x21743ee885311ea 0x221434786730d56 0xaac554405f85c2 0x1dc406588c08103) (w 0x1d4140845b13fa 0x10b404080bd00b2 0x156c2a983ff09de 0x8dc267805f0a9a))) (q (q (w 0x12c02d88df0a52 0x23f43ee8815110a 0xb5c16e877d0e42 0x215442e82d505c2) (w 0xe7c35587fd10be 0x19cc3478241033a 0x256c002889711ce 0x5c03f88d9013a)) (q (w 0x16e4fe82588097 0x11bc589800316b9 0x15c42bd856911be 0x291c1a740038a9a) (w 0x63c066817310c6 0x6e40d9805b070e 0x8a407c83fb0006 0x1f240128075001a))))) (q (q (q (q (w 0x96c16a885d102a 0x217c3be82850502 0x1a3c47386730d56 0x90446c809d12b6) (w 0x1aa2001ca6700b2 0x1641708081830a 0x90400188850107 0x256c47386730d1e)) (q (w 0x22d2001c8d9013a 0xc6c53c40c584fa 0x5fc0bb896906d2 0x3e41fd85290ae2) (w 0x25ac09680c48193 0xaa418d83d0818b 0x299c0d981b906fe 0x237c062817507f6))) (q (q (w 0x24aa065c0f911b2 0x2214051849d035a 0x11bc45a8583097e 0x15a406e85bd0b82) (w 0x314065854d0af6 0x33646c80c911be 0x7141ce854f10d1 0xa1c06e85fb08e6)) (q (w 0x22d45ae88850e4a 0x8b410a822911be 0x1afc1e840e991b2 0x6e4482837f0552) (w 0x6ec06e854d0366 0x2fec44240dd87f6 0x1ff438c829505aa 0x6e41bf83870552)))) (q (q (q (w 0x1aac42f87c90366 0x2d425e88848223 0x49615980a91262 0x94446083990dfd) (w 0xed438d88c0829f 0xa540c881b1070e 0x162425a8125029e 0x2c242e0846f0b0a)) (q (w 0x15ec2b485bd0f2a 0x37445a81110a9a 0x23f442f87c90482 0x1aac42e881510aa) (w 0x256c34788e70ce6 0xa40188009013a 0x14a42b883fe8013 0x3a4066800911be))) (q (q (w 0x214c42e87c9102a 0x3e400186ab10be 0x1a3c352804b114e 0x1444b88e70ce6) (w 0x1fc46c809d12b6 0x265c45a4003802e 0x1c6414a81ff110a 0xdfc1c382a911be)) (q (w 0xffc0d981b90a52 0x9407c81eb12b6 0x14ec44240098052 0x237c237821303fe) (w 0x242b8857b0ad2 0x217c3e480250052 0x1a3c47386730d56 0x2ea004c09d12b6)))))) (q (q (q (q (q (w 0x12ac252805717d2 0x6b438a892b001a 0x11bc051849d15de 0x15ec2b48885116a) (w 0x32c10981ff018a 0x1a9412080c911be 0x217c3be885303d6 0x1a3c47386730d56)) (q (w 0x2364004809d12b6 0x11e423e801e8063 0x1d0c3c0870f01ce 0x2143628bc30922) (w 0x100442b864108de 0x15ec2b48b090e36 0x23f40ce80050a9a 0x101c42988f510aa))) (q (q (w 0x1aac42f877d050a 0x256c34788e70ce6 0x5c03f88d9013a 0x94a00fc0030482) (w 0x22d40c788ef0e2a 0x5b429488df03fe 0x3405f801f00b6 0x164041888500ea)) (q (w 0x90407c80090062 0x225c47386730d1e 0x236404e895b000a 0xc0f5801700fe) (w 0x1584262805e8013 0x1d4040805b0a9a 0x1a3c1208059004a 0x229c1cf895b0ce6)))) (q (q (q (w 0x237c294809d11ce 0xa8c0148094803f 0x131405180bb016a 0xc62b6856108de) (w 0x2bbc129809f0da1 0x5dc07680ff001a 0x7c01883ff025a 0x221445a88df0a52)) (q (w 0x229c10381f10416 0x1fc46c80170012 0xc0f58005112e 0x6cc4f281b88007) (w 0x7e614833a8013 0x229c2ac81f30b79 0x1c5406788f30063 0x2c544428075001a))) (q (q (w 0x205405788c10d12 0x1bdc46a8b3910ba 0x12e45a809d11ce 0x5d41af80af1181) (w 0x1444b8b5d0096 0x236400b800311aa 0x2c9c140404b80fe 0x221425f8071039a)) (q (w 0x3423780a70bae 0x6e40c781930af6 0xaa43be88a70362 0x94c42f872b0546) (w 0xd7c59c88c115de 0x274473824102ea 0xd7c4d188a680af 0x1bdc104802c80b7))))) (q (q (q (q (w 0xe4c56a8af1005b 0xb5415a805b0ab2 0x2bc46080810502 0x217c42a877d11fa) (w 0x19cc34782411672 0x16404e88e70dee 0x12c46a88df00ae 0x237c0018005112e)) (q (w 0x12e03f88d9002e 0x2a5c2c5825d1595 0x2adc072842116b2 0x1c8447a831309ca) (w 0x1cac49f82f70f52 0x2304465885f10a6 0x5d41af83591672 0x904025800f004a))) (q (q (w 0x1444b86730d1e 0x239c37b800311aa 0x236400b88df013a 0x1cac453404b80fe) (w 0x27447384d901f2 0x225c00b807f11b2 0x6ec6134057800a 0x2914272833b067a)) (q (w 0x42c19782f712f2 0x110426a80e480b7 0x24242808503062e 0x16c465835917ce) (w 0x1cac057800f004a 0x225c339868f0482 0x15c00188d5000a 0x217c39087a90216)))) (q (q (q (w 0x239c59c885311ea 0x5c03f88d9013a 0x15642f5850280b7 0x232c48c8be715ee) (w 0xd7c46c86f70d1e 0x3064553405f912e 0xb444281c30166 0xef4212408186be)) (q (w 0xfac04088a70107 0x94402f832f148a 0x239c34780250052 0x42c46c88df013a) (w 0xa644b835f0d12 0xf4c018835f0105 0x22d45ae89090676 0x2304014812d12d6))) (q (q (w 0x1ea447a881500b6 0x2ce442f885310ba 0x235400288970d1e 0x27447386f70006) (w 0x42c03f88d9002e 0xa646f80570096 0x16f440c89571671 0x87c4538b5d0ab2)) (q (w 0x1bdc01481eb0456 0x236404e88e711be 0x1444b801700fe 0x20d200bc00311aa) (w 0xd7c13487d30552 0x8e429488c109b2 0x225c00188d5002e 0x167450d4029800a))))))) (q (q (q (q (q (q (w 0x5dc3e98359148a 0x14a4057802507f2 0xa41868a2d0472 0x225c00188d5002e) (w 0x1042001c07f000a 0x2caa002c39f040e 0x1654561401786b2 0xc63028ba48053)) (q (w 0x239a025c56909e1 0xe641cb88a713b6 0xc617b803080af 0xc4202dc0f90c31) (w 0x29d202fc29b0532 0x130c1d6407f83f6 0x133438840818b96 0x25600381088107))) (q (q (w 0x165404fc4c30e01 0x11ba053c5cb0ba2 0x15840538a1f0ada 0x52451740a7814e) (w 0x146c05340af8d46 0x2fe1d88426814f 0x56a062c2fd02b1 0x10b416740c981aa)) (q (w 0xb9c1d840cb81aa 0x3364d182191432 0x33e50982e51455 0x3760a486a30a31) (w 0x143a073c6010b81 0x3a634f84db0a3e 0x1a6c29281371585 0x147426d850e8223)))) (q (q (q (w 0x10dc27741258d36 0x56e234846a829f 0x1aca0bac0750995 0x11344dd4183842e) (w 0xc2c0a1834c830b 0xbc45da41998d46 0x69e07e8a588337 0xdd20d6c0fd1765)) (q (w 0x161c49841b185c2 0x71607c895c8377 0x2520e6c69f0a25 0xa6c20740958016) (w 0x244c56f81c683b7 0x7ee25b8736838f 0x1e12103c0e10d95 0x2442104c6f70ece))) (q (q (w 0x124c0d04223826e 0xdf415282a08343 0xd4405581de84a3 0x2362055c3090322) (w 0x44c5ec425394ba 0x58c16e810d821a 0x217c3e487550822 0x44e0fb863510c6)) (q (w 0x1212ac07313e9 0x11d4498400585c2 0x104420686e5056e 0x2cd212cc7951612) (w 0x2dec4ce426b81be 0x4cc174427387ae 0x71e34681c68267 0xcdc20e803f0dc1))))) (q (q (q (q (w 0x1ea408e8aa311fe 0x16fa01fc85f0eaa 0x9f623985bd16d6 0x174a129c6a504a5) (w 0x166c057428f8d02 0x4462cf8110815f 0x1082148c22518e5 0x19ec5d842958d2e)) (q (w 0xa7e0a484d6852f 0x712029c4e100a5 0x1a5c55b41c58a52 0xa8e33d84e48543) (w 0x94a00bc139002d 0x85c4d440e381c6 0xaa637c85388273 0x46a0d0c6930341))) (q (q (w 0x364612411b8876 0x93e33e824e8557 0x14f2156c6fd14bd 0x19e437f42b38dfa) (w 0xb3e33a83b6856b 0x2352089c0730225 0x130c25942e592b6 0x1b1429886de85d3)) (q (w 0x9fe583827e8603 0xc6e33d83a50a2d 0xc762cd86371439 0x15fa171c4cf05c5) (w 0x52c562434f870e 0xde61b186ba86eb 0x152a1bec5970cad 0x24ba1bfc1930aca)))) (q (q (q (w 0xe4e33b89790736 0x24521cdc0750019 0xaca1d6c4dd0ac2 0x9459742b387b6) (w 0x9634480ff034e 0x176a07fc21d0265 0x196459741338caa 0x1aa44ac807e8767)) (q (w 0x17fa03fc3db0d22 0x1f921dbcab5021e 0xe2c0b243c38b0e 0x1b9c208415f82be) (w 0xe2e16e839d0c1e 0xac6158848d0c2d 0x9ea1e4c6090c51 0x10d4277427b8876))) (q (q (w 0x67e177819e87a3 0x1c1c62f85a903c1 0x26521ebc83d0e26 0x156449643e78116) (w 0x3d607a83c087f3 0x17021ffc65b0de5 0x11d436d440184b2 0x1402201c5550b72)) (q (w 0x188459e4407822e 0x1bc0fa84a0882f 0x13e257804e83eb 0x9743d4877d04fd) (w 0x10764d988c084ff 0x10863428b3b0319 0x1cc21dfc3bf1181 0x146c32e4425821e)))))) (q (q (q (q (q (w 0x7940d58710886b 0x27720f2c0a1042e 0x1ecc1d8444b8ad2 0xf42226c2170356) (w 0x4ec0c244538ada 0x31617f80c4830b 0xbfe181835515c9 0x30d414282a314d1)) (q (w 0xd563aa877d0e42 0x116e18d898504d5 0x172a1bfc59706fd 0x13ba230c2330ae2) (w 0x8fe2a686d9047e 0x1196344818713dd 0x78e0f184b103bd 0x23021a9c3531181))) (q (q (w 0x1141a34469947a 0xeac460446b808e 0x13d422b85ba8757 0x195433385490706) (w 0xec451a41b7836e 0xe0e10c82e70b66 0x2eaa1d8c01511b1 0x249c1eb445781c2)) (q (w 0x8fa1ebc0e101b2 0x208c53d8b6701aa 0xe743c4423f8492 0x11f634085f088f7) (w 0x253c4f544818a4e 0x153415a448d8492 0xfb4521448f891a 0x119c1eb815e8923)))) (q (q (q (w 0x11cc2a784b70fca 0x240a0afc5bd0b7e 0x9ec1b981570c9a 0x1ddc5d68ba50a9e) (w 0x253c41182b512e6 0x92433e87c10f86 0x15f42ec43d780e6 0x124e4c78b7488e7)) (q (w 0x2faa000c0011181 0x2440e8449987de 0x86c2378b630aea 0x246c46f409186fe) (w 0x23620e8c6070d32 0xd7430385f50072 0x239c4658681140a 0x163414640398b6e))) (q (q (w 0xdcc579893104fa 0x207c5d685550a9e 0x253c15a87030f8e 0x1d343a887530eaa) (w 0x8441cc86fb0cf6 0x2f321b9c073092e 0x1cc31883198632 0xadc086828c893b)) (q (w 0x1f145d68af30822 0x12743ba8703129e 0x3640708373068a 0x8440398497070a) (w 0x92419f86fb0732 0x1a0450281d10bd2 0x17d446080390cf6 0x2a1c28e86071196))))) (q (q (q (q (w 0x1a04543888f0d02 0x28141ae8896821b 0x2eb219fc8cb0d02 0xadc1468775129e) (w 0x17e45798411093a 0x1cc1b9849707ae 0x19ec2f482490daa 0x23041cc86fb021a)) (q (w 0x84401c86070bea 0x1a04502835b11aa 0xf5e0e8833f1196 0x230412483730689) (w 0x45c01c88cb0bea 0xcfc1eb81f9021a 0xd6c46a860703a2 0xe64658681140a))) (q (q (w 0x17da017c3a9005d 0x2d32036c06d05c2 0xaf2086c2f70492 0x9fc1aa41d18b0a) (w 0x1cca15ec67b05ee 0x2f9422f82930976 0xaf43ef87fb1052 0xaec14e80d901c2)) (q (w 0x1cc17b86970492 0x14d219fc67b023a 0x191436f43558642 0x136c28e84ec86e7) (w 0xa0c39943d78d02 0xaec19f8293085e 0x38406c80d505ee 0x20a43fd867d053a)))) (q (q (q (w 0x1a5c0398249057a 0x83c4834283823a 0x21cc442858509a6 0x31144c984b5098e) (w 0xa0c2b4857b08de 0x38415e87df04f6 0xa7447388a701b2 0x92434b80270576)) (q (w 0x1cc08e82f70cfa 0x9d446088d911be 0x281455d89911236 0xe434c83fb0c0e) (w 0x97416f42758d02 0x1e044988bed010a 0xe2c0eb8b0908ee 0x23f43ed881f0cf2))) (q (q (w 0x1d343a8875511ce 0x1a5c0398345004e 0x129c08e82110236 0xe340428b9a8507) (w 0x9143c08b7317da 0x1c0c3e381d70aaa 0x9c3a8875311ce 0x46c03983450506)) (q (w 0x1a5c2538211023a 0x236446f88970237 0x181c4c8891b13d2 0x9d446a80390d32) (w 0xbe017848a8073 0x75e23783a907a1 0x4a609484410a01 0x31619d80c5066d)))))))) (q (q (q (q (q (q (q (w 0x102a13ac68306f1 0x614006428385ee 0x1194460429381da 0x11e02383ca8577) (w 0x12a15ec13715ad 0x8740ba404b89ba 0x10ec47b827a82eb 0x1cc24942df8b12)) (q (w 0x2dd40aa833c866f 0x1dd43b9894f11f2 0x55603982f70c62 0x135438581c10315) (w 0xa7412385771312 0x1e0c3c382c90eb6 0xcf412e8b7d11ea 0xbdc08e869711f2))) (q (q (w 0xbdc18d867b0546 0x2a4c16487828317 0x28220e0c2f70546 0xef4460429d8d36) (w 0xcfe1b088c08593 0x8221b0c52707c9 0x7ce2ac81f30b16 0x5821bcc137138d)) (q (w 0x7d2034c06901c2 0x17721c5c691022a 0x22c42c80b30092 0xc0412c40b3809e) (w 0xef627f88c084b3 0x27c2082c1051181 0x13244b143cb8b32 0xf9633d871687a3)))) (q (q (q (w 0x23021e0c21d0781 0x3f42294307860e 0xd7c460440b8a52 0x80c06f839486bf) (w 0xe9413488c0872b 0xf1e1e388c084d3 0x23021b1c3631181 0xebc46043298652)) (q (w 0xeee1dd88c0875f 0x422195c32b1181 0x4044604109861a 0x3be07788c08203) (w 0x2302079c0f31181 0x1a244604107820e 0xc0e18188c088a7 0x2302182c3051181))) (q (q (w 0xc341b743b5876a 0xdae186836a86df 0x23021b4c30d06d1 0x26bc460445f92ce) (w 0x11de4e488c088cb 0x2302249c9b51181 0x28e4460449792ea 0x128e51b88c0893b)) (q (w 0x2302252ca711181 0x1c7c460415182a2 0x12ae55088c08953 0x2302256cad31181) (w 0x1c9c460449b8936 0xb0e16188c0895f 0x2302258c7091181 0x3ac4604187830e))))) (q (q (q (q (w 0x12ce3b188c081d7 0x2302260cb2d1181 0xc3458c44cb95ca 0x135e4a088c089ab) (w 0xf3a07dc0fb1181 0x1d5c46043cf861a 0x3de07b88c089cb 0x230220dc41b1181)) (q (w 0x2c7c460430f861e 0x13a618685ae89cf 0x2227bcbdf1181 0xc3404a4009861a) (w 0xeb61d688c0812b 0x2302099c1331181 0x9446043b38766 0xbfe17f88c0804b))) (q (q (w 0x2302186c30d136d 0x2acc460427584ea 0x141663586aa89ff 0x2252135c06f04d5) (w 0x3842c941ed83da 0xc141da832a8a13 0x142e2a18196876b 0x1c3a23dc38d08f5)) (q (w 0x2d92031c15900c6 0x14364598b771522 0x143e32986630651 0x98613081230679) (w 0x9d219ec243179d 0x122a13ac3630a1e 0xc1c4e1436389be 0x1c841248bac860f)))) (q (q (q (w 0x89c18744df90be 0x144e32486dc861f 0x237a28acb2312a5 0x137423745179616) (w 0x9a61c3826889bb 0x6e228cc57b0e19 0x1142298c0890202 0x1a6c290829d00a6)) (q (w 0x76e0ed886280a7 0x14e01c846d00a5 0x96624a839904b1 0xa76557893b125d) (w 0x2362228c09d11b1 0xd845b74027804e 0x295a1b0c02711ca 0x18cc31786090c3e))) (q (q (w 0x1bc426485d1083e 0x146c2af85730c26 0x1a9404e88d909b6 0x18c3c3436186c2) (w 0x1a142b7856280c7 0x11b626e84f4883f 0x2b12264c3df1219 0x13760a5826d07ea)) (q (w 0x6ee13e81fb0375 0x100213ec69112a5 0x215447e885f0f92 0x237a200c85d102a) (w 0xd7c24581a70fa6 0x136c28f875f08a6 0x142c07541a791b2 0x61c00682c9075e)))))) (q (q (q (q (q (w 0xde424e84d708a6 0x3ae3af835f0a3e 0x150427283bf0b01 0x8e40248511101e) (w 0x4ec3e6817b12fe 0x121428f875f06be 0x3aa0c3c4d7093a 0x3ae1af8187004a)) (q (w 0xde6442802d114d 0xde2075c51f01d5 0xebe1158379846a 0x232a075c0eb11b1) (w 0x117c12585411372 0x114c26b851f09b6 0x5fa125c6cf0b4e 0xd7c28f845f06f2))) (q (q (w 0x3ac3af824b0d22 0xaea075c1a711b2 0xd7c3af851f030e 0x236407588e7077e) (w 0x3ae46c84b311ca 0x13da0bfc2351745 0xc26541878006 0x3ac27c815106be)) (q (w 0x8e41af81790f9a 0xbc40ee842882a3 0xd7c0bc81511686 0x1e20a8c5290472) (w 0x1f4c29480250f9a 0x960a8823906be 0x22b444f81ef10f9 0x1564104415196c2)))) (q (q (q (w 0x232c453855711ca 0xb0c46f8b5d0e72 0xb2407584f906be 0x940c383bf11ce) (w 0xfac1738428834f 0xeec1af821f083a 0x49c3e741dd830e 0x232c45388b50ab2)) (q (w 0xe1c07584f916ba 0x145c47386730592 0x7740a888df077e 0x61c1648025034e) (w 0x239407584f911ae 0xc17f40258e72 0x963af802501d7 0x9c0a8c365128d))) (q (q (w 0x2bc4031418791ce 0x1c41c8877d04fe 0xc4418812100d6 0xbdc2158b570682) (w 0x183c12482630d2a 0x5c2c840639042 0x69e32582b880d7 0xfec2f880631195)) (q (w 0xe44718187004a 0x2362031c6810a56 0x239a031c06302a2 0x2db401683e906ce) (w 0x26e402889fb068e 0x221446f80e30d46 0x18c47288cb114e 0x8e409d817f12fe))))) (q (q (q (q (w 0x2e4c006813b02fa 0x92414e402d8446 0x54658a887480a3 0x2392028c0510049) (w 0x354028417f80c6 0xb40bf813b02f6 0xe5415b8810805b 0xd43e48721081a)) (q (w 0x145428287fd10be 0x37c1cb86770d56 0x14600c8256806b 0x7dc09dc0eb112d) (w 0x80c453417f916a 0x6d2075c0eb112e 0x6d2077c18f01de 0xa442374187820a))) (q (q (w 0x6e4046800d028a 0x14c40c38193020a 0x4140dc40ef81de 0x3be0778c090116) (w 0x16742cb808d08dd 0x30240f280a105c6 0x51626783c70926 0x3ac0a2857101dd)) (q (w 0x4ec106888503d6 0x5fc09d821111be 0x28cc48b8b0e81d7 0x1082077cb5f1196) (w 0x15f4084413b8afa 0x426342877b09da 0x3d20a2c6911215 0x8a440640f58452)))) (q (q (q (w 0x61e08181d682ff 0x13fa0c9c67b1759 0x1a441a141b588a6 0x33e11780ce83af) (w 0x11320eec237089d 0x19f41b841e59342 0x186348806083df 0x2aa104c68f0515)) (q (w 0x83403640ab87e6 0x836123857680db 0x6e2111c23f091d 0xa6c01b41b7836e) (w 0xde3488a61081a 0x2bc2117c54f1511 0xe2c3a081c905fa 0x726356885f0f52))) (q (q (w 0x8fe42f872112f1 0x1bdc25f82890d4d 0x123c42a424b8ce6 0x25c15342578d52) (w 0x100204bc2850502 0x125442a88fd0602 0xa1642e88150b82 0x71c26984451091)) (q (w 0x2d2c21f895f057e 0x81444a41c791ea 0xa2e158862e8513 0x2f32148c4530655) (w 0x4c61e429d9786 0x254c01a851510be 0x2a4a009c0df072e 0x10c05c40358732))))))) (q (q (q (q (q (q (w 0x40c09f4043817a 0x8e011807a817b 0x15c42948387168d 0x3b45eb407b81f2) (w 0x2e040d1817c827f 0x4be097813e8347 0x4fe0d1846b0019 0x136c40789fb0081)) (q (w 0xec5e640418d46 0x93c0b082fb1732 0x1c843aa824916ea 0x266403988551046) (w 0xc5a01dc85f0efa 0x95a0d1c0d905f6 0x93e33a83990df2 0x4320c0c3db0301))) (q (q (w 0x4f402042578baa 0x21b41b982b88083 0xa9e3cb872112be 0xb215cc7bb101d) (w 0x136c1ac80070f6a 0x13bc0d68436805b 0x317215dc15b16da 0x259426e42bf823e)) (q (w 0x121c04a85a518c6 0x122c4fd8437090a 0x1c0a58a8d0212 0x1a0426d869b0016) (w 0x40c00640078fde 0xae2005c47318e2 0x124407410989b6 0xe426d82c50297)))) (q (q (q (w 0x1140a542b98d36 0x50c5078198808b 0x1df44c3414b8616 0x10ac01883fd1062) (w 0x24ba018c2630a6e 0x83200dc01d0036 0x1ea449f8a930722 0x7613e885f0e42)) (q (w 0x2bc2161c39118f9 0x5644c3828100ba 0xe841c7839301b6 0x2c6c1248b7504fe) (w 0xbdc39084190efa 0x19dc11f8aae80bb 0x283402e885e81b7 0x232c5af8a9f114e))) (q (q (w 0x145c1d888d5004a 0x285a02ec8df0dfa 0x136c28f89b90fde 0x174598813d0d46) (w 0x237c37e88d50762 0x19dc193405d8a2e 0xac0db423f80e6 0x31d42be813b0e5a)) (q (w 0x37c453818d078a 0x184445a402b81aa 0x4ee10281f9114e 0x182c124802b059d) (w 0x145c37e88d518ea 0x63646f805d112e 0x63445380df047d 0x145c02e88970276))))) (q (q (q (q (w 0x446f86fd11aa 0x17444b8517002a 0xb845c3405d91be 0xbcc317418d80e2) (w 0x2da0dbc62308b2 0x126c11e800d008a 0xb441e782c70982 0x166c0d783c90c46)) (q (w 0xf440a0848907e2 0xf2c2af872d1286 0x294c26d86a50a1a 0x146c5b28b770ade) (w 0x2de02e801511b2 0xa4e28d84db0525 0x18bc30f823f0835 0xa4c11e8897033e))) (q (q (w 0x1cb437586cd01aa 0x17440d781eb0d0a 0x171c2cd8a53083e 0x2d945bb80b71286) (w 0x5446c856f0a36 0x5602e836100ba 0xdec22e81a1038d 0x257c03987dd05b6)) (q (w 0x214c42e882311ea 0x2de2ea843f10aa 0x2fa11ec01505c9 0x14a455840bf8466) (w 0xa4e00a88e6847f 0x232c44b8409114d 0x1ab442f87210526 0x308a162cb790cee)))) (q (q (q (w 0x238c44b8885087e 0x221c28d84b511b2 0xb142b884611516 0x174356885d0fba) (w 0xb1e33b8b79047a 0x1654167c14108dd 0x202168c51b0b32 0x14a411c823f0282)) (q (w 0xdf450f846e8103 0x8fe28d8227063a 0x8f402e8081058d 0x10fc0d388ec858f) (w 0x214c47a895f11c6 0x8e416241a7955e 0x69c46c82d10466 0x160c465823d00ba))) (q (q (w 0x72445a41a7858e 0x51c11f82670532 0x1df44af88d91536 0x214c20282630f52) (w 0x19cc35688e310be 0x2de402e80730526 0x8f40d38025112e 0x277c18a41479196)) (q (w 0x23b4280864f0216 0x217c429872111ea 0x160c46c843f161e 0x8e4040826900d6) (w 0x225c5ee852906b2 0xcbc5bc823d00ba 0xa4c4718677028e 0x134c284884280d7)))))) (q (q (q (q (q (w 0x1b8a0d3c8ed0c9e 0xc6c0ea86490bbe 0x2e542a688a7074a 0x6840d385830b9a) (w 0x11540438471096a 0x17405388d9087e 0x1c8414988e30cee 0x23d442a88fd10be)) (q (w 0x21743ee885312be 0x69e5bc806b161e 0x7ac1198579039d 0x17433b806b034e) (w 0x73a035cb79047a 0x114c001832901aa 0xa4c339846903d6 0x941a98303112e))) (q (q (w 0x8f45bc814700d6 0x51e1be8c1080d7 0xc2402c8abf1605 0x4fc16a85b31712) (w 0x8e409783590852 0xe4c03d88a6825f 0xa541f0820d01b6 0x1ea413884c90252)) (q (w 0x214c47a885f0e42 0x3114317407b961e 0xabc24685610b86 0xe9451283e904a2) (w 0x232c5ee8359025e 0x217c42a877d00f6 0x94c0a388b5161e 0x29c0a0858311b2)))) (q (q (q (w 0x8e414985290102 0x1ac11e805d112e 0xd44081809080f7 0x1994336866b001a) (w 0xb4c16580a9014a 0x275c05f861f04de 0x2a0a048c3ef0d42 0x22d41c580ef0386)) (q (w 0xc6c4538233019a 0x2c3c17b885f0e42 0x1a945af88cb06d6 0x54c33b823d00ba) (w 0x2f32052c29300f6 0x160c28084410492 0x7d406c8885110e 0x22d408b806902c2))) (q (q (w 0x17a411e80910ae2 0xcbc039867700d6 0x1df43aa88d9014a 0x2c3c42988f510be) (w 0x1ec02e80a704a6 0x37c5f1803a8153 0x1c8405488a7017f 0x29c1298b0f10be)) (q (w 0x294197807b00ba 0x3541c188b48153 0x229c0b081f50ae2 0x1d541a8826b0216) (w 0x2c3c54d885f04b6 0xfa418480a704a6 0xb5417685b30386 0x19dc11e805d0152))))) (q (q (q (q (w 0x294350807b00e6 0x190c02a40a580d6 0x229c44280df08b6 0x2940f582330476) (w 0x19dc03d829300e6 0x17203dc23d00ba 0x129401f40a5814e 0x23644be84530006)) (q (w 0xb2421383d3014a 0x1d543d488cb114e 0x11a45af86ad10be 0x9444b82930ce6) (w 0x129201fc23d00f6 0x66a052c42707a6 0x107430f87110562 0x22d444284cf014a))) (q (q (w 0x18e44be843302c6 0x114c05388d9023a 0x1ac00a803f0006 0x1d543d488cb00e6) (w 0x11a45af86ad10be 0x225c02e82930ce6 0x5611e807b004a 0x16cc16681050769)) (q (w 0x55c12082e7083a 0x1ab442f877d05aa 0xe2c45a83eb16be 0x19cc01288970386) (w 0xbb403d84691196 0xfe149823d002a 0x8040e780d50521 0xc14120803f114e)))) (q (q (q (w 0x16cc0e18157083a 0x1df400a82d505ce 0x11a45af86ad10be 0x8f403d8025112e) (w 0x119200ac2930ce6 0x124420e800308a6 0xe2c46583530606 0x89c11d88b5110a)) (q (w 0x225c1498673002a 0x174035807b004a 0x45401b4015847a 0x17ba01bc01507b6) (w 0x80c009403f896e 0xde0fb80368027 0x218a02ec0a308dd 0x1ae00a82ad117e))) (q (q (w 0x9740a282bf0505 0x98400a89e107b6 0x1ee34882f70f52 0x2a60808a490655) (w 0x6ea066c1370781 0x212c09f40ef9772 0xa84072801c8203 0x254c42f87a905ee)) (q (w 0x72081c68f002a 0xe1c06d41299796 0xf4c0eb842704ee 0x36e16a8271024e) (w 0xcd42fe812b1535 0x35c139412b8d1e 0x4fe17b82a2825f 0x1ff20cdc39115b1))))))))) (q (q (q (q (q (q (q (q (w 0x69e00a82dd073a 0x1c843d483990381 0x12e20ddc3d907aa 0x4ac0e887810b12) (w 0xe341ec8bed0f06 0xb8438c8ba1097a 0x23d442f877d0f92 0x18d442e881510a6)) (q (w 0x84c34881a7002a 0x69e1cc82828257 0xde01b863b0649 0xe7c29985590509) (w 0x54105885d102a 0x3420e4c6770383 0x69a068c015076e 0x24c44a41bb8376))) (q (q (w 0x1aa049c073002a 0xb74087870f17da 0x8440498345007a 0x217c39085090eaa) (w 0x19dc17b80150c6a 0x1ae05980dc807b 0x11ea049c0670225 0x21404d840f07ba)) (q (w 0xa1c0fd84670f02 0x2ee442f87c9045e 0x5431a885d102a 0x18603080d0810b) (w 0x294204dc0fd0019 0x114c26d851f0ebe 0x2ae402e80ba8167 0x20c237405d842e)))) (q (q (q (w 0x60c0ef85a10356 0xee41e683f50142 0x20e2b582170292 0x28c1f385a118a1) (w 0x28610b8149098e 0x42205dc66907fd 0x262a04ac4e9012a 0xe12068c249082a)) (q (w 0x176406a80730492 0x153447282110732 0x228407c889281fb 0x176421680d501a2) (w 0x3f401c839907ae 0x3f62a6855911ca 0x3fe07f817f0019 0x2394087c03911c5))) (q (q (w 0xe1c2bf88e68227 0x10b406a843701a2 0xf5c28e85d9124a 0x2a0bfc54d09b6) (w 0x5fc0894007800e 0x1a005c0fd11ca 0x249404a40078a3a 0xe426d851d0bb2)) (q (w 0x3f62a680958d36 0x35408684fd01a1 0x17541eb85d9085a 0x14941fd867f18a6) (w 0x10b406a80d0821b 0x20240bfc3d70bb2 0x153400580fd021a 0x342005c11311ca))))) (q (q (q (q (w 0x10b421b80d5069e 0xf5c28e85d9124a 0x153401c88e309b6 0x8c4058887e821b) (w 0x236c3cd80a70e06 0x35412480d10622 0xe41eb85d9085a 0x434058c8e70732)) (q (w 0x60a005c00b0a9a 0x85c270859f00d6 0x238c1cb817e80d7 0x15340058039114e) (w 0x14340d780a68017 0x2c47240d194a6 0x262c039849e8017 0x26421680d5021b))) (q (q (w 0x153446783d70bb2 0x95c46540998072 0xf5c216803911c6 0x15342ec80d50be2) (w 0x115a0bfc51d0d02 0x2620d5c43d0886 0x95c445409982fe 0x1a0421680d50be2)) (q (w 0x22341eb851d0bb2 0x2c2a680991126 0x6ca04cc8df0072 0x3c40c787a103ca) (w 0x64c04b40f18432 0x26604c88e482ff 0xf5a07ec0fd11c9 0x1744510846f08fe)))) (q (q (q (w 0x148407e8233167e 0x235404c854d11ca 0x2c46a40998016 0x2e04c88e500c6) (w 0x2661c883a30f05 0x207c2de82590b81 0x1d4c3aa88fd0f8e 0xdaa07ec67b0e9a)) (q (w 0x63e4ec83e307de 0x374337804d1589 0x166c0c1404d809e 0x13602681e681bb) (w 0x26720c1c2f716e9 0x13208fc123023e 0xac19b404d8292 0x98c17b815511ce))) (q (q (w 0xcda091c8970d2a 0x1cc0aa83a70196 0x92434a826305ee 0x48c33d88970197) (w 0x232a087c8e5021e 0x43c472851d08fa 0x2e643818998821f 0xcdc218829b0ea2)) (q (w 0x4341c2818902ca 0x2352086c0730492 0x1d4c31f410f821e 0x4e2091c79d0ef2) (w 0x1ae2cf806b05de 0x42c37d80fd0689 0xbc00389fb11ce 0x178c06a88cb114e)))))) (q (q (q (q (q (w 0x1cc086867d0196 0x136c28e868111c6 0x2c472869b0072 0x1e08782110b4e) (w 0xbe068856f0129 0x2c647285710161 0x171406f812303a9 0x239c0588095114e)) (q (w 0x29c017824903d6 0x43c47288df00e6 0x27ec29a4007800e 0x1e0038896805f) (w 0xd7462d81d30081 0x25603188d48083 0x12241e780b5036d 0x120c0b884ed0de2))) (q (q (w 0xe44918b490c26 0x1a0452880f900c6 0x133403e81748163 0x226c43c820b0352) (w 0xd415388e280fb 0x1f0438e871900fa 0x19ec37d83e510d6 0x2c4020880911ce)) (q (w 0x11bc52880d501f2 0xae44fd8439009e 0x1a043bc880f0212 0x149434d803909b6) (w 0x1060888137012a 0x238c46581811169 0x10404a8039051e 0x59c0b8802e8083)))) (q (q (q (w 0x1a6c02980a71402 0x237c34084db0a4a 0x2c47280070082 0x6440f180aa800f) (w 0x8641f782f10b66 0x210c32582da8017 0x208c47a858f0a06 0x11045e687750ee6)) (q (w 0x10603981170876 0x253c47a81e90629 0x13e0b0874d0e96 0x2b2029c0ed0135) (w 0xa9404588590086 0x260dc800909aa 0x18e46a8063112d 0x1f60f08a8f0a0d))) (q (q (w 0x11ba04ac00711b1 0x5041be81471436 0x1ba4089409b8a4e 0x86c04d40ab812a) (w 0xd043b6804e8137 0x23941ad80730cfa 0xcbc04a8b21153a 0x22943cb404f8156)) (q (w 0x210416f8ba50c36 0xd24103810b05ea 0x96c12f8265068e 0xd6c54e804f0682) (w 0x2ac34e832f11aa 0x44c590843f00e6 0x2892027c8e5012a 0x2b60f588d506b6))))) (q (q (q (q (w 0x2c646a802b11cd 0x13c1c380ad021a 0x13e08988e50156 0xc2427185b30aa1) (w 0x2a741a383490216 0x235434e832f06b6 0x2ac039834104b6 0x2540898b2111ca)) (q (w 0x120446f404f809e 0x13c46a88e50156 0x9145cc8ba4809f 0x1cba055c77d0e42) (w 0x2ac3ef883104f6 0x1c4c387884917ee 0xaac12f826501c2 0x9242ea8341021a))) (q (q (w 0x13c10880730cfa 0x254089843f0d26 0x45c0fb807c8157 0x149c2b8809b116a) (w 0x23942f188df114e 0x10fc0558073009e 0x2392027c0950226 0x232a031c04f00c6)) (q (w 0x1c46c828f0062 0x13c44b803911c6 0x2e5a003c06311ca 0x32018c33b03a2) (w 0x160c196404f86c6 0x37c14440638ed6 0x307a03ec007002a 0x2ee45bd815f01b2)))) (q (q (q (w 0x217c3aa8067112a 0x5431a885d102a 0x91c5e34095800e 0x117442184670882) (w 0x16b42da85550a9e 0x214c47a885f0efa 0x21743ee827b0d1e 0x1cc00380150c6a)) (q (w 0x10e4407409b812a 0x10b40b082550216 0x146c5298b6501aa 0x2ae34f8073002a) (w 0x4a056c09d11cd 0x62a009c007002a 0x214c42f872109be 0x19dc00a868f0d56))) (q (q (w 0x93401d40b5800e 0x1a3c355885f0e42 0x2d40038677002a 0x83c25f80628197) (w 0x1cc033831880c7 0x68c3be89990eaa 0x217c39086770492 0x19e00380150c6a)) (q (w 0x21d43438323031d 0x34600386a51132 0x15f45f7836707d1 0x2ea068c68501a2) (w 0x1fb41a680830c2a 0x1cfc455887b0afa 0x83c068836f1202 0x96c03381eb03f2))))))) (q (q (q (q (q (q (w 0x1c843be86a51332 0x1a7c00a863510be 0x1f603e832f000e 0x18d442f8721017d) (w 0x2352041c007002a 0x5401e89b10056 0x84403e402b800e 0x237c01588cb00ce)) (q (w 0xae46c88e711c6 0x18d442f87550155 0xac46c8007002a 0xa72015c8e311ce) (w 0x2b4015403d8c9e 0x1dfc0e5402b800e 0x2054037806280fb 0x9240bf406390ba))) (q (q (w 0x236434f84db00c6 0x217c390877d00e6 0x18d442a88fd1046 0x7b2037c007002a) (w 0x2ae003801501be 0x229c05dc233014d 0x237c11f88b50156 0xac46a88d900de)) (q (w 0x1a440dd406f91c6 0x2ae0038677002a 0x2ac46f821100cd 0x1c00a863510be) (w 0x217c05588cb015e 0x1c45a80150c6a 0x19e015806f11b2 0x1d5403381f70125)))) (q (q (q (w 0x1bc1cc863510be 0x19e0158007002a 0x162c0fc8c6d02c5 0x25a037c1170dea) (w 0x24e00380150492 0x25404d820f0336 0x1df433b88df016a 0x215447e882310be)) (q (w 0x1cc00a868f12a6 0x2560158067000e 0x2441c180bd0015 0x1a8404188a70ae2) (w 0x238c46a88b51196 0x13e401580b5012a 0x924020400b80ce 0x15c44438583080e))) (q (q (w 0x237c45380b5110a 0x217440a806f17fa 0x19dc0fa885311ea 0x45c0b080d900d2) (w 0x1a3c4a9885f0eaa 0x2c0038073002a 0x2e92005c0670056 0x1c3478249007a)) (q (w 0x2d406580e101b2 0x23d4039800b0732 0x217c429877d0e42 0xac033868f12a6) (w 0x1f2005c007002a 0x64c14b819b0a9e 0x1c33b801505f2 0xe2417c87d88057))))) (q (q (q (q (w 0x146c5a2403d800e 0xbdc19c84248083 0x90c02f815680cf 0xd8409d88de80bf) (w 0x30ec049406991aa 0x215447e88230eaa 0x239c161877d00e6 0x217c390889500d2)) (q (w 0x1c33b80150c6a 0x1a405388de80d3 0x5444a81eb11b2 0x14240334069800e) (w 0x19e003867705ee 0x10c0ec80231601 0x216402e846f009a 0x1ac2cd82ef0116))) (q (q (w 0x237c26780dd0142 0x232c46c88a7110a 0x8440fb88b500ce 0x1a40098b29007a) (w 0x5840f5810b00be 0x1ea434685e9112a 0x217c390877d0eaa 0x1c00a800b0c6a)) (q (w 0x29f44cc401380e6 0x5431a885f0efa 0x8e06c80e1000e 0x5431a86770a7d) (w 0x12dc043403d800e 0x15542a7802b0356 0x214c34686770336 0x215447e885f0e42)))) (q (q (q (w 0x5431a885d0fba 0x2c404980d9000e 0xf446586a300c6 0x229c05d84db11be) (w 0x217c3be88d911aa 0x18d442a88fd1046 0x1c06f8073002a 0xe2417c8ba48057)) (q (w 0x217c390802b0046 0x8e00380150c6a 0xa6c05885130625 0x90c19e815705ba) (w 0x1df433b80130046 0x215447e885f0e42 0x1c00a800b0c6a 0x17c01d401380e6))) (q (q (w 0x217c39084050efa 0x8e00380150c6a 0x11c401180e1038d 0x10fc22a80870342) (w 0x23d44af87dd0026 0x2c31a885310ba 0xd2a005c007002a 0x4e35181430616)) (q (w 0x13aa005c00b112d 0x16145d440238aaa 0x5040a380808057 0x2b440dc403b8472) (w 0x10e10e830c807b 0x13628f84db0399 0x54c640829501c9 0x214c47a87a90016)))))) (q (q (q (q (q (w 0xbdc18a83130032 0x9f442f87210cee 0x82200cc007002a 0x19dc00a84bf00ca) (w 0x162c0a8405d800e 0x2c231822b046a 0x22d202fc007002a 0x4dc021406380f6)) (q (w 0x1c6406a88b5110a 0x136c02b86030566 0x1a9400588cb11aa 0x2d7c354885f0f92) (w 0x147c00380150cee 0x32021c00b11be 0x1144fd89d7030e 0x15e351831f09b6))) (q (q (w 0x136c4ed808511cd 0x237c45a81ff0016 0x1b5c4734065800e 0x2db427880678d0a) (w 0x136c4dc89fb0b06 0x237c005813d0d46 0x7fc03288a7000e 0x2a032c8df116a)) (q (w 0x1ae032806981f2 0x21bc42f83dd1349 0x14c07180330d52 0x1c33b801509b6) (w 0xe5c06a800b027a 0x7fc032806b114e 0x5da032c8df116a 0x2c09e821500ae)))) (q (q (q (w 0x15e02188d500ca 0x160c237806714a1 0x1c26d89b913f6 0x82c005813d0d46) (w 0xc7c46f8057114e 0x2c09e88d500ca 0x269202bc0430d46 0x21bc3fe885f056e)) (q (w 0x14c07180330d52 0x1c33b801509b6 0xe5c06a800b027a 0x1a4453820b0067) (w 0x10c46a88df00ae 0x232a021c00b0a3e 0x4dc006800f00c6 0x5e43e6885f0262))) (q (q (w 0x1a945af83690d52 0x148c0038677002a 0x15e0058043045a 0x6b44a1800900f1) (w 0x27dc02289fb0082 0x5dc26d857100b6 0x1a8c005822d0a46 0x2c0218057027a)) (q (w 0x3e40218057015e 0x5419940098016 0x253c5d24041800e 0x1402087c10c86) (w 0x1c4538397002a 0x96c3ba86308083 0x65c1c08351091e 0x1dc006830b01a6))))) (q (q (q (q (w 0x540bb805900ea 0x4f43518029000e 0xcc00582370a46 0x232c0f88041110a) (w 0xe5c33b801511d6 0x148c00388b5114e 0xcc52940418016 0x7c4465804111ce)) (q (w 0x22d4453839711d6 0x148c0038677002a 0xce004800b0086 0xda44658b8f02f1) (w 0x1c00a86a50016 0x8844538397015e 0x148c0048033026e 0x2646a800b0086))) (q (q (w 0x257c42f81ef11c5 0x19dc5af86a910a6 0xce4658007002a 0x27ec02682bb02ed) (w 0x136c0c280530d3e 0x155c4e640418a3e 0x2d2422482bd01d2 0x2a7c34284f10a9a)) (q (w 0x1aa442e881511ce 0x1c00a867716be 0xcc26d818500a6 0x2a021c00b0a3e) (w 0x1160048007075e 0x18343d5803f1261 0x6f406386d30db2 0x2c6c0c18223037e)))) (q (q (q (w 0xf841ef815901de 0x2d3c0a281d7001e 0x22d402280410216 0x217440a88550f52) (w 0x169c005851f0066 0x217c3908043027e 0x5433b8b5f0d52 0x3c403c4041800e)) (q (w 0x1160c383a9001a 0x11445383a51635 0x87c18f89fb02ee 0x240218041026e) (w 0x2d7c354885f0e42 0x1a7c00380150cee 0xcc26d818500a6 0xb3a020c00b0a3e))) (q (q (w 0x2411c869f0052 0x2c28f84db0642 0x102c21a846e8087 0x8e41908043169e) (w 0x147c019800911be 0x232c02084db0016 0x53c0d6817a8067 0x27ec0ad8b6d00a6)) (q (w 0x147c26d89b9005a 0x169c09e86a306b2 0xb601980090016 0xa7c185851f0201) (w 0x237a020c21f07de 0x23c05c402d805a 0x112417589f308de 0x282c0a580130332)))))))) (q (q (q (q (q (q (w 0x5c03c800d098a 0x148c014884b02fa 0x241ac802d0472 0x2c019813d0d46) (w 0xcc1ac813d0082 0x2364004c0090016 0x2422888e68027 0x14a401d4017800e)) (q (w 0x23341cc8b1a805b 0xce42f87210012 0x24a423a84790411 0x75c011803104f2) (w 0x6402887890b12 0xaa40e483d907aa 0x54c0d38399006a 0x23d442a88fd0016))) (q (q (w 0xa84390813f10a6 0x1aa442f87a905ee 0x6600380150cee 0x834325801b0bc9) (w 0xf8414a8a290206 0x49c264858b03e6 0x1ea40058153121a 0x23d4411885f0e42)) (q (w 0x1aa442a803310a6 0x235c00b80150cee 0x8e00480070d4a 0x6c008805d012d) (w 0x64c04c801f0bfa 0x92458d818304fe 0xbdc411877d0f52 0x217c3908023027e)))) (q (q (q (w 0x215447e80330032 0x5c00a86770d52 0x2400386a511ae 0x10c45e180e48023) (w 0x2014188864f05f6 0x2c0a98249174a 0x217c390877d10aa 0x19dc354885311ea)) (q (w 0x72400cc007002a 0x4446288c30732 0x2435288d70d52 0x1c00a80170cee) (w 0x14a412780068023 0x235c46a800b11be 0x4400380170d4a 0x7f425c40118012))) (q (q (w 0x2f2c2018af11262 0xa540ac8647003a 0xf840eb81d10a06 0x243409384c90b16) (w 0x215447e877d0f52 0x217440a885311ea 0x1aa442f8721027e 0x8e00380150cee)) (q (w 0x6c5e5805d15e1 0x7c09085fd003a 0x1df43d483910132 0x217c390813f05ee) (w 0x1c00a86770d52 0x1c841248b1b04fe 0x5433b86a910be 0x4c01182f7000e))))) (q (q (q (q (w 0x4a44c4401b87f6 0x214c47a877d052a 0xf842648783024e 0x1c8409f87a9121a) (w 0x5433b86a910be 0x160c040401d800e 0x237c11c80db003a 0x44009800b0036)) (q (w 0x1aa442f87a9002e 0x1a9446b80150cee 0x22d200ec009000e 0x237c00e800b005a) (w 0x235c00b80110036 0x232c00480070d4a 0x112c28c846e8013 0x4c34780188023))) (q (q (w 0x6e00b8399000e 0x21ec00ec05f1319 0x24005858b162a 0x1a3c354885d102a) (w 0x1c00980150cee 0x2c00e88d2803f 0x1aa442e88150012 0x5433b80130d1e)) (q (w 0xb643b8401d800e 0xac5bf86310496 0x69425f8071085e 0x1df4004832f10f6) (w 0x217440a87dd10be 0x19dc009868f0d52 0x22011c007002a 0x2ffc011800b131a)))) (q (q (q (w 0x274005801d003e 0x7600380130036 0x7200fc01b11a9 0x240058359019e) (w 0x289200ec8df003e 0xd6402f8019070e 0x2c46f801d113a 0x1aa442e88150012)) (q (w 0x5433b80130d1e 0xf2004c01b000e 0x1c3478019070e 0x3e402d85710026) (w 0x6c0058009180e 0xe9415a4009914e 0x156433b86a910aa 0x2400b801511be))) (q (q (w 0x6600380130d1e 0x2c00c8529091d 0x21540048017074a 0x19dc009868f0d52) (w 0x2602003c007002a 0xc1a004c0a30042 0xef446c400b800e 0x22009c007114e)) (q (w 0x167446c8885026e 0xe7c47588b510ee 0x541978013033a 0x130c01288d50ce6) (w 0x2600383ad08de 0x30342c189ed0b91 0x197c1ed807f0582 0x14a43398015024e)))))) (q (q (q (w 0x540978894802f 0x640ca89e28033 0x6600a89cb040a 0x6e00385710369) (w 0x8a43e680fb0019 0xca200ec00701f2 0x1c19f401f800e 0x8e00383528043)) (q (w 0x412015c0070655 0x1c079402d800e 0xce00381068063 0xc0a01ac00708a5) (w 0x1c23b403b800e 0x1060038492807b 0x1072021c007092d 0x1c2344045800e))) (q (q (w 0x14600384a2809b 0x12aa029c0070951 0x1c2564057800e 0x16e003849a80b3) (w 0x202ec00706ed 0x1c2574001800e 0x18e00384b080bf 0x3da032c00709ad)) (q (w 0x1c26c4067800e 0x1ae00383bc80d3 0x4ca037c00709cd 0x1c1d94071800e) (w 0x1de00382fe80eb 0x3cc0070755 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510264345),(1,165),(2,11806492736650255507473),(3,53),(4,557134678540488172827285315600),(5,716158662482231443),(8,62266616406588479379767441),(9,15100198940),(10,1056889),(11,4564057190123993394843870925611039),(12,871594417076511744885665275929),(13,123709555359901),(14,7969822188495894102161),(15,1098979476094877844),(16,16711688377),(17,12953526455),(18,12953264180),(19,2072790),(20,9076811514592278274198),(21,1098981675118133396),(22,1286293),(23,609140251847156899498496802964),(24,1220755),(25,1220741),(26,245),(27,792375321358307036028039585817),(28,2040039),(29,1499315),(30,136901815623844),(31,12987084341976316370975),(32,12685000861),(33,136901479923860),(34,12953559214),(35,74357719596926305678991495),(37,1098998720098443412),(38,12953510048),(39,1098997066267410564),(40,124806919127188),(41,139101174423716),(42,36574359997379078627950600),(43,1098984424568447140),(44,990907379360202909),(45,1769619),(46,2324532975707915386898),(47,101167016558749),(48,1002816061093165560343724007449),(49,136901949841543),(50,14765711513),(51,828757999954927769),(52,1220632),(53,15101255837),(54,4722659249832451031057),(55,16711876791),(56,138001058660500),(58,116010826104980),(59,12282265753),(60,12953510045),(78,16979533911),(79,15101280465),(82,28319315176929692467195283245211746267193673981973),(83,15101255840),(84,604181237028121879175312220212),(86,8322490455),(89,118211258556468),(91,13909408048057789636633),(97,7674764377299790995598),(98,93696104730988572913614852),(100,10330847735215691055112),(102,65289927075298133866061957),(115,4722911471757045661728),(117,100609676443681),(122,7969700589106730508421),(127,455609995051316395033664569489),(140,529886093996248542824014250016),(141,436896996973273113),(143,1787959290716413956),(146,136904097587398),(149,309521584107469933354905165841),(150,87421443301508),(154,122113314273781210880933917),(166,4990022473165680938130737479221394),(174,126449676115993),(180,37222724788103240020365959704943403144),(195,981903479848280197),(198,1333122118913024017),(207,12483698833),(216,3800344566895902597128),(224,113945870729696560200294429),(225,12953460752),(226,1013396238090027144),(229,1022576255735509609116017770533),(231,4464643554367563309076),(237,96718788480624496822558752),(238,73752777022201589549637765),(290,162732083355656),(297,14362288247),(298,576527277455081497),(313,119996218165263984652132370),(314,9187451416397091078196),(325,1135037961941155981),(326,2324550991755692310558),(328,846774597487591476),(356,106115556941876),(357,74357461319992923332534415),(369,8301823051074750234764),(372,8781663611061588770958),(391,1013416031379775540),(408,316932297389292586809755336712),(426,604184562939365055635362824340),(427,136905773998105),(432,16980385985),(442,7932955736241568268423),(447,9224385467181551575197),(461,689131017068421252),(468,14832746653),(470,123709756219444),(474,9002853371271070253108),(480,65287861012938631364616325),(481,14610258207773857251359),(497,869299194304913553),(508,106390195055573522123563033),(517,123708816695429),(523,36574286124864630124109855),(529,1261055728781877273),(533,196819494297655),(537,1261023840260243473),(547,999917878961684551),(566,9003002013151672172692),(576,136904298733751),(581,1098997070428274820),(588,7121271975399778410631),(592,36574359997379078627966984),(595,70925010264129),(601,136903627317300),(608,1139534415212519476),(647,1112490274037334068),(652,7564011834922329342097),(662,7637744768020833730696),(725,4722911436018420973576),(748,136903963369620),(767,4722911436018420989972),(794,25233981561),(796,10330568511489306730504),(798,1540298698364862486),(904,7674633752569565028492),(928,11437274089914821238809),(937,3514649),(938,3547417),(943,10268876852),(958,3547433),(980,3547447),(996,3547457),(1006,3514697),(1034,3514721),(1041,3416421),(1072,14021128847863736574029),(1073,4722911454162846187552),(1146,3383639),(1150,3416445),(1166,68010047062919197062496392),(1179,206716776947830),(1185,14027366532),(1188,65287861030954679141539975),(1199,3383655),(1238,180324605132825),(1253,106390195055573523063087129),(1265,1783478785128718412),(1271,1098997070764212372),(1279,7674633752569565028488),(1280,136905708282040),(1286,25233924151),(1330,11074117764),(1337,7047444454062500708488),(1372,7563957791726800871560),(1412,114852675792886372512571451),(1438,13872496542762679328833),(1455,12214804599),(1508,114852675792886373586313275),(1532,725166961448943632),(1533,53199193144132843315757192),(1547,12987084341976316256273),(1557,8523220018653901873302),(1570,131407143452876),(1597,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xeb203dc0070981 0x1c3af407d800e 0x20600382c880ff 0x9d2041c007061d) (w 0x1c1da4085800e 0x22e00384b2810f 0x92047c0070a1d 0x1c0754025800e)) (q (w 0x24e00380a48123 0x2a204ac0070521 0x1c0594097800e 0x5dc07a839a800f) (w 0x47c062409981f2 0x2861e980628137 0x3601880330019 0x136c03f807d06a9))) (q (q (w 0x26b2018c523006a 0x13c421685c5088e 0x128406a810b13de 0x146c05381eb039e) (w 0x21743ee803509b6 0x1cc00a86750d52 0x29633780588067 0x1fe294807f1239)) (q (w 0x6e404b8a650129 0x17a04ac02d006a 0x25202fc041014a 0x1c4202cc0590cde) (w 0xf8c022861f0516 0x25611384cf05e2 0x2042b8823300b1 0x2960e08b3c812f)))) (q (q (q (w 0x272c1fc886113c5 0x208c47e881504e6 0x217447380d70eaa 0x2742ff885f10aa) (w 0x408e8015141a 0x12ec1e140a9840a 0x76c07385bd0136 0x22d41ed81ff007e)) (q (w 0x3c60b8885019a 0x147c032848b0a9a 0x1ea43e4803509b6 0x24dc42e881510be) (w 0x14b40c3400f802a 0x264027816b0112 0x16c0258949003a 0x104008401d806a))) (q (q (w 0x11b201fc16918f6 0x22426389430752 0xfc1fb8a7313fe 0x2c07f81731572) (w 0x2e0cf801d006a 0x5b4033808917f5 0x74005816f025a 0x2fe44428087033e)) (q (w 0x22d4052812b114e 0x236404e841711ce 0xd45af8675001e 0x225c1fd88cb11be) (w 0x239429580848017 0xc44b80690016 0x2c08d80008017 0x13ca005c8cb11be))))) (q (q (q (q (w 0x131c051866f0186 0x221400885190056 0x83c0168081116a 0x128445381eb03f2) (w 0x239429786750152 0x47434b815d0072 0x225c039800109f2 0x232c00588d5004a)) (q (w 0x2e46f8003006a 0x238c4538c2b0081 0x2dc00c802b116a 0x42c08b8755102a) (w 0x217c42e88e701aa 0x24dc04e80550942 0xec01a82530cea 0x129c27c809100e6))) (q (q (w 0x3e03b88970002 0x35400680a10661 0x239401e8043070e 0x24400084a7001e) (w 0x603b889700e6 0xdd424c811911c9 0x15641f6826d00c6 0xe1c022800d040a)) (q (w 0x15c00f88a711ce 0x2354011807900a6 0xec03b88970002 0xd400188df0016) (w 0x122c02480468003 0x632005c035009e 0x1aa4004885f0efa 0x238c00a8b5f0cea)))) (q (q (q (w 0xc400388e511ce 0x225c46c808b00f6 0x2c0e240079196 0x140c0c3861f0216) (w 0x13442c1859d0082 0x6c2e480590cc2 0x1f404f85290ae2 0xf041cd40098442)) (q (w 0x18f2005c52900fe 0x28c17486df0872 0x11bc622854d0b3a 0x42c096840b03ba) (w 0xe7c00288850016 0x10ac4718009114e 0x1f2447e88f512be 0x217c42a8853116a))) (q (q (w 0xd400a86a9002e 0x14a402d807d013e 0x2392002c6790d2e 0x9c4738005010a) (w 0x232c294800709f2 0x4001889700d2 0xc03b8896800b 0x9446a4005800a)) (q (w 0x4d2002c005112e 0x19d400a820300c2 0x30c04682e2800f 0xdfc1658885013e) (w 0x13d402f838700da 0x23c03a807100a2 0x86c02c811d02ba 0x4c016806b0ae2)))))) (q (q (q (q (w 0xdc45a8007114e 0x217c3e487a90eaa 0x545af893706da 0xd41fd81530d4a) (w 0x1d4c06440079196 0x4542e287a70bb2 0x54c45a814d0e82 0xe447182630a4e)) (q (w 0x260f584db1196 0x49444284390361 0x29c004859b044a 0x238c0ae805b11b2) (w 0x239401c83570a4e 0x1e03988cb000e 0x136c28d8029005d 0x952004c0350d46))) (q (q (w 0xa040e585df09f6 0x2f24584835104b6 0x108c471828d0d42 0x236412980ad016e) (w 0xf4c16b805d0012 0x218c208810b0182 0x23f41c38163048a 0xac3e487550efa)) (q (w 0x35442f885510a6 0x5433a85ab0c6a 0xec197803500e6 0x149c03740098122) (w 0xc003800911ca 0x252003c0050002 0x70c04180930826 0x10cc45a81eb110a)))) (q (q (w 0x5740b086390942 0x23643d48755023a 0x2d7c49b803310be 0xd44658073002a) (w 0x239c33c8097114e 0x84500400986c2 0x232c00488e506ae 0x14000800311aa)) (q (w 0x542d54009800e 0x7c47281eb01aa 0xd40118481009a 0x1cc000800311aa) (w 0x2401d8007000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h63 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u106 := (R (R (R Z4123 u42 42) u63 63) u127 127)
  have u50 := (R (R (R Z4147 u63 63) u114 114) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u120 := (R (R (R Z4164 u56 56) u63 63) u127 127)
  have u52 := (R u50 (R u36 (R u20 Z2663 20) 36) 50)
  have good : Claims4 f s2733394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,Z788,Z1610,Z2644⟩,⟨⟨Z262,Z3915,Z262,Z262⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1933 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨Z502,(R Z1256 u17 17),(R Z2192 u44 44),Z3317⟩,⟨Z621,(R u85 Z1487 85),Z2379,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,Z810,Z1653,(R u120 Z2842 120)⟩,⟨⟨Z334,Z3954,Z334,Z334⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u121 Z3040 121)⟩,⟨Z528,Z1331,Z2255,Z3339⟩,⟨Z689,Z1517,Z2426,Z3572⟩⟩,⟨⟨⟨Z113,Z3820,Z113,Z113⟩,Z883,(R u36 Z1774 36),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z408 1),(R (R Z4049 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),(R Z2035 u56 56),(R Z3104 u128 128)⟩,⟨Z551,Z1369,(R u101 Z2304 101),Z3417⟩,⟨Z740,Z1540,(R Z2461 u44 44),Z3615⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3866,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u20 Z944 20),(R u37 Z1873 37),(R u121 Z2937 121)⟩,⟨⟨Z473,Z4151,Z473,Z473⟩,(R u20 Z1199 20),(R u121 Z2102 121),Z3182⟩,⟨(R (R Z589 u28 28) u44 44),Z1433,(R u106 Z2356 106),Z3458⟩,⟨Z772,Z1570,(R (R u50 Z2562 50) u52 52),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,Z792,(R Z1627 u28 28),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨⟨Z284,Z3923,Z284,Z284⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z506,(R u121 Z1274 121),Z2203,Z3322⟩,⟨(R Z640 u5 5),Z1501,Z2387,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,Z814,(R Z1657 u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z346,Z3965,Z346,Z346⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R (R Z3074 u28 28) u52 52)⟩,⟨Z532,Z1338,(R u106 Z2262 106),Z3375⟩,⟨Z697,Z1522,Z2437,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u50 (R u20 Z898 20) 50),Z1808,(R u57 Z2925 57)⟩,⟨⟨Z429,Z4062,Z429,Z429⟩,(R u85 Z1166 85),(R u120 Z2051 120),(R u57 Z3124 57)⟩,⟨Z557,Z1389,(R u101 Z2322 101),Z3428⟩,⟨Z747,Z1544,Z2483,Z3619⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3876,(R u36 Z156 36),(R u36 Z156 36)⟩,Z956,(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨(R Z484 u42 42),(R u120 Z1218 120),(R u106 Z2155 106),Z3204⟩,⟨Z598,(R Z1442 u84 84),(R u106 Z2362 106),Z3500⟩,⟨Z776,Z1580,Z2594,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,(R Z1632 u28 28),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z291,Z3931,Z291,Z291⟩,(R u85 Z1062 85),Z1958,(R u57 Z3003 57)⟩,⟨Z516,(R Z1309 u28 28),Z2218,Z3326⟩,⟨Z647,Z1507,(R Z2406 u63 63),Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,Z818,(R u50 (R u36 Z1728 36) 50),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z389,Z3978,Z389,Z389⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R (R (R Z3078 u28 28) u44 44) u52 52)⟩,⟨Z542,Z1353,(R u37 Z2278 37),Z3390⟩,⟨Z718,Z1529,Z2445,Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,(R (R Z1814 u97 97) u100 100),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1171 85),Z2064,Z3166⟩,⟨Z564,Z1393,Z2333,Z3436⟩,⟨Z757,Z1548,(R Z2487 u128 128),Z3649⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3888,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R (R Z983 u81 81) u84 84),(R u37 Z1906 37),(R u121 Z2945 121)⟩,⟨(R u106 Z492 106),(R u120 Z1228 120),(R u106 Z2166 106),(R Z3208 u128 128)⟩,⟨Z603,(R u21 Z1449 21),(R u106 Z2368 106),Z3506⟩,⟨Z780,Z1587,(R Z2619 u52 52),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,Z1640,Z2806⟩,⟨⟨Z309,Z3940,Z309,Z309⟩,(R u21 Z1077 21),(R u37 Z1962 37),(R u121 Z3027 121)⟩,⟨Z520,(R Z1314 u28 28),Z2222,Z3333⟩,⟨(R Z669 u69 69),Z1513,Z2413,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,Z822,Z1765,(R u57 Z2917 57)⟩,⟨⟨Z403,Z4035,Z403,Z403⟩,(R u21 Z1132 21),Z2020,(R Z3100 u128 128)⟩,⟨Z546,(R Z1363 u28 28),(R u37 Z2287 37),Z3408⟩,⟨Z723,Z1536,(R Z2456 u44 44),Z3609⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R (R (R Z933 u81 81) u84 84) u114 114),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2933 121)⟩,⟨⟨Z462,(R (R Z4132 u63 63) u127 127),Z462,Z462⟩,(R u20 Z1188 20),(R (R Z2086 u33 33) u42 42),Z3178⟩,⟨Z576,Z1426,Z2345,Z3445⟩,⟨Z764,Z1558,(R u50 Z2547 50),Z3654⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3902,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u20 Z992 20),(R u37 Z1911 37),(R u57 (R u50 Z2951 50) 57)⟩,⟨(R u106 Z498 106),(R u57 Z1242 57),Z2170,Z3277⟩,⟨Z614,(R u21 Z1461 21),(R u106 Z2372 106),Z3512⟩,⟨Z784,(R Z1603 u127 127),Z2639,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,Z789,Z1614,Z2645⟩,⟨⟨(R Z270 u5 5),Z3916,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1934 101),(R u121 Z2976 121)⟩,⟨(R u106 Z503 106),(R u121 Z1265 121),(R Z2193 u44 44),Z3318⟩,⟨Z622,(R u85 Z1493 85),Z2382,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,Z811,(R Z1654 u128 128),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z335,Z3958,Z335,Z335⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z3041 121)⟩,⟨Z529,Z1335,Z2256,Z3340⟩,⟨Z692,Z1518,(R Z2429 u127 127),Z3574⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u20 Z894 20),(R u36 Z1775 36),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z411 1),Z4050,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),(R u120 Z2045 120),Z3105⟩,⟨Z554,Z1372,(R u101 Z2311 101),Z3418⟩,⟨Z742,Z1541,Z2463,Z3616⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3868,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u20 Z945 20),(R u37 Z1875 37),(R u121 Z2938 121)⟩,⟨⟨Z476,(R (R Z4153 u63 63) u127 127),Z476,Z476⟩,(R Z1206 u56 56),(R u121 Z2106 121),Z3183⟩,⟨(R (R Z590 u28 28) u44 44),Z1436,Z2358,Z3460⟩,⟨Z773,(R Z1575 u63 63),(R (R u50 Z2563 50) u52 52),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z793,(R Z1628 u28 28),Z2753⟩,⟨⟨Z287,Z3924,Z287,Z287⟩,(R u21 Z1050 21),(R u101 Z1939 101),Z2999⟩,⟨Z512,(R u121 Z1277 121),Z2205,Z3323⟩,⟨(R Z642 u5 5),Z1503,Z2389,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,Z815,(R Z1658 u128 128),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z349 u69 69),Z3966,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R (R Z3075 u28 28) u44 44)⟩,⟨Z538,Z1339,(R u106 Z2265 106),Z3382⟩,⟨Z705,Z1525,Z2438,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u50 (R u20 Z899 20) 50),Z1809,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4064 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),Z2052,(R u121 Z3137 121)⟩,⟨Z558,Z1390,Z2325,Z3432⟩,⟨Z748,Z1545,(R Z2484 u128 128),Z3620⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3878,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R Z962 u17 17),(R u101 Z1891 101),(R u121 Z2942 121)⟩,⟨Z488,Z1222,(R u106 Z2156 106),(R Z3205 u128 128)⟩,⟨Z599,(R Z1444 u84 84),Z2365,Z3501⟩,⟨Z777,Z1582,(R Z2615 u52 52),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,Z1633,(R u120 Z2793 120)⟩,⟨⟨(R Z296 u69 69),Z3933,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u57 Z3013 57)⟩,⟨Z517,(R Z1310 u28 28),Z2219,Z3327⟩,⟨Z648,Z1510,(R Z2408 u63 63),Z3551⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,Z819,(R u50 Z1731 50),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z400,Z3979,Z400,Z400⟩,Z1129,Z2009,Z3088⟩,⟨Z543,Z1355,(R u37 Z2281 37),Z3399⟩,⟨Z719,Z1530,Z2449,Z3604⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z930 u81 81) u84 84),(R u36 Z1819 36),(R u121 Z2930 121)⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,Z1180,(R u57 Z2076 57),Z3167⟩,⟨Z565,Z1421,Z2339,Z3437⟩,⟨Z760,Z1553,Z2488,Z3651⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3895,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R (R Z984 u81 81) u84 84),(R u37 Z1907 37),(R u57 Z2947 57)⟩,⟨(R u106 Z495 106),(R Z1229 u84 84),(R u106 Z2167 106),Z3209⟩,⟨Z611,(R u21 Z1452 21),Z2369,Z3508⟩,⟨Z781,Z1591,Z2627,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,Z807,Z1643,(R (R (R Z2830 u53 53) u56 56) u63 63)⟩,⟨⟨(R Z323 u5 5),Z3945,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R u121 Z3028 121)⟩,⟨Z521,Z1325,(R u106 Z2250 106),Z3335⟩,⟨(R Z670 u69 69),Z1514,Z2415,Z3568⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,Z823,(R u36 Z1770 36),(R u57 Z2918 57)⟩,⟨⟨Z404,Z4041,Z404,Z404⟩,(R u21 Z1133 21),(R u36 Z2022 36),(R Z3101 u128 128)⟩,⟨Z547,(R Z1364 u28 28),(R u37 Z2290 37),Z3412⟩,⟨Z724,Z1537,(R Z2457 u44 44),Z3610⟩⟩,⟨⟨⟨Z146,Z3862,Z146,Z146⟩,Z936,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2934 121)⟩,⟨⟨Z465,Z4134,Z465,Z465⟩,Z1190,(R u121 (R u106 Z2093 106) 121),Z3179⟩,⟨(R Z586 u28 28),Z1427,Z2349,Z3447⟩,⟨Z768,Z1559,(R u50 Z2548 50),Z3656⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3903,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u20 Z995 20),(R u37 Z1913 37),(R u57 Z2953 57)⟩,⟨Z499,(R u57 Z1245 57),Z2185,Z3280⟩,⟨Z615,Z1470,(R u106 Z2373 106),Z3514⟩,⟨Z785,Z1606,Z2641,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3747,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z790,Z1615,Z2646⟩,⟨⟨(R Z271 u5 5),(R (R Z3917 u63 63) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1936 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u106 Z504 106),(R u121 Z1268 121),(R Z2194 u44 44),Z3319⟩,⟨Z630,Z1496,Z2383,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,Z812,(R Z1655 u128 128),(R u120 Z2897 120)⟩,⟨⟨Z343,Z3959,Z343,Z343⟩,(R u85 Z1104 85),(R u101 Z1986 101),Z3052⟩,⟨Z530,Z1336,Z2259,Z3341⟩,⟨Z694,Z1519,(R Z2432 u127 127),Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u50 (R u20 Z896 20) 50),Z1785,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1157 85),Z2046,(R u57 Z3111 57)⟩,⟨Z555,Z1375,(R u101 Z2317 101),Z3422⟩,⟨Z743,Z1542,Z2465,Z3617⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3874,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u20 Z946 20),(R u37 Z1879 37),(R u121 Z2939 121)⟩,⟨⟨(R Z481 u42 42),(R (R Z4166 u63 63) u127 127),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1216,(R u106 Z2144 106),Z3184⟩,⟨(R (R Z591 u28 28) u44 44),Z1439,Z2359,Z3467⟩,⟨Z774,(R Z1577 u63 63),(R (R u50 Z2565 50) u52 52),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3753,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z794,(R Z1629 u28 28),(R u50 Z2770 50)⟩,⟨⟨Z288,Z3925,Z288,Z288⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1941 101),(R u57 Z3001 57)⟩,⟨Z513,Z1288,Z2206,Z3324⟩,⟨(R Z644 u5 5),Z1504,Z2391,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,Z816,Z1712,(R u120 Z2908 120)⟩,⟨⟨(R Z352 u69 69),Z3972,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R (R (R Z3076 u28 28) u44 44) u52 52)⟩,⟨Z539,Z1340,Z2268,Z3385⟩,⟨Z706,Z1526,Z2439,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u50 Z901 50),Z1811,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),(R u120 Z2053 120),(R u121 Z3138 121)⟩,⟨Z559,Z1391,Z2329,Z3433⟩,⟨Z749,Z1546,(R Z2485 u128 128),Z3642⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3879,(R u20 Z158 20),(R u20 Z158 20)⟩,Z979,(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨(R u106 Z489 106),(R u120 Z1223 120),(R u106 Z2164 106),(R Z3206 u128 128)⟩,⟨Z600,(R Z1445 u84 84),(R u106 Z2366 106),Z3503⟩,⟨Z778,Z1584,(R Z2616 u52 52),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,Z1634,(R u120 Z2794 120)⟩,⟨⟨(R Z298 u69 69),Z3937,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1960 37),(R u57 Z3014 57)⟩,⟨Z518,(R Z1311 u28 28),Z2220,Z3328⟩,⟨(R Z666 u69 69),Z1511,Z2409,Z3557⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,Z820,(R u106 Z1756 106),(R u57 Z2914 57)⟩,⟨⟨Z401,(R (R Z3980 u63 63) u127 127),Z401,Z401⟩,(R u21 Z1130 21),Z2011,Z3098⟩,⟨Z544,Z1358,(R u37 Z2284 37),Z3401⟩,⟨Z720,Z1532,Z2450,Z3606⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z931 u81 81) u84 84) u114 114),(R u36 Z1822 36),(R u121 Z2931 121)⟩,⟨⟨Z459,(R (R Z4078 u63 63) u127 127),Z459,Z459⟩,Z1182,(R u57 Z2080 57),Z3168⟩,⟨Z566,Z1423,Z2343,Z3439⟩,⟨Z761,Z1554,(R u57 (R u50 Z2490 50) 57),Z3652⟩⟩,⟨⟨⟨Z172,Z3896,Z172,Z172⟩,(R (R Z985 u81 81) u84 84),(R u37 Z1908 37),(R u57 (R u50 Z2948 50) 57)⟩,⟨Z496,Z1235,(R u106 Z2168 106),(R Z3210 u128 128)⟩,⟨Z612,(R u21 Z1456 21),Z2370,Z3509⟩,⟨Z782,Z1596,Z2630,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,Z808,Z1644,(R u120 Z2838 120)⟩,⟨⟨(R Z326 u5 5),Z3946,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1079 21),(R u37 Z1970 37),(R u121 Z3029 121)⟩,⟨Z522,Z1326,(R u106 Z2252 106),Z3337⟩,⟨Z671,Z1515,Z2417,Z3569⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R u1 Z103 1),(R u1 Z103 1)⟩,Z824,(R u36 Z1771 36),(R u57 Z2919 57)⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,(R u21 Z1140 21),Z2026,Z3102⟩,⟨Z548,(R Z1365 u28 28),(R u37 Z2291 37),Z3413⟩,⟨Z727,Z1538,(R Z2458 u44 44),Z3613⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3863,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u20 Z941 20),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2935 121)⟩,⟨⟨Z470,Z4138,Z470,Z470⟩,(R u20 Z1193 20),(R u121 (R u106 Z2096 106) 121),Z3180⟩,⟨(R Z587 u44 44),Z1430,(R Z2351 u42 42),Z3452⟩,⟨Z769,Z1561,(R u50 Z2551 50),Z3658⟩⟩,⟨⟨⟨Z247,Z3909,Z247,Z247⟩,(R u20 Z1001 20),(R u37 Z1915 37),(R u57 (R u50 Z2955 50) 57)⟩,⟨(R u106 Z500 106),(R u57 Z1248 57),Z2188,Z3283⟩,⟨Z616,(R u85 Z1475 85),(R u106 Z2374 106),Z3515⟩,⟨Z786,Z1608,Z2642,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,Z1620,(R u120 Z2678 120)⟩,⟨⟨(R Z272 u5 5),Z3919,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R u121 Z2979 121)⟩,⟨(R u106 Z505 106),(R u121 Z1271 121),(R Z2195 u44 44),Z3321⟩,⟨Z634,Z1500,Z2386,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,Z813,(R Z1656 u128 128),(R u120 Z2898 120)⟩,⟨⟨Z344,(R (R Z3960 u63 63) u127 127),Z344,Z344⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R (R Z3073 u44 44) u52 52)⟩,⟨Z531,Z1337,(R u106 Z2261 106),Z3373⟩,⟨Z695,Z1521,Z2435,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z897 20),(R Z1791 u33 33),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z415 1),Z4058,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1159 85),(R u120 Z2047 120),(R u57 Z3112 57)⟩,⟨Z556,Z1388,(R u101 Z2320 101),Z3427⟩,⟨Z746,Z1543,(R Z2482 u128 128),Z3618⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3875,(R u20 Z155 20),(R u20 Z155 20)⟩,Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2940 121)⟩,⟨⟨(R Z482 u42 42),(R (R Z4167 u63 63) u127 127),(R Z482 u42 42),(R Z482 u42 42)⟩,(R u120 Z1217 120),(R u106 Z2147 106),Z3194⟩,⟨Z597,(R Z1441 u84 84),(R u106 Z2361 106),Z3498⟩,⟨Z775,(R Z1579 u63 63),(R (R u50 Z2567 50) u52 52),Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,Z795,(R Z1631 u28 28),(R u50 Z2771 50)⟩,⟨⟨Z289,Z3930,Z289,Z289⟩,(R u85 Z1060 85),Z1957,(R u57 Z3002 57)⟩,⟨Z515,Z1305,Z2217,Z3325⟩,⟨Z645,Z1506,Z2395,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,Z817,(R u50 (R u36 Z1724 36) 50),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z375,Z3974,Z375,Z375⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R (R Z3077 u28 28) u44 44) u52 52)⟩,⟨Z541,Z1341,(R Z2274 u100 100),Z3386⟩,⟨Z709,Z1527,Z2443,Z3601⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u50 Z903 50),(R (R Z1813 u97 97) u100 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1170 85),(R u120 Z2057 120),Z3158⟩,⟨Z560,Z1392,Z2332,Z3434⟩,⟨Z752,Z1547,(R Z2486 u128 128),Z3644⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3881,(R u36 Z159 36),(R u36 Z159 36)⟩,Z980,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2944 121)⟩,⟨Z491,(R u120 Z1224 120),(R u106 Z2165 106),(R Z3207 u128 128)⟩,⟨Z601,(R Z1446 u84 84),(R u106 Z2367 106),Z3505⟩,⟨Z779,Z1585,(R Z2618 u52 52),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,Z805,Z1635,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z305,(R (R Z3939 u63 63) u127 127),Z305,Z305⟩,Z1076,(R u37 Z1961 37),(R u57 Z3015 57)⟩,⟨Z519,(R Z1312 u28 28),Z2221,Z3331⟩,⟨(R Z668 u69 69),Z1512,Z2412,Z3563⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,Z821,(R (R (R Z1761 u97 97) u100 100) u114 114),(R u57 Z2915 57)⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u21 Z1131 21),(R u36 Z2016 36),(R Z3099 u128 128)⟩,⟨Z545,(R Z1362 u28 28),(R u37 Z2285 37),Z3403⟩,⟨Z722,Z1533,Z2451,Z3608⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,(R (R (R Z932 u81 81) u84 84) u114 114),(R u36 Z1825 36),(R u121 Z2932 121)⟩,⟨⟨Z460,Z4130,Z460,Z460⟩,(R u20 Z1187 20),(R u57 Z2083 57),Z3175⟩,⟨Z570,Z1424,Z2344,Z3443⟩,⟨Z763,Z1556,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3653⟩⟩,⟨⟨⟨Z178,Z3897,Z178,Z178⟩,(R u20 Z990 20),(R u37 Z1910 37),(R u57 Z2950 57)⟩,⟨Z497,(R u57 Z1239 57),(R u106 Z2169 106),Z3276⟩,⟨Z613,(R u21 Z1458 21),Z2371,Z3510⟩,⟨Z783,(R Z1601 u127 127),Z2636,Z3721⟩⟩⟩,⟨⟨⟨⟨Z61,Z3764,Z61,Z61⟩,Z809,Z1646,(R u120 Z2839 120)⟩,⟨⟨Z331,Z3952,Z331,Z331⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u121 Z3039 121)⟩,⟨Z524,Z1328,(R u106 Z2253 106),Z3338⟩,⟨Z683,Z1516,Z2421,Z3570⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,Z825,(R u36 Z1773 36),(R u57 Z2920 57)⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,(R u21 Z1142 21),(R u36 Z2029 36),(R Z3103 u128 128)⟩,⟨Z550,(R Z1366 u28 28),Z2299,Z3415⟩,⟨Z734,Z1539,(R Z2460 u44 44),Z3614⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3864,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u20 Z943 20),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2936 121)⟩,⟨⟨Z471,(R (R Z4140 u63 63) u127 127),Z471,Z471⟩,(R u20 Z1194 20),(R u121 (R u106 Z2100 106) 121),Z3181⟩,⟨(R (R Z588 u28 28) u44 44),Z1432,(R Z2354 u42 42),Z3456⟩,⟨Z771,Z1565,(R u50 Z2560 50),Z3660⟩⟩,⟨⟨⟨Z261,Z3911,Z261,Z261⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1932 101),(R u121 Z2973 121)⟩,⟨(R u106 Z501 106),(R u57 Z1251 57),(R Z2191 u44 44),(R Z3290 u56 56)⟩,⟨Z617,(R u85 Z1481 85),Z2375,Z3517⟩,⟨Z787,Z1609,Z2643,Z3735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
