import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2719914 : Store4 := (node (node (node (node (node (lf 286727) (lf 4228177943) (lf 51133398294557) (lf 3375445)) (node (lf 927837190414786694) (lf 97926681079912863791333380) (lf 107598678076773038304280644) (lf 12080775184)) (node (lf 846764701413228684) (lf 1695939) (lf 17114718439) (lf 1376291)) (node (lf 792726454291169416) (lf 134705007206597) (lf 14020088509751603462204) (lf 1572971))) (node (node (lf 78582687194285503361908741) (lf 103916399665309) (lf 139103053717661) (lf 3473761)) (node (lf 46731190509573) (lf 56630687948871) (lf 61029942616103) (lf 1474712)) (node (lf 53328528793617) (lf 13758931085) (lf 811091) (lf 15033172003)) (node (lf 11879686309) (lf 122610110881943) (lf 2072801) (lf 1925187))) (node (node (lf 13356032135) (lf 106115691405471) (lf 69825364418591) (lf 3309935)) (node (lf 88520954929289) (lf 44535120453701) (lf 128108608659657) (lf 10940022812)) (node (lf 319523) (lf 1712209) (lf 1024117) (lf 1597608)) (node (lf 16040583343) (lf 6510288981) (lf 3383707) (lf 123159530176596))) (node (node (lf 92919001391241) (lf 1597507) (lf 53332689952801) (lf 3416479)) (node (lf 102815008776339) (lf 119310502125705) (lf 2056427) (lf 10940039198)) (node (lf 8412490009117514285188) (lf 6107603027) (lf 206715971502168) (lf 14362771542)) (node (lf 483379) (lf 1794139) (lf 3391803) (lf 15772418144)))) (node (node (node (lf 1335429) (lf 94905178124558541550665754) (lf 53332555702301) (lf 3408215)) (node (lf 97316511015049) (lf 117111478853765) (lf 107598678076773038304034852) (lf 109960827043856)) (node (lf 34636831121435) (lf 1925339) (lf 140203773452495) (lf 1572899)) (node (lf 1044931881915941000) (lf 1098997070630109380) (lf 2089087) (lf 13422362691))) (node (node (lf 13221601413) (lf 139101174472885) (lf 9298167940976408625308) (lf 3228003)) (node (lf 5838659603) (lf 127007486189767) (lf 9076870068535266394310) (lf 13423018056)) (node (lf 88521357598865) (lf 1695823) (lf 2056437) (lf 15435874339)) (node (lf 12684992653) (lf 9076798002144061571222) (lf 139654889996480) (lf 17046683715))) (node (node (lf 84122371432583) (lf 140200686117023) (lf 123710025162911) (lf 3391859)) (node (lf 87971199107208) (lf 57729796874309) (lf 128108608430249) (lf 10469531676)) (node (lf 1368227) (lf 53331750363153) (lf 8389566549) (lf 15033761888)) (node (lf 11879702697) (lf 119311441764553) (lf 3522845) (lf 138552693194836))) (node (node (lf 7379454313395251101828) (lf 811075) (lf 12986944728738332016672) (lf 3359103)) (node (lf 981871590655615122) (lf 128107668906121) (lf 68726792233005) (lf 10603749406)) (node (lf 10847144907794593103878) (lf 14698586323) (lf 8523833435) (lf 1474667)) (node (lf 12550824083) (lf 16846135515) (lf 3547567) (lf 15772450916)))) (node (node (node (lf 1597575) (lf 12550824091) (lf 68725718556701) (lf 3539287)) (node (lf 1204243) (lf 7822338331541218279556) (lf 9003074085041039229124) (lf 15771762704)) (node (lf 7010483411371519295630) (lf 6241787981) (lf 1908945) (lf 1335363)) (node (lf 1532079) (lf 47834326425623) (lf 1720444884026638398) (lf 14362001475))) (node (node (lf 9597689991) (lf 139100905971869) (lf 53332690001999) (lf 3391845)) (node (lf 118207768879251) (lf 127007083520135) (lf 9076870068535266164902) (lf 15302066276)) (node (lf 88521223381137) (lf 7449731143) (lf 2023651) (lf 1925283)) (node (lf 4228243495) (lf 1777753) (lf 3227907) (lf 123158724870216))) (node (node (lf 110511187370119) (lf 1144019871287689390) (lf 140202699612319) (lf 3424633)) (node (lf 972865490711134344) (lf 99135754527527676485877768) (lf 15638012073) (lf 117658213859356)) (node (lf 1315075282931302404) (lf 14027432137) (lf 16980549813) (lf 1925288)) (node (lf 106114751766697) (lf 119311441666201) (lf 3309863) (lf 126458199326806))) (node (node (lf 112710479126669) (lf 1859779) (lf 15101304993) (lf 3506559)) (node (lf 18143888236565) (lf 8560262142083443769480) (lf 15906676909) (lf 117658348077086)) (node (lf 783718705347707014) (lf 14698569875) (lf 17114816699) (lf 1572931)) (node (lf 134153036538034) (lf 14698569883) (lf 3424585) (lf 138553901154406)))) (node (node (node (lf 1089541) (lf 68723570745373) (lf 123709890928845) (lf 3318163)) (node (lf 12013723795) (lf 1630279) (lf 9003074083391570215076) (lf 10604445726)) (node (lf 8191210140627843072142) (lf 14027432133) (lf 958547) (lf 14227767331)) (node (lf 1417261) (lf 12617996333166656798742) (lf 17114833089) (lf 15301640259))) (node (node (lf 11208351879) (lf 8523341883) (lf 69825498701855) (lf 3178861)) (node (lf 118208171532435) (lf 127008023044231) (lf 57731273498697) (lf 16912679036)) (node (lf 123708011454617) (lf 14027448463) (lf 1859795) (lf 17046986878)) (node (lf 12819226791) (lf 53332287348809) (lf 3350935) (lf 15772221512))) (node (node (lf 110510650499205) (lf 106115557105825) (lf 140202699514015) (lf 3187075)) (node (lf 102815008792731) (lf 110514274869385) (lf 1007723) (lf 15771861020)) (node (lf 125906229469349) (lf 14027399313) (lf 17114783975) (lf 1474627)) (node (lf 12953460905) (lf 123709622395033) (lf 3326251) (lf 139652339056726))) (node (node (lf 43432789811215) (lf 55531042054213) (lf 15504023779) (lf 86871082516496)) (node (lf 85837127663781805736280076) (lf 1695949) (lf 69826438291535) (lf 10604077086)) (node (lf 97318121824393) (lf 102762974726248130400632852) (lf 14020088513050675347548) (lf 14362869846)) (node (lf 417815) (lf 53332555817045) (lf 3195211) (lf 17046683755))))) (node (node (node (node (lf 9518817198302440767492) (lf 1396149972701069334) (lf 68725987057749) (lf 3391829)) (node (lf 927837191354318991) (lf 117111747322053) (lf 107598678076773038304280612) (lf 12886081552)) (node (lf 990879889489084556) (lf 1794255) (lf 16040911055) (lf 1376419)) (node (lf 1044931881915957412) (lf 9003002018649834406084) (lf 16980484285) (lf 1925312))) (node (node (lf 11074084997) (lf 139100906021045) (lf 9298167940976811344076) (lf 3490145)) (node (lf 1243008891726479364) (lf 56630687883271) (lf 13208364209916567371846) (lf 1573016)) (node (lf 53328528777233) (lf 15906611405) (lf 679987) (lf 15033720928)) (node (lf 12684992677) (lf 119311441649815) (lf 2072769) (lf 1925315))) (node (node (lf 7305658333200028598407) (lf 140200686117051) (lf 69825364353055) (lf 3342703)) (node (lf 119307817394327) (lf 57729259987013) (lf 128108608659625) (lf 11275567132)) (node (lf 417827) (lf 53331750412361) (lf 958565) (lf 13423149128)) (node (lf 16040452239) (lf 5973385289) (lf 3211529) (lf 125358553464916))) (node (node (lf 110511187435657) (lf 565315) (lf 12986944728738600517712) (lf 3441021)) (node (lf 120407194820755) (lf 114912455598217) (lf 1941613) (lf 11275583518)) (node (lf 8412526040113556504708) (lf 6107619411) (lf 2056315) (lf 15033860192)) (node (lf 417811) (lf 104576584825608357357961242) (lf 3178813) (lf 138553498501216)))) (node (node (node (lf 1597573) (lf 12819341499) (lf 68725987057693) (lf 3424599)) (node (lf 7674638256168252850316) (lf 125907571875973) (lf 125909316706469) (lf 117657408552976)) (node (lf 86441664369572614550798350) (lf 1053962173398220994) (lf 16040960177) (lf 1573027)) (node (lf 385059) (lf 1098999269653364932) (lf 1720444884832075870) (lf 13423370312))) (node (node (lf 13221798021) (lf 106115557073053) (lf 1826911) (lf 3309923)) (node (lf 5838725143) (lf 113812943986823) (lf 9076870068535266394278) (lf 14228324436)) (node (lf 106113677910169) (lf 6376005711) (lf 2007267) (lf 15436374118)) (node (lf 15906218125) (lf 9076770979996205891734) (lf 3162371) (lf 17047249022))) (node (node (lf 92918464454791) (lf 140200551866527) (lf 140202833862815) (lf 3252619)) (node (lf 972865490711134344) (lf 99135754527527676485877828) (lf 15638241481) (lf 13087506460)) (node (lf 1466531) (lf 14027448521) (lf 7852564565) (lf 15302197348)) (node (lf 106114751783057) (lf 119311441764505) (lf 3522847) (lf 139652204838996))) (node (node (lf 24740957921293) (lf 1614019) (lf 12986944727638820388896) (lf 3383707)) (node (lf 981886983952629915) (lf 8560262142083443769540) (lf 13429720636300764741676) (lf 13087522846)) (node (lf 96218610196615) (lf 14295916691) (lf 8523833403) (lf 1925300)) (node (lf 103915996995749) (lf 14832853147) (lf 3178821) (lf 138553766936676)))) (node (node (node (lf 1335443) (lf 16845856923) (lf 123709890978005) (lf 3391835)) (node (lf 1543675923) (lf 8412634141899923931268) (lf 9003074085041039229092) (lf 138548129792016)) (node (lf 8191075032088930599054) (lf 7315529805) (lf 1071986469257216176) (lf 1597603)) (node (lf 1925295) (lf 12617996333166656897094) (lf 9408965512754617893054) (lf 14362894422))) (node (node (lf 10134560903) (lf 9298023808194401632412) (lf 69825498701911) (lf 3457381)) (node (lf 87421443301511) (lf 127008023109831) (lf 9076870067985174806694) (lf 15436284006)) (node (lf 106113677893785) (lf 14027448519) (lf 2023635) (lf 16912449571)) (node (lf 7449468967) (lf 53332287348821) (lf 3252619) (lf 125357748158536))) (node (node (lf 110512261111943) (lf 106115691421873) (lf 140202699579599) (lf 3449251)) (node (lf 118757994471560) (lf 99135754527527676485861384) (lf 893035) (lf 123155772080156)) (node (lf 99517413531813) (lf 15101206733) (lf 16443547861) (lf 16912810108)) (node (lf 11879686313) (lf 123709622493385) (lf 3162411) (lf 14362173526))) (node (node (lf 918828891648401540) (lf 1613893) (lf 1859683) (lf 3539327)) (node (lf 33537319477275) (lf 8560262142083443753096) (lf 139104127590573) (lf 123155906297886)) (node (lf 1035923583015338118) (lf 1744981) (lf 16846119099) (lf 1597632)) (node (lf 134152566751396) (lf 16846119067) (lf 3457353) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 1423171021246398492) (lf 139103322218709) (lf 3375457)) (node (lf 12013756563) (lf 47834058006599) (lf 9003074085041038983332) (lf 1245219)) (node (lf 8191210140077751713934) (lf 14832771277) (lf 1007715) (lf 14228414548)) (node (lf 7315234853) (lf 12617996332616565440534) (lf 2089185) (lf 15302418532))) (node (node (lf 13355835527) (lf 8523341871) (lf 69825364451415) (lf 3309933)) (node (lf 118208171532423) (lf 7896134315035445444742) (lf 7047274569) (lf 17046896766)) (node (lf 8265006124671624773776) (lf 14966972615) (lf 1859763) (lf 1474728)) (node (lf 11745419407) (lf 6510288983) (lf 3375365) (lf 138551887888456))) (node (node (lf 92919001325701) (lf 12953559217) (lf 9371954918371161194702) (lf 3219847)) (node (lf 120407194837147) (lf 119311039013063) (lf 1941739) (lf 138548935098396)) (node (lf 125905424130181) (lf 8265082710607389065360) (lf 17114783959) (lf 1597620)) (node (lf 11879653521) (lf 1008925627905638600) (lf 3473719) (lf 125359358771296))) (node (node (lf 87420906365063) (lf 46734143692805) (lf 8634112179769926238370) (lf 9663963152)) (node (lf 103914654638235) (lf 1679555) (lf 69826438291503) (lf 15771877406)) (node (lf 97318121808009) (lf 102762974708232082422267924) (lf 14020088513050675347516) (lf 15033958496)) (node (lf 516119) (lf 68725987057755) (lf 3244363) (lf 17047576702))))) (node (node (node (node (lf 1106053) (lf 1531963) (lf 53332555767837) (lf 3490133)) (node (lf 927837191354310790) (lf 125907840344261) (lf 107598382910851810972958756) (lf 9664225296)) (node (lf 990895282853224602) (lf 1925327) (lf 16040911023) (lf 1474595)) (node (lf 1044928033423917192) (lf 990910679573217476) (lf 16980353213) (lf 16913006716))) (node (node (lf 13221568645) (lf 106115557138605) (lf 9298167940976811344028) (lf 3514795)) (node (lf 1243039678521843730) (lf 98530627489893313900199942) (lf 13208364209916567371814) (lf 1245251)) (node (lf 88521357631641) (lf 14832738445) (lf 13651140117477859147826) (lf 15301640227)) (node (lf 11611185293) (lf 9076798002144061571270) (lf 16980385985) (lf 16912449603))) (node (node (lf 1122313) (lf 106115691307167) (lf 123710025162959) (lf 3482023)) (node (lf 119307280507017) (lf 57729796874311) (lf 15638257865) (lf 12080873500)) (node (lf 811043) (lf 53331750412305) (lf 958549) (lf 14228455508)) (node (lf 106114751783081) (lf 6510288969) (lf 3178773) (lf 126458065109076))) (node (node (lf 110512261177481) (lf 581699) (lf 12986944728738600517664) (lf 3506557)) (node (lf 120409073901723) (lf 128107668906181) (lf 68726792429645) (lf 12080889886)) (node (lf 1368103) (lf 5839151123) (lf 8523849851) (lf 15302295652)) (node (lf 12550840499) (lf 14967087323) (lf 3326269) (lf 139653010145376)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 68725718556749) (lf 3473751)) (node (lf 7674638256168252850312) (lf 125908377247941) (lf 128108474179749) (lf 123154966773776)) (node (lf 122606352326811) (lf 1679437) (lf 1958065) (lf 548899)) (node (lf 10994736881380318609442) (lf 1098999269854716100) (lf 1720444884832075838) (lf 14227767363))) (node (node (lf 882795696314450053) (lf 103915996946589) (lf 53332690034775) (lf 3342691)) (node (lf 5838659591) (lf 127008023060679) (lf 8781695141208057757862) (lf 14362542166)) (node (lf 123705863954585) (lf 7449747535) (lf 2007251) (lf 876579)) (node (lf 8707709976289488437388) (lf 9076798002144061472918) (lf 3187075) (lf 116561655005256))) (node (node (lf 110510650499207) (lf 140200551768223) (lf 140202699612375) (lf 3375481)) (node (lf 118757994471574) (lf 99135164195684672269221896) (lf 15638241449) (lf 109961632350236)) (node (lf 1859747) (lf 15101206735) (lf 16980549861) (lf 15436415078)) (node (lf 12953460911) (lf 123709622509769) (lf 3178789) (lf 123159664394326))) (node (node (lf 42333143965709) (lf 1630403) (lf 123709890961617) (lf 3408255)) (node (lf 981886983818403986) (lf 8560226109437932765320) (lf 16980484325) (lf 109961766567966)) (node (lf 127005338443943) (lf 14698602707) (lf 17114833147) (lf 16912908412)) (node (lf 103366241173668) (lf 14967070931) (lf 3211591) (lf 139653278580836)))) (node (node (node (lf 1597587) (lf 1548349) (lf 139103053766869) (lf 3440987)) (node (lf 1812111379) (lf 8412670170696942895236) (lf 8707908163813707907236) (lf 139647641436176)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 1007733) (lf 13422362659)) (node (lf 1925307) (lf 12617996333166656897046) (lf 2089213) (lf 15033172035))) (node (node (lf 11208302727) (lf 9298010295745849426076) (lf 53332690001951) (lf 3359079)) (node (lf 118208171548823) (lf 118211393151111) (lf 1908841) (lf 1245291)) (node (lf 123705863938201) (lf 14966989007) (lf 2023603) (lf 16912769148)) (node (lf 7449600047) (lf 48934106603593) (lf 3293443) (lf 126457259802696))) (node (node (lf 84122371432581) (lf 12953575613) (lf 122609976598687) (lf 3473785)) (node (lf 1269787) (lf 114912455614661) (lf 909419) (lf 125354795368476)) (node (lf 125905692598437) (lf 14027432081) (lf 16443547829) (lf 17047027838)) (node (lf 12953460909) (lf 123709622493337) (lf 3244331) (lf 15772336214))) (node (node (lf 918828892453732493) (lf 46734412161093) (lf 6913040483) (lf 10201726992)) (node (lf 33537051025429) (lf 647245) (lf 9298226494919463764140) (lf 125354929586206)) (node (lf 97318121824421) (lf 102762974726248130400632900) (lf 9372081034554964132026) (lf 13423345736)) (node (lf 134153036538020) (lf 9224371956933029675162) (lf 3490121) (lf 16912449643)))) (node (node (node (lf 2483200005) (lf 106115557187765) (lf 139103053717709) (lf 3408225)) (node (lf 945853788618670227) (lf 56630687899719) (lf 1892455) (lf 1335448)) (node (lf 1318945) (lf 14832738501) (lf 1007699) (lf 14362001443)) (node (lf 7315365933) (lf 119311441748167) (lf 2089153) (lf 15435874371))) (node (node (lf 11208417415) (lf 8523341855) (lf 69825364451359) (lf 3342701)) (node (lf 711652314142883974) (lf 8486430125394151096454) (lf 7047258185) (lf 86871887822876)) (node (lf 1335331) (lf 13893165199) (lf 1728691) (lf 1573032)) (node (lf 16040452263) (lf 5973401673) (lf 3416479) (lf 139651399532616))) (node (node (lf 110511187370117) (lf 12953559201) (lf 9371954918371161129118) (lf 3375485)) (node (lf 102814874558611) (lf 128107132035271) (lf 1958123) (lf 139648446742556)) (node (lf 125906229502117) (lf 1728595) (lf 16577781975) (lf 13423247432)) (node (lf 12953460881) (lf 1008925627905638552) (lf 3522871) (lf 126458870415456))) (node (node (lf 96217938927759) (lf 55531042086981) (lf 1876069) (lf 10939924496)) (node (lf 121508719730843) (lf 1794253) (lf 13503516619794991923246) (lf 138549069316126)) (node (lf 128104447385737) (lf 102762974726248130400518164) (lf 14020088513050675216444) (lf 15302393956)) (node (lf 319511) (lf 53332555816989) (lf 3293515) (lf 139654889193596))))) (node (node (node (node (lf 1204357) (lf 4228358203) (lf 68725987057741) (lf 3359063)) (node (lf 114908697059469) (lf 125908377215173) (lf 107598678058756990325784612) (lf 13087408144)) (node (lf 990895282853224588) (lf 1794243) (lf 17114718383) (lf 1474723)) (node (lf 1044931881915957384) (lf 1098999269854716114) (lf 9335178535360133824700) (lf 17047224446))) (node (node (lf 11074117765) (lf 106115557138589) (lf 9298167940976811278492) (lf 3539297)) (node (lf 1237015) (lf 118211393167559) (lf 13208337187768711561254) (lf 1597592)) (node (lf 106113677910173) (lf 15906480269) (lf 2023669) (lf 15302156388)) (node (lf 15906218149) (lf 8191327264458147414166) (lf 1843393) (lf 16913031292))) (node (node (lf 1188959098322862084) (lf 140200686117039) (lf 140202833862871) (lf 3359091)) (node (lf 119307817394313) (lf 57729259986953) (lf 15638257833) (lf 12886179868)) (node (lf 1351843) (lf 53331750395977) (lf 8389566565) (lf 14362673238)) (node (lf 97318524493969) (lf 123709622509781) (lf 3227925) (lf 15772319828))) (node (node (lf 110512261243017) (lf 680003) (lf 12986944728738600452128) (lf 3539325)) (node (lf 120409073868947) (lf 119310502109321) (lf 68726792429613) (lf 12886196254)) (node (lf 6912532487) (lf 14430150867) (lf 8389615707) (lf 15436513382)) (node (lf 12148170899) (lf 14832853203) (lf 3350935) (lf 126459138850916)))) (node (node (node (lf 1335431) (lf 12819325083) (lf 51132995575837) (lf 3490135)) (node (lf 7674638256168252833928) (lf 125908377182341) (lf 130307497435301) (lf 125353990062096)) (node (lf 105014031999119) (lf 5436448837) (lf 16040730801) (lf 1597475)) (node (lf 1433773) (lf 1761367) (lf 1720444884831944766) (lf 14228676692))) (node (node (lf 4764917767) (lf 139100905971885) (lf 69825498701915) (lf 3375461)) (node (lf 87421443301523) (lf 118210990497927) (lf 9076843046387410583718) (lf 15033630816)) (node (lf 106113677910161) (lf 6375989319) (lf 2007219) (lf 1925155)) (node (lf 1433647) (lf 9076798001593970114710) (lf 3195139) (lf 117661166649416))) (node (node (lf 92919001325703) (lf 864796144299262110) (lf 122610245099679) (lf 3408249)) (node (lf 118757524684936) (lf 99135754527523827993837576) (lf 128108474212521) (lf 116558702215196)) (node (lf 1351717) (lf 14027448465) (lf 16980549845) (lf 1376363)) (node (lf 11879702673) (lf 123709622509721) (lf 3309861) (lf 125358687682646))) (node (node (lf 86321394720901) (lf 1728707) (lf 15101305041) (lf 3441023)) (node (lf 1286173) (lf 8560262138234951729288) (lf 15906676941) (lf 116558836432926)) (node (lf 127004935774343) (lf 14430134419) (lf 17114816731) (lf 17047126142)) (node (lf 1098981675319574692) (lf 14967070875) (lf 3375433) (lf 15435915366)))) (node (node (node (lf 873787397950718084) (lf 68723570860061) (lf 121510733455517) (lf 3490139)) (node (lf 10403111059) (lf 8412670172895966150788) (lf 9003056068993060733092) (lf 10470227996)) (node (lf 8191210140627843104910) (lf 7315497029) (lf 958563) (lf 13423108168)) (node (lf 1053944579064430754) (lf 12617969311018801217558) (lf 17114833121) (lf 15033983072))) (node (node (lf 13355786375) (lf 1564735) (lf 69825498701903) (lf 3457383)) (node (lf 118207768879239) (lf 127007486173319) (lf 7047274597) (lf 1925272)) (node (lf 106113677861009) (lf 16040730831) (lf 2056371) (lf 17046683683)) (node (lf 11879702695) (lf 5973401685) (lf 3326211) (lf 13422649416))) (node (node (lf 92918464454789) (lf 12953575601) (lf 140202699579551) (lf 3506553)) (node (lf 87421711769747) (lf 119310502125765) (lf 876643) (lf 126454307012636)) (node (lf 99517145063557) (lf 15101206729) (lf 16443416757) (lf 1573044)) (node (lf 106114751733905) (lf 119311307448473) (lf 3309867) (lf 138552827412566))) (node (node (lf 918828892453707908) (lf 55530505183301) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 33537319477269) (lf 12175328519692063703106) (lf 1957999) (lf 126454441230366)) (node (lf 92919941079177) (lf 102762089264516544363790356) (lf 2072701) (lf 14228652116)) (node (lf 516147) (lf 1810525) (lf 3162443) (lf 16913358972)))) (node (node (node (lf 4630683653) (lf 106115557187741) (lf 121510330736797) (lf 3440993)) (node (lf 46731190509587) (lf 47833655336967) (lf 61029942616135) (lf 1376408)) (node (lf 53328528793629) (lf 15906480325) (lf 1007667) (lf 14362632278)) (node (lf 7315234829) (lf 122610110881991) (lf 17114603713) (lf 15436636262))) (node (node (lf 13355901063) (lf 69823216607263) (lf 69825364418639) (lf 3211631)) (node (lf 963857191810515078) (lf 1646665) (lf 15638257893) (lf 10469269532)) (node (lf 303139) (lf 16040714383) (lf 9224480056518695862450) (lf 1376323)) (node (lf 12819226767) (lf 53332287332425) (lf 3547567) (lf 117661971955796))) (node (node (lf 110512261111941) (lf 869299194305052832) (lf 1843297) (lf 3391869)) (node (lf 120407060603027) (lf 114912455614601) (lf 1925347) (lf 10603487262)) (node (lf 125906229436549) (lf 5839167571) (lf 139654554501334) (lf 14228553812)) (node (lf 1466419) (lf 1008925627771322520) (lf 3359035) (lf 15033262176))) (node (node (lf 96217938911367) (lf 55531042021381) (lf 59930430971973) (lf 11275468816)) (node (lf 121508719763613) (lf 1925325) (lf 13503584176538449985582) (lf 139648580960286)) (node (lf 128104984289417) (lf 121510599237829) (lf 14020088513050138345532) (lf 15436611686)) (node (lf 4228276247) (lf 68725718605909) (lf 3342667) (lf 4228276247))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffe1e283c10f59 0x200614e83b90725 0xa8615084310725 0x200e3df83bb0f81) (w 0x200c1e083b70f99 0x7b429781f49007 0x163a0fac15703db 0x201e11e88058aca)) (q (w 0x402404c35f0729 0xdd2405c1a3034a 0x65a406c5790a3a 0x163a121c243048e) (w 0x198431842478a3a 0x20461908072901f 0xe92409c22703e1 0x181a40ac55b08a6))) (q (q (w 0x10e440348178cd6 0x206e330865e9033 0x207e2bc881d8c3a 0x14ac24d482188ca) (w 0x5e412f4495892a 0x126e0e1808082f3 0x208e29a853b0955 0xe12412c5230729)) (q (w 0xea21c2c38d0a5a 0x209e05a838d8ab6 0x5a414c66b0cd1 0xe5a415c0af0166) (w 0x14cc1d6482d8156 0x111415383a7874e 0x20be29381f0875b 0x65a418c2890711)))) (q (q (q (w 0x342122c241048a 0x11d425148338256 0x1d741eb875e906b 0x19a4335864c906f) (w 0x181c33586009073 0x20f632d85f89077 0x20fe09c812b0de5 0x19ac30d484181a2)) (q (w 0x1492334c6691087 0x1f322e0c5c10c8e 0x1eba323c7b107a2 0x191e32383cf07b2) (w 0x1b9a420c8410ef5 0x3444208139025a 0x211615780429083 0x211e31b86450c19))) (q (q (w 0x180a424c521090d 0x213630e884b8cc2 0x213e3ba83d70eed 0xe4c421c8430c0d) (w 0x188e312862290a3 0xea2429c2ad0755 0x14742c548558892 0xe0e141838290af)) (q (w 0x21663ba83d90ef5 0x216e3de83d90fc9 0x65a42ec557070d 0x51c0a981590fd2) (w 0x218615783a690bf 0x65a431c1330d79 0x494089486583a2 0x1b341ec86d290cf))))) (q (q (q (q (w 0x21ae271858690d3 0xbdc2eb86190bf9 0x141c0cb486d831a 0x79c0f8450789ba) (w 0x21c6157801690df 0xdf2439c15303d9 0x17621bbc3770a32 0xe1a1bec18d0b72)) (q (w 0x1040c245d986ce 0x115e22b882690eb 0x119e2338669100d 0x209e177831905e1) (w 0x21de141841f0709 0x181243cc3ef08b9 0x100c35c46058c4a 0x1d8c09c875690f7))) (q (q (w 0x21c6136887090fb 0x56443fc1d90311 0x4d4099877a9103 0x51c0a481849107) (w 0x221e3298650910b 0x18d2444c84b0c9d 0x175c0c646358cd6 0x13240b781868baf)) (q (w 0xdc406f83f49117 0x2236444856081bf 0x7460e881530311 0x61a447c2470729) (w 0x2fc0cb803d038a 0x744442809903ca 0x224e09980d29123 0x1bae37086eb002d)))) (q (q (q (w 0x225605a80b70162 0x1c7c3c9882b0de1 0x7640c3482b912a 0x198a44bc4d1112b) (w 0xfa429f48998ca6 0x22761fb857c9137 0x227e0dc81b704bd 0x14fa450c287092d)) (q (w 0xd4417948a38ae6 0x20f431f48a58506 0x229e27e883d85ee 0x19bc305c6530c15) (w 0x17c632985f09153 0x11a416886538c3e 0x22b632585b09157 0x22be111822f032d))) (q (q (w 0xbdc00188ad0bf5 0x207e40f8462915b 0x11ac40ec81d0af9 0x22ce21983929163) (w 0x65a45ac0570311 0x19a42c748b783ca 0x16de2dc85b69173 0x12022dcc1e70139)) (q (w 0x180c31883750a42 0x5240b846318b7a 0x19c4311846282e3 0x183a45dc8190872) (w 0x15942be460f8c4a 0x22fe4288464917b 0x23063be82790ee9 0x119240ec81d08c9)))))) (q (q (q (q (q (w 0x18942fa48c39086 0x231613c83748beb 0x16c62d985b10005 0x16ce3ae82790ec9) (w 0xa52463c3170af1 0x16fc2ee42958056 0x17760b681968b7f 0x11aa464c4e30af1)) (q (w 0x17540c646538ca6 0x17ee2fd82f68bab 0x7b2465c21d032d 0x65a466c487029e) (w 0x1b1c116c22d0442 0x14742be48cf8f06 0x16f4301865f06ea 0xdd429088cc8b7b))) (q (q (w 0x197e27684928c07 0x17ca466c1a303e1 0x13cc24945f38c8a 0x234628f858e89e7) (w 0x16ae2d685ab0005 0x97a2d6c40508c9 0x230c45948d3825e 0xd7c45948c38866)) (q (w 0x235e147849691ab 0x23661cc884308d1 0x236e3a384330ea9 0x164a46ec0d70139) (w 0x18404648df8496 0x238e210838691c3 0x84610982110a7d 0x84e05380450191)))) (q (q (q (w 0x20246fc57111bd 0x19c06948e58376 0x232e11288ca91cf 0x23820d1c1a30465) (w 0xd9c1c448e183b6 0x18be335862e91d3 0xe92475c07d0119 0x1fdc46548ed888a)) (q (w 0x8ac0cb48ef8452 0x152c1bd421f843e 0x21b2115c77d1182 0x129a27cc4f909f6) (w 0xd5c17944fb8a42 0x23ce23c84aa91e3 0x7ca47ac03501a1 0x201a47bc0d30046))) (q (q (w 0x148c1cd48f98882 0x11042ed860d0406 0x18da1cdc23d0156 0x17406945238c8a) (w 0x183632286328bb7 0x7cc0f8820b0345 0x15f444c86508347 0x15042b286338ac2)) (q (w 0x191627d83968c6f 0xe64328c8170c99 0x22661de829d0ac2 0xedc47dc4110c6d) (w 0x20e641c856091fb 0x23fe2b086510729 0x2022480c3b706be 0x20e440248a99152))))) (q (q (q (q (w 0x240e01181ec9073 0x22262b0888906f1 0x181e243862f0c0d 0x2ac22088a911f1) (w 0x22a601b84ae8c5f 0x7ba328c6510ac1 0x7ca482c52b0a76 0x23a2483c52b0a76)) (q (w 0x16dc00149098aae 0x242e2ac84aa8b6f 0x11e425f855d095d 0x15540af81f2921b) (w 0x233646681f2921f 0x24460038005017d 0x1dfa489c5a10f09 0x11c40694915853a))) (q (q (w 0x245e23a84a688e3 0xa1c0b04919853a 0x240248dc1f30712 0x150441c49018a8a) (w 0x247623c84a89073 0xe4a48fc0250711 0x17a42e54921853a 0x248e2b2858c8b97)) (q (w 0x1faa492c0ab0df9 0x2fa493c7bb04f2 0x6940b0492983ce 0xcfc24d492b804e) (w 0x204601488108937 0x24aa472c03911c9 0x13842ba492b828e 0xaf613682bc8aeb)))) (q (q (q (w 0xaea23dc27108f5 0x9ac14b42bb84da 0xa461358290852f 0xeb2149c26b0525) (w 0x5240b943ad879a 0x13d626d84f482e7 0x58a0b0c14702c1 0x9ac14a4163828e)) (q (w 0x24261e58908852b 0x20ba275c4d309d5 0x5040b4482f8a6a 0xa06131828082d3) (w 0x542152c2650549 0x135427f4151827e 0x13f626a84fc89ff 0x222a23bc4d708ed))) (q (q (w 0x1c2c467488b80a6 0x22862a988a0919f 0x2352279c54d09e5 0x154c46b48d58766) (w 0x24b62ab838891af 0x13e248cc4b91231 0x16d400144f989aa 0xe2d780028b6b)) (q (w 0x632010c5bb0041 0x177c104418d8ba6 0x8262f082088b5f 0xbda2ddc5f705ed) (w 0x17f417b45d38bf2 0xbde2ff82f68bbf 0xf8a2f0c61307c5 0x18541f145f78c2e))))))) (q (q (q (q (q (q (w 0x17e6314847687c7 0x11da2fec62d08ed 0x192429244778c56 0x16be33585ae8a4b) (w 0x1782104c6610411 0x198429245e18cc2 0x17de31285f68a4b 0x6322e4c5e90b91)) (q (w 0x19642dd418d8cb2 0xe32d80028b77 0x171a2e9c65b0ba5 0x192c2fc45c78c96) (w 0x16d630c85b48bd3 0x17922efc6190bbd 0x1e8c00b45e58bce 0xc0618080168bcf))) (q (q (w 0x5a137c26f002d 0x1c3c00b426b84d6 0x98613080168bf3 0x5a136c26d002d) (w 0xbec00b427184e2 0xc1e183801685f7 0x5a2ffc741002d 0x1e2c00b46138f36)) (q (w 0x185e3c780168c2b 0x5a30cc773002d 0x1eac00b46258f4e 0x18ae3c980168c53) (w 0x5a316c79f002d 0x1e5c00b46498d4e 0x19663ad80168c97 0x5a32dc687002d)))) (q (q (q (w 0x5418540178d96 0x1986389830a802b 0xc2a005c00b0615 0x1cc433040118022) (w 0x179e39885e68617 0x17e223dc14d08f5 0x1c4413045f9827a 0x9c60a6827084c3)) (q (w 0x11da2fec1450bf9 0x5142f44477828a 0x17fe38185fe8bd3 0x1852309c7270c25) (w 0x1c6c30b46158e2e 0x186638586188c2f 0x18a2312c7350c49 0x1c7c31546298e72))) (q (q (w 0x18b6395862c8c57 0x192a324c69d0c91 0x1c1c32c464b8e46 0x196e33e865a8cb3) (w 0x226200bc6c1002d 0x138c24c46618976 0xa1c179466b8b02 0x8c0b0467d8996)) (q (w 0x8ca343c1f3119a 0x7cc24981e509e2 0x5642aa890703da 0x6840b146a7899a) (w 0x5bc264888b030a 0x233411981f08343 0x7ca2b8c5370ae2 0xbc2360c15903ce))))) (q (q (q (q (w 0x1c3e1ab86cb89a2 0x1c4e3ae829d0ecd 0x1cae3f682790f79 0x1fb2398c15703e5) (w 0x1bb23a0c7bd097a 0x1eb23adc6f5097a 0x20223b9c7c3097a 0xedc317478b876e)) (q (w 0x15c629485708f1f 0x1e4e2a085430fd5 0x1d923cbc5430ec9 0x1eea3cdc75d097a) (w 0xe2a3cfc7eb097a 0x24ac08347a384e6 0x194c16947a783da 0x180e2a586028ca7))) (q (q (w 0x7c23d5c84b101e 0x8dc12f47c383ca 0xdbc05c809c8fd7 0x226606b81e70173) (w 0x1192495c66908c9 0xfe61fc892f885e 0x1da1fec3fd125d 0x10e42c8492f8642)) (q (w 0xa9c40a4931847a 0xe0e20e83829267 0x2c00880150c31 0x24de13c82d2926b) (w 0x1660378059011d 0x4fc0a284830e49 0x218605d886080df 0x15e22f1c5e30435)))) (q (q (q (w 0x11541d3493989b2 0x24f62ad85929277 0xdd249fc5571061 0xe924a0c26704c6) (w 0x25162ae8943855a 0x251e1b383c90751 0x195249cc4d31271 0x89c36d460d8c1a)) (q (w 0x168c3b849498452 0x162a4a6c7a51297 0x1fe24a7c4d909aa 0x1fd63fa87810b32) (w 0x25462ca85a30f0d 0x25443c2859d0ff9 0x255615684a892a7 0xbb24abc501098a))) (q (q (w 0xd0c168495986b2 0x2576015826a92b7 0x257e1b383c910a5 0x23be114873511dd) (w 0x163a4b0c3670715 0x51c4ae4963846e 0x24d63c1893492bb 0x16324b2c1dd0d29)) (q (w 0xc7421349678ad6 0x148c32a49698712 0x25ae00a826c8cab 0xc3e18783131019) (w 0x6742ef863b09d5 0x11ac31b8579061e 0x15942a083f90806 0x18ee32184fc861f)))))) (q (q (q (q (q (w 0x25b626285010955 0x155c0f388cd1235 0x20a42c8496f927e 0x190632084fc8b23) (w 0x25161e483671289 0xbc24b8c23b0bad 0x25d62628973855a 0xe1c1c4831d0525)) (q (w 0x15e24bcc00712ef 0x212c40d837508fe 0x24ae495880492f7 0x25f637e84390ff9) (w 0x20724bfc273059d 0x260e21c89818aca 0x261621b842f0bbd 0x186a242c5170909))) (q (q (w 0x7340cb45178b22 0x51c0f741d583aa 0x14dc0f945918296 0x1eac10a85bc930f) (w 0x262e11381ec9313 0x25ae15382af12d5 0xbba4c6c367127d 0x5c24c7c827052e)) (q (w 0x5c625784a9037a 0x136026835905e1 0xbaa23dc4df08f5 0xde24c8c2f1004a) (w 0x9ba426c465109a 0x19a42c5499386de 0x15942c5466988ca 0x73c03e808a932b)))) (q (q (q (w 0x265e11681f0839f 0x151c13b84e50901 0x266614c82cc84ef 0x151c272827d1019) (w 0x13fa406c81b1096 0x151c4c4463f8c7e 0x266e28085129313 0xe924cec4e30b01)) (q (w 0x1314254499f889a 0x156c4ab49a18a02 0x18ce28e863292af 0x268e30f88870ac1) (w 0xbf421249a588ca 0x10d437144258852 0x269e31186568853 0x18e60c6863909d5))) (q (q (w 0x102c3a9822903e1 0x149c29a88130d86 0x16b61e085ac9353 0x45408981bf0101) (w 0xedc1af88889357 0x26b625d85609113 0x1cf24d7c3c30ac1 0x22403449b18b4e)) (q (w 0xc612b81190062 0xb3a034c2151139 0x2d442a408984f2 0xd44544257879e) (w 0x14840fe84a690ab 0x205c31a83930732 0x14861a4867e83fb 0x227623288430729))))) (q (q (q (q (w 0x1d4a240c4e30901 0x10a43a348a98b46 0x26ce02a80d28853 0x20a41ca81fb0b1d) (w 0x14413749b5902e 0x202c2aa8160936f 0x17fc0f380971026 0x334019890303da)) (q (w 0x202e0998893044e 0x17fa4dcc73b0e7a 0x34c05780b300aa 0x227202ac129019a) (w 0x268c2d649bb8156 0x1b8c02a867e937b 0x1e2a02ac11f0246 0x26fe3718747086a))) (q (q (w 0x270605380af0162 0x26724e1c0ab0f15 0x14ec0f68493042a 0x243e2aa890f02be) (w 0x26fa4cec59d0e79 0x26fe05380b3016e 0x2716066812b0dc5 0x10a605780b10851)) (q (w 0x27124e3c12b0199 0x22f43a949c58872 0x33a45ec2150452 0x20643a949c99206) (w 0x7c409585510dc6 0x27242ff81e7019a 0x186c40d8829117a 0x10144e285ad0c3a)))) (q (q (q (w 0x1d1a4e2c54500aa 0x1d2c3a689c3121a 0x221c2b084bd0976 0x11ac30d861f102e) (w 0x1d0c37183490872 0xd401b812b0cfe 0x33c066804900a2 0x1544e285450782)) (q (w 0x22724e2c755080a 0x27263a388db06be 0x59425088230e99 0x12d42a8820303e2) (w 0x15843a984f70a3e 0x22f440c89310b1e 0x16fc40d8829110e 0x189c30e861b0c3e))) (q (q (w 0x1b8c21c823d0b5a 0x271405389c9016a 0xf042a2899d0eaa 0x15439e8745080a) (w 0x1d2439d89b90d86 0x168c39e44a19362 0xac24681608a3f 0x47405980cc891b)) (q (w 0x188421a846b0dc6 0xb2c2f785f303fa 0x26c43a483b9053a 0x21741fb892d04e6) (w 0x33a0fec73b0942 0xcc2ff43b9816e 0x97406688f701a6 0x155c29e836b03e2)))))))) (q (q (q (q (q (q (q (w 0x14fc24581608bdf 0x1d32245c1f3119a 0x1b8c25784350cc2 0x2cc01f803d0e8e) (w 0x7f2313c0a7016e 0x1d3433f84bb0692 0xea442a80490e8e 0xa1c3a18627019e)) (q (w 0x26c43a4848d02c2 0x1504250873b125a 0x1d520fec51f0ea6 0x20a447c88558b3a) (w 0xeec21a84650c36 0x2dc05987470dc6 0x23de1498051019e 0x7f639d815d03f9))) (q (q (w 0x23e6066803301a5 0x23dc0fe81ed04ba 0x122c29d81e70bfe 0x1b0c20580550aae) (w 0xfa41f287490ea6 0x202c496831d084e 0x17bc42e89b10a3e 0x7f639d84a10e7a)) (q (w 0x34c245c25d03d9 0x7f447bc0250056 0x128439e85ef125a 0x147444e41fd8e76) (w 0x10a43a3851d903a 0x29c01985ff0162 0x1b0c06680d300aa 0x1cf410a880b04ba)))) (q (q (q (w 0x246c3a18541078a 0x7cc46683f70056 0x14d4496885d03e2 0x1d2438181fd0a66) (w 0x1cec25085571362 0x236a02ac51f0ea6 0xf444d88749133a 0x15944bd41fd80aa)) (q (w 0x1d5448088a90943 0xe5430485450b3a 0x125a2f7c74b06be 0x15540af880b920e) (w 0x9cc48084b50bde 0xe54304884b06ea 0x7f439e835f0a8a 0x1d141d880c9014e))) (q (q (w 0x1541e8874707ae 0x270c37141fd80ba 0x1d1c1eb87450256 0x205c39e805507a2) (w 0x1541d884650c36 0x7f408e89b10e92 0x1b8c095873c8bdf 0x1d240fe85ef086a)) (q (w 0x1541e887471362 0x57c09987a683fb 0x1b0c11881ed0e7a 0xfdc20184050ea6) (w 0x1d144d8874903fa 0x1d4a0fec05507ae 0xf5c3a284030a3e 0x147e4d8874900aa))))) (q (q (q (q (w 0x12d4139834105d9 0x186c480837508c6 0x182440b84351096 0x2cc01f89bf0dc6) (w 0x151402880c9014e 0x22f442a45ef86be 0x15141ca86091036 0x17ac140491b86be)) (q (w 0x160405083170b56 0x212c40d85bd06f2 0x19fc09184650c3a 0x29c05680c900c6) (w 0xafc39f87011236 0x1d4c10a835f0a8a 0x167446d42818452 0x7c440986c30502))) (q (q (w 0x79c048847d0aaa 0xf443a385ef0bfe 0x1d241d883d70e8a 0x14a424d85928503) (w 0x18c34381190a4e 0x10a437180c90492 0x1d1c21588db086a 0x159c456442983ce)) (q (w 0x205c2e0827f0542 0x2b40fc880d1312 0x1584480864f0c9a 0xd7c2a284b708ea) (w 0xba417081708543 0x1824250885482e3 0x32405389c11202 0x1d4c150874d02e2)))) (q (q (q (w 0x1c04293852b0aa2 0xd7c2a2874f0e7e 0xa04214874b0122 0x147c2f781fd0bfe) (w 0xec41eb87450e8e 0x26c43a4805507a2 0xa86466816082e3 0xa040b882e183e6)) (q (w 0x147c2f785ff03ce 0xf5c3a283d10e8e 0x26c43a480550762 0x10d44dd417183fa) (w 0x5c408e812b0dc6 0xf5c3a2835f0762 0x1d2402a83d10e8e 0x1cec39e851f1362))) (q (q (w 0x158428a858e82e3 0xa062ab81f083fb 0x18da174c4fb1001 0x24dc3a54429842a) (w 0x7b4064815d008a 0x914018825e8937 0x7b4064849b0046 0x1d0c2b086570bea)) (q (w 0x4ac3a885450856 0xc638184390dc6 0x1434108839d0951 0x157412f811503aa) (w 0x13c40ae8492873b 0x11e41ce82450937 0x12ec3a5874d0aaa 0x1c0c3a884b5097a)))))) (q (q (q (q (q (w 0xc3c13c8602873b 0x212c407881b0c46 0xc4327865708c2 0x1d4c201839d0ac2) (w 0x1d0c3a7873f0b46 0x151409584370856 0x1d1421c86e3016a 0x23ca018c3b10796)) (q (w 0x70c3a5874d0aba 0x12d425e84bb0376 0x91420186370232 0x8a411288cb0ea6) (w 0x2d439d8031042a 0xf2c37187450256 0x16743aa88db0872 0x1d2438187510856))) (q (q (w 0x1d0c02a83b11362 0xe7c08c403182e2 0x19fc254824500fa 0x157423c85050dc6) (w 0x1d2c3a6811f0246 0x151425e84bb103a 0x1c0c3a883cb0e8a 0x159425a840b0762)) (q (w 0x186c28c89b4861f 0xd240918463103a 0x22a1cec5650816 0xbe419a800700ee) (w 0x4441f7845b01da 0x72c122807d0232 0x227428c881c80ef 0x1dc37180ab023e)))) (q (q (q (w 0xc3c3a3839d0cfe 0x1c0c3a887550aca 0x5c43a180550762 0x1d24361840b0062) (w 0xd0404640779362 0x1b8c33f846300fa 0x47c09181cd0c46 0x150445e881d0cca)) (q (w 0x1d5403b8565018a 0xc402a83b10b3a 0x1d444658225042a 0x1d4c205821d0e06) (w 0x1d2411386c30452 0xec431b40779362 0x1d4c205821500aa 0x1d2411386c30452))) (q (q (w 0x1cec03b88551362 0xbd427e407784ba 0xdf431e864309d6 0x8e411d84bd0976) (w 0x20142c58561033a 0x206c41488870afa 0x207c30e861b0c3e 0x1f62a0856508c6)) (q (w 0x814371811f0435 0x18f40cb82450bca 0x144c275815d0a0a 0x11e4271819d0926) (w 0x15e42be84650aaa 0x206c311874b0e9a 0x19c425a84bd0976 0x8dc40288390cda))))) (q (q (q (q (w 0xd1c33f81dd04be 0x150403e83410692 0x1c0c3a787010ea2 0x1d543a985650e92) (w 0x4dc290807c8117 0x1d542d187530116 0x1d243a787010b3a 0x5c43a183b11362)) (q (w 0xc603b80550062 0x204402486270191 0x79c1c585ff091a 0x9c0f8853b0a7a) (w 0x15042ab81ed034a 0x1b0c3a28133020e 0x26a41fb840b0806 0x1d2401887431152))) (q (q (w 0x1cec03b81711362 0xc62a588c4804f 0xeaa013c0270e79 0x22e4232407786ce) (w 0x22e013869e80fb 0x5761df827906ed 0x25020b8c05b01a5 0x25720e5c4030a92)) (q (w 0x7360f681f103ce 0x86e11382058716 0xbd62a484111281 0x1e92187c1c30231) (w 0xf444a143778b46 0x23543c4879d0f22 0x15843d484bd096e 0x212c40b864f0b3a)))) (q (q (q (w 0x1e641e081cb0c02 0x1d642ab85550f1a 0xe76293854104ca 0x18dc1cfc59d0f51) (w 0x8543c4840b097a 0x86c10283d70d92 0x9821dfc79910ba 0x5b40ab819701ce)) (q (w 0x19c44b818903a2 0x12f425b87890f3a 0x193c0ec8561096a 0x1e340e5884b004e) (w 0x1e843888799077e 0xfac1bb839d0a82 0x39e3ac83f107de 0x12d448786c104c1))) (q (q (w 0x9c32786650ac2 0x72c201884b0c0a 0x47c44e43bf8a82 0x1ba4230c0ab086a) (w 0x1e44205826101c6 0xe2c1e586c9051e 0xefc3c6885d0436 0xddc1ce826701ce)) (q (w 0x1d641f883ef07d6 0xf0442e878c81cf 0xfc43ac80e70762 0x22043cc40e787d6) (w 0x12d425e80450e7e 0x98c13282cb059a 0x39c2d387948437 0xa241c240e78d4a))))))) (q (q (q (q (q (q (w 0xe76293838686ef 0x20b21dfc4bd0f11 0x1dc2246c26704ca 0xaa425440e781ce) (w 0x12862ac85090553 0x115a275c15903d9 0x255222bc3670796 0x20ec4a044fb8aba)) (q (w 0x12362a283b7091a 0x1cfa27ec5550d81 0x1a1409b80c900c2 0x3b210dc21b0692) (w 0x121a284c20d044e 0x55c39f450d8c1a 0x147e130850903da 0x9c25e81590f31))) (q (q (w 0x86c2fa86570ac2 0xf541eb87950f12 0x4ac2a080cd0762 0x83411480eb0f4a) (w 0x26c0f981f11026 0x26e2ab851f012e 0xf2c3ca84610f21 0x86e1fb826707aa)) (q (w 0x147e099812b01d1 0xe7a290c55d0755 0xf2c3ca87911166 0x72c4a6439f87aa) (w 0x1ea22f2c3cf0f2a 0x72c45987a50b32 0xf641e887950f22 0x193c425826704ca)))) (q (q (q (w 0x17ae1d8864d102e 0x17ac2f285a707b5 0xec4327884b0f1a 0x99c13283b1073e) (w 0x147a1cfc64d102e 0x179606780d3012e 0x17922f5c067019d 0x157442945e580ce)) (q (w 0xf0c2f287888bdf 0x1b0428446038762 0xefa306c4eb0aaa 0x4ac064888d00ce) (w 0x1b24075809705ea 0x180c10682270a12 0x123217ac60d0f32 0x1e443ca86e90806))) (q (q (w 0x3241e883d90256 0x15821dfc0670bca 0xefc3c484bd0a1a 0x53c0ab8261012e) (w 0x9a413182f503da 0x1e6404d878d0c06 0x55c13040978c1a 0xbd60f881ed03ce)) (q (w 0x25c3d285510452 0x1dc407380270eb2 0x1e3404d8758804f 0x39c3b880270a8a) (w 0x25e1438388804f 0x235a04dc3670f21 0x9c35240e7899a 0xefe09c80cc804f))))) (q (q (q (q (w 0x14261338265072d 0x143609480610191 0x17961c3831d0711 0x2052301c969070d) (w 0x2d4067460d8566 0xe9401f83a88c4f 0xad615a83a68c7b 0xf41d546438176)) (q (w 0x1b0e2ce87708cff 0x1492371c04f030d 0x15042b2880503ee 0x18243078671129a) (w 0x1b0c3d484331166 0xeec134826704ca 0x25e2a9809683ef 0xe0a3a1c4550021))) (q (q (w 0xe0e1b383c90a9e 0xd9c1e5854f11c5 0x17d432b85608e8b 0xfbc3a180e88e97) (w 0x341578383074e 0x3341f5851e81d3 0xe0e1b383cb10ba 0x74428fc24504bd)) (q (w 0x1ba425a82150256 0x76440c85610afa 0x20a43278665009e 0x180442586050e7e) (w 0xe0c3c681cb0806 0x1e942a085650eb2 0x1e8438887711296 0x1ea43c880b7001a)))) (q (q (q (w 0x16a421080e88397 0x2dc006838310ba 0x1e243c6875906ce 0x72c1d883c50782) (w 0x1b0c3c8845f0f42 0x3a601381f70d4a 0x5643ce84b70f31 0x7640c3818902de)) (q (w 0x12d439f8759009e 0xfac1c341cb8ac2 0x4ac06441f787e2 0x2cc39f8771009e) (w 0x1e6411484ea8707 0xfc62a085430f4a 0x3a43ca85a50ee1 0x112622488608d87))) (q (q (w 0x1e423a1c04f0e7d 0x1d3605380b70a12 0x1ba43c7859f0f51 0x1e443c680c90166) (w 0x1d0c09c83cf07aa 0x1d0e09c874301a6 0x1a923a7c13901a5 0x1b0c3d287710e86)) (q (w 0x9e01380e90f2a 0x1dc2074c22709d5 0xa1c1c246c38b4e 0x79c1b7809c8e87) (w 0x7240b948118162 0xe1a40ac189030a 0x133439f482d86d6 0xad605b82b49077)))))) (q (q (q (q (q (w 0x125a429c36b012d 0xab4258485588f2 0xdb431e48818aba 0x22b61b785ee9153) (w 0x23a459c0670d0d 0x1d32038c35500e2 0x61c06784b50ca2 0x1ba40e2816b0436)) (q (w 0x54c1c1804f032e 0xfc40f682f503ca 0x1dc43ac822903e2 0x1a943d087110e7e) (w 0x86e21086c90a9e 0x8a406780b705e9 0x1543b8875900ce 0x98202ac54f0d4a))) (q (q (w 0x1e421c1c0b70162 0xf141dd878900aa 0x1b0c3ca821b0762 0x86e1b585b880ab) (w 0xfc6027805b04c1 0xf2c37480ab0f21 0x1dc406480cf0256 0xfc2328c0a70d4a)) (q (w 0x9c05386510436 0x194635287590e7e 0x186c08f843508c9 0x2bc36488170dd2) (w 0x16e440983bb0a12 0x20441b581e70f22 0x1a943618795004e 0x12d4303474d8aae)))) (q (q (q (w 0x1e440c383bb0a12 0x9843cc81c502d6 0x55c0ac88cb0706 0x1c440f981f1029e) (w 0x1e5413482630f42 0x181e35283f10d86 0x71412f81eb0311 0x22440cb82430256)) (q (w 0x15843d484b503a2 0x205c292864d0aca 0xe3c1dd85090c12 0x9a413387a10e22) (w 0x150435286c30f2a 0xe920efc1e503be 0x109c18183e5057a 0x5b429e85098bca))) (q (q (w 0x263412c81811196 0x34c449895d039a 0xf2c48480b70706 0x181c29a81df0f22) (w 0x150436187a10e22 0xfc42ab80550f4a 0x1dc43ac86510e9a 0x156352873f07ee)) (q (w 0x1ba43c88435117d 0x47409583b10796 0xfc402a80c9019e 0x1dc43ac86510e9a) (w 0x1e5413382650e7e 0x1561fb86a50d86 0x9140efc08511c1 0x225c12f835902da))))) (q (q (q (q (w 0x1843c4879d0396 0x12f425b830303ba 0x6943cc842300e6 0x4040f684eb064a) (w 0x1094099822703ea 0x1cfc3b887591296 0xdd4425864f0ac2 0x1543c685450782)) (q (w 0x99c3d0871107ee 0x1b0c3ca802704c6 0x4cc08240558d4a 0x1e3424687908397) (w 0xf5c1e886e90707 0x19c12f80d3048a 0x1e6425e878903b2 0x1c440f684eb02a6))) (q (q (w 0x612246c6a50f42 0x155c1c1460782de 0x222c13082f51022 0x1ba43c4879d03b2) (w 0x1e6409584bd096e 0x7b4275848d02ae 0x9c0e586c90816 0x1e9402a86c30f2a)) (q (w 0x1b041f840278d4a 0x72e0ac85550312 0x1e74033816d112d 0x1e6425e84b70f12) (w 0x9c46581c50396 0x1a9425a87a10e22 0xf5c3a140278ee2 0x9e013873e84c3)))) (q (q (q (w 0x1a1439f81db0395 0x20ec2fa82cb0692 0x1e241e285610cae 0x1a94131826504c2) (w 0x1b0c3ca854100aa 0x100c44683748397 0x98c13383c104cb 0x99e36187950a82)) (q (w 0x14f442e839f0ee1 0x155c352805503e6 0x193c4078487029e 0x72c3cc826304d2) (w 0x99c3c685410ac2 0x21720e5c7a5004e 0x72c1d883bb0136 0x1e5401382670f1a))) (q (q (w 0x1d643d280550d86 0x1561e585d8804f 0x263a04dc4bd0ac1 0x252c01341cb89a2) (w 0x98e1b683a8804f 0x26ba133c05101a1 0x13c424a42f58a8a 0x245c32a85608707)) (q (w 0xfc603382f2873f 0x33a246c55703e5 0x15540f94651804a 0x15540ac81f28cab) (w 0x1a9603380d08d0b 0x22cc06746c387b2 0x1ba627884928d93 0xe9c1d482b91325))))))))) (q (q (q (q (q (q (q (q (w 0x7940f747118aba 0x714432473f82b2 0x5b40e481868e87 0x1dc62ac84a88e9b) (w 0x21b23c4c55d12bd 0x20823c6c2390476 0x1e462a484030aca 0x19a23cac2310d8d)) (q (w 0x16f23ccc4030aca 0x82c0cb45bd8806 0x156c1b6899e8417 0x1e861be863a8f3b) (w 0x19c3d2c3d701a5 0xd2409084688f53 0x33403183da9043 0x79c2fc483b8192))) (q (q (w 0x16c36085f890cb 0x211c1cc46c1809e 0x1192423c29d1232 0x24b438c48918872) (w 0x4fc243827304f2 0xfdc31b48b3828a 0x155c0f882150716 0x1cc62ab87309173)) (q (w 0x121a45ec3c91319 0x23160a2813f04f2 0x2432466c3d7127d 0x215c1ca48d5855a) (w 0x236e29e81f290af 0x25a471c433108d 0x17e204bc3670792 0x23ce45e80b70162)))) (q (q (q (w 0x1a6c38c87150f12 0xeec1e083c50e3a 0x7443e181968f13 0x1cbc09e80670e9a) (w 0x17ac38a47c3898e 0x1c0434d83b1078a 0x1c6447987149237 0xf041e2891b0e3a)) (q (w 0x22da479c5610776 0x4f40f681f102a6 0xc5c16548b78e5e 0x246e4da861a862f) (w 0xa42498c5a30e11 0xd7c2924937863e 0x25060a281430a92 0x250e2b284330b15))) (q (q (w 0x34c058805b0bf1 0x252e1e78139019a 0x232c12c816d0301 0x16c0ab80d303da) (w 0x4f405883a30bf2 0xe8e15c87090e5e 0x22ac34284bd0e49 0x19ec2fc834903ce)) (q (w 0x47409b804500b6 0xea406680cf0856 0x19ee384894b0e42 0x12f44c4864f05e9) (w 0x5b4465468584f2 0x13ac0ac86c1030a 0x1a1439285550986 0x19ec1e587190806))))) (q (q (q (q (w 0x252c39087890746 0x24c4399872f027a 0x1c5414c87090aba 0xe8e38082b9055a) (w 0x124c24b84ef0521 0x130c23c8159121e 0x231420187250aaa 0x24c439985410e32)) (q (w 0x193c40d880f057e 0x109c07487248cf7 0x1542f288b307ca 0x150433d85570796) (w 0x1c0438489310e66 0x3a622f864f101e 0x100c39284c3121d 0xf2c2fc8719118a))) (q (q (w 0xebc1d280b70162 0x24c4399854101d2 0x203c2ae83a30e02 0x1cda074c64f1036) (w 0x1b7c2158447100e 0x1ccc1e78257074a 0x3a439042579262 0x20a41d1855d04ae)) (q (w 0x2dc4a540e98c9a 0xec41e283ab0e42 0x1ccc2a080e90ac2 0xe8c38087091262) (w 0x1b040c440e98aba 0x1c940ec855502b2 0x1c0407484b5097a 0x209c00540e98e12)))) (q (q (q (w 0x1cdc25a844d08a6 0x20a444388070ac2 0x16b43c4861b0c3e 0x47409c86bf0e42) (w 0x22f42ed88930e32 0x10ac36f85f900ba 0xe9405a80b70162 0x3a438a83d10bde)) (q (w 0x1ccc2a0872f0746 0x3a6384855d1262 0x12bc0de88cb03e1 0x1574397813d0952) (w 0x14e429e852d0e12 0x95e26282ad01d2 0x1c940f981590e01 0x1afc20883c30d0a))) (q (q (w 0x24c439987091026 0xd9c38c82570e2a 0x3a6074852d0a7a 0x95e465873f032d) (w 0x60c249816d09e2 0x7642aa847902b2 0x12d425e87250e02 0xe8e384872f027a)) (q (w 0x13c40c1816d04ad 0x1c24397813d03b2 0x11e42aa81590926 0x240c43242578986) (w 0x5bc0b688cb03de 0x1cbc09e81830312 0x3a434d44478e12 0x19ee09c87a881d3)))))) (q (q (q (q (q (w 0xedc39087190d36 0x232a35fc7090776 0x4f403387c30e9a 0x1e2626387090e5e) (w 0x22da3e1c36b12dd 0x1c24397813d1196 0x22e439b48658e02 0x208c2fc859d06d6)) (q (w 0x21940b685050dc6 0x9cc2ab844702ae 0x4fc46284870e32 0x24c43998541028a) (w 0x3a438e83bd0d36 0x131c38481d90746 0x203c38082570e4a 0xef41d185610c9e))) (q (q (w 0x1c7449887330a82 0x4ac28f425781d2 0x1cdc3c786df0747 0x155c46587190b3a) (w 0x4f43c481d90e9a 0x1c7449887330e5e 0x1a6c03381d101d2 0x1c2412b87150992)) (q (w 0x87439f40e98e02 0x155436042578aaa 0x1d0c26681890d36 0x1cbc09e815904ae) (w 0x23ca09ec7010e12 0x12dc49887330a82 0x3a4394813d0e4a 0xef438a44478d36)))) (q (q (q (w 0x12dc2b087010d7e 0x3a4394813d0e4a 0x147e49887330a82 0x1c24223874f0e41) (w 0x12dc2b083b10d36 0x3a4394813d0e4a 0x17e649887330a82 0x1c742fc804f1295)) (q (w 0x1c0422387210a3e 0x1492223c7090d36 0x17b42e9856706c2 0x242438c8279054a) (w 0x1c340008143071e 0x1bc272869b0e5a 0x193c407848704e6 0x24c43998541027e))) (q (q (w 0x18d425384a50662 0x12dc0a284470c9a 0x3a4394813d0e4a 0x20f427f40018282) (w 0x1c340c585650ace 0x203c03784e50e5a 0x24c439985410c9e 0x18d425384a50662)) (q (w 0x12dc0a284470c9a 0x3a4394813d0e4a 0xf5c496406f8282 0x14944a0835d0e32) (w 0x1c7414e871500de 0x121c25382730002 0x193c326880f0c6a 0x1c9425b869b088e))))) (q (q (q (q (w 0x15040748729027a 0x50c0a089310e66 0x61a000c145027e 0x1c12037c1d9098e) (w 0xf6447340018002 0x32403383da81d3 0x71c475413d819a 0x50605888ac827f)) (q (w 0x17a20a1c26908ed 0x9a42fe414584d2 0xa961e684488317 0x152223c3d710a5) (w 0xf440a040558aae 0x11262ab89608283 0x1d3223bc4b7122d 0x155439f44a7898e))) (q (q (w 0x147e2b6857089ff 0x1f0a2b6c55712f1 0x103440645718026 0x68600281a08bd3) (w 0x265a2f6c54b0c61 0x150444645f98aae 0x18c628c86328bfb 0x2692102c5570409)) (q (w 0xf0c34246338a82 0x12b429884b08d0b 0x12c61b5856c895b 0x22220d0c0530341) (w 0x13e40a2456d8a8a 0x6740da82070baa 0x24e42bc88050b16 0x206c29285e10ce2)))) (q (q (q (w 0x25440486090c1e 0x152401381e30152 0x175204ac00106be 0x162c0ce81b5040e) (w 0x19c449c8579100a 0xe5c304860f1036 0x171c2d5829f015a 0x51600080270b8a)) (q (w 0x20140ce820712e1 0x206c33889390af2 0x78e00086090c1e 0x253c2bc819d0ba9) (w 0x14942e0866d0cba 0x40ff82070476 0x28c07a85f68b8f 0x19c440d893905ee))) (q (q (w 0x62c2e3858f0cda 0x78c1c9829b053a 0x2b42d885b50b6e 0x3d60008145004e) (w 0x674103823b0c71 0x19c449c8579100a 0x2024304860f1036 0xd7c2a4809501ea)) (q (w 0x9d413d8279076a 0x62c2e040958002 0xa7405481ff0b6e 0xe4c1ca8805053e) (w 0x401388171052 0x15f404a837881eb 0x9ec07a865d0c02 0xd7c1da854904f2))))))) (q (q (q (q (q (q (w 0x8ec0ce87a0812b 0x15f414d829d040e 0x20142c5894f0af2 0x205c41486650726) (w 0x2541ba86010c0a 0x41af83b50a92 0x3d623d853e812b 0x8c343804f04dd)) (q (w 0x128a0a2c1470a7a 0x1e8a0c5c475053a 0x205c1c982cb06ba 0x78e32b85f50c9a) (w 0x18a20ffc4c505dd 0x21e213dc0b70162 0xd761d583a90676 0xed62b089a708d5))) (q (q (w 0x1ea421a89c30f95 0x1f92251c7bd10b6 0x198421a85c18b4e 0x19343f988170946) (w 0xfc2b087d90966 0x32425a80a7016e 0x70437f83b1030e 0x23e42a1804f02d6)) (q (w 0x1fb43148197048a 0x1fec0ac815702a6 0x79c29d85350e72 0x128e12f81ed03ca) (w 0xe1a2e3c29d072d 0x3b216bc38b05ae 0x3b608c811b024a 0x212c20688c706e9)))) (q (q (q (w 0x1714051440d9036 0x332051c0010b56 0xa8424645ab8162 0xec442342a18aae) (w 0x97406480d3014e 0x14222eac42b0f9a 0x17de2ab80550796 0x4ac06983b10ac1)) (q (w 0x1f94326839b0de6 0x24642c986350a46 0x17dc3e685d5053a 0x6f40dc84b50fba) (w 0x6040c4816502da 0x1ec446587430a8e 0x243f087db0fc6 0x79429b853500b6))) (q (q (w 0x55c0f682270452 0x6e6398853d119a 0x604465816d0a11 0x4ac12c83091222) (w 0x34c1c380cf0c06 0x16c00280090aae 0x7b411382290a6a 0x1cc429e88cd02ae)) (q (w 0x151c20589828737 0x1b343de87b30dda 0xd241da45098f76 0x122e0ab848a8a47) (w 0x1b3436888e30dad 0x17de20586368bab 0x18163c984330cc1 0x18e63dd87d70fe2))))) (q (q (q (q (w 0x1f9a2eac5f70ba9 0x17543d987cf0c0a 0x151c1da45d58c72 0x1ef420583490246) (w 0x1b7434a87ed12a6 0x14440b981cf0baa 0x167425a8165098e 0x1412d81810312)) (q (w 0x89c114821502ae 0x73e48880a70762 0x1b643fd84b50bed 0x94c12281890fee) (w 0x7b2124c2150492 0x45a0e7c157039e 0xf941f588cb0376 0xe2c19284270612))) (q (q (w 0x96c0c081cf0052 0x2444124853d0aae 0x8a411383b10e62 0x240ab81ed044a) (w 0x39c0dc848b0192 0x14f4466839b0796 0x16c0ab8731120e 0x109c1c540e7800a)) (q (w 0xbec183826b0373 0xf40ec81808377 0x52c29e81e70376 0x89c114855703e6) (w 0x926149838a839f 0x16742ba82fd07d2 0x94e10e82290aae 0x94c29f859d0abd)))) (q (q (q (w 0x1f62183c557098e 0x1bfa1cdc439086a 0x122e1cd86f10866 0x232a183c1eb060d) (w 0xc1c26f847b094e 0xf2c01e81d90dc6 0xf5c06281cf028e 0x5b43f3430781ce)) (q (w 0x151e25e84bb10be 0x14262ce811f0a11 0x1d6c0c385470d9a 0x8741148215096a) (w 0x14243764547844e 0x89c11482150d9a 0xe6e2ce839a8a13 0x232c33084a70dad))) (q (q (w 0x175611386d90da2 0x175408f840b0c65 0x18dc37f45d58736 0x175435e840b0b3a) (w 0x3d22eac227042a 0x23bc2ce84a70abe 0x1e4c2a385d481eb 0x151e0a385090452)) (q (w 0x2bc0ec825301ea 0xec42ab83070376 0x29c11382290796 0x3140e781eb028e) (w 0x198207ac0e707ae 0x1bf43eb87f10736 0x142426387930a8e 0x2cc01e81d90dc6)))))) (q (q (q (q (q (w 0x51c07a836b04de 0xf5c1d880e7039e 0x31405382290796 0xf412d818081eb) (w 0x7cc0a5853d0376 0x31407a84fd02b2 0x89c11480e70aae 0x73e12e80c881eb)) (q (w 0x14f40f5c1bb009e 0x13f40ac81f30296 0x89c11480e70aae 0x79c0f5425381ea) (w 0x155c0f9814b0a7a 0x7ae113822901ce 0xe2c1b58145039d 0xbfc1848293084e))) (q (q (w 0x89c11483d70aae 0x73e07a81ce860f 0x3ac17e83eb0491 0x9262ab836b0436) (w 0x51c2ab81450375 0x6e614981b8828b 0x1674289845b061d 0xbe4191831b05fb)) (q (w 0x19dc2058692861f 0xc7c18c82fc8737 0x6e417c830f0716 0x86c12480e3048a) (w 0x5f4027814506d6 0x232c3a181cf018e 0x94c0f58147060e 0x8a410e822701ea)))) (q (q (q (w 0xf5c0738557044a 0x26ec37a40f58796 0x158428c85430f9e 0x73e232861f110e) (w 0x1594219896304bd 0x1fdc21387fb0266 0x193441485a30b3a 0x12f42a1838b0ac2)) (q (w 0x1fa43dc87d50526 0xec407382ff0612 0x7c429e84eb07ae 0x7641e5855701ea) (w 0x2384288818683d7 0x20e431c425380c2 0xc1e12f82370946 0x1d6c28983411175))) (q (q (w 0x73a187c839096a 0x1bf43cf86930242 0xe2c1fb84a3061e 0xf5c1d8829309ea) (w 0x54c0f8853d09d6 0x122c2d1855703da 0x97c11b83cb0b3a 0x29c183430f83b2)) (q (w 0x1b8c25380c9096a 0x94c18782fb009e 0x97c44f81c1037e 0x164427583d70762) (w 0x7642ab81f103ce 0xf2c2ce848b0b46 0x1eec20586cc84a7 0x195c31184690692))))) (q (q (q (q (w 0x1e4c0e785610736 0x6ec0b586e3096a 0x94c08e8133026e 0x39c2d1859d0916) (w 0x14f427583d70762 0x7940cb83cb03ce 0x7640f583a303e2 0x155c2c881ed02a6)) (q (w 0x8f444740f581ea 0x1f920f5c0ab0882 0x20a40f582538b3a 0x12f42b0864d102e) (w 0x1bcc3ed85430f62 0x7940a987430746 0x155c27581f103da 0x1c8c1eb87e10762))) (q (q (w 0xbee07a83cb0f9a 0xc1e220823d1071 0x94a187c16b0301 0xc660c384b5060e) (w 0x13c32584fd0491 0x1f6a124c3d7018a 0x13f425d829d073e 0x5ac0b6864b0fba)) (q (w 0x1bcc124831902ca 0xf5c3d883b101ce 0x232c11383cb0f9a 0x1c8c3f0821d0e86) (w 0xbec11487e30a82 0x5dc064424981ea 0x192c0f380af091a 0x138c17e431982d6)))) (q (q (q (w 0x11d416884830682 0x12b217ec7cd053a 0x17d417e87dd0a0a 0x193c32b82bb101e) (w 0x12f40dc856105f2 0x1f6c071814f02fa 0xdac27e821b091a 0x314027864b03ce)) (q (w 0x1ec41d88557008a 0x150411383cb07ae 0x89412282290fc6 0x4ac18c821d0e86) (w 0x1c8c17d88cb0492 0x6e607380f50fc2 0x2cc17cc0af0c95 0x4ac0dc80c905f7))) (q (q (w 0x3d607380f50492 0x39c0c386e30289 0x5160ac82270452 0x6e612c817b01a5) (w 0x61c0a280670961 0x51607a81b902b2 0x13c3a1830f032d 0x79c30181bb0612)) (q (w 0x874113814b0a7a 0x7b40f982250452 0x6e607a80e70aae 0x5dc0ddc25d01a5) (w 0x24a2124c0f50372 0x9240f881cd1212 0x34c067812b007a 0x6e407a855702ee)))))))) (q (q (q (q (q (q (q (w 0xa4c02788968493 0x79c2f2838904d6 0x39c2ab81f10a7a 0x6e40ac814701ea) (w 0xeec47f40e78492 0x5140be81ba84b3 0x3d40dc824901ce 0x19e409186bc81cf)) (q (w 0x47c090867681eb 0x210c40440f581ea 0x51620183b308c6 0x6e605480ad0145) (w 0x4140df81a90415 0x40e08a88670206 0xe9a0ddc4fd0961 0x22a105c033006e))) (q (q (w 0xe2a124c3d90d4a 0x13e217ec52b0a72 0x4001430f8002 0xc6600085b68007) (w 0x16d21cdc0010b61 0x42eb439f8002 0xdf6000837c88b7 0x21b20c6c0010319)) (q (w 0x43c644838002 0x128e26588a08003 0x13e63dd83490d25 0x1922284c31905ed) (w 0x151e0f7890303ce 0x157e0c380230305 0x17722d8c3bd0725 0x16de25685b58292)))) (q (q (q (w 0x16c621f829b0b61 0x15740b782b9095d 0x24e04980a28bab 0x28e218842d0bf5) (w 0x175e14483d70709 0x12aa2eec0370575 0x14f449645f7897e 0x155c47c81f1039a)) (q (w 0x18160ab87508bf7 0x2562b284330129 0x1634402843d061d 0xa8646682a0887b) (w 0x1d42319c67b01cd 0x15942bc463983b2 0x18ee1be863a8cef 0x3b233dc59d0ff5))) (q (q (w 0x36006803f0076 0x1fa201dc12b0df5 0xf447a40ed84f2 0x18e631c87828d0f) (w 0x64c3f4885f0925 0x1a6e26f84db032a 0x106e20d854f0bb1 0x17663f485550d35)) (q (w 0x1a6e02d81570309 0x1af61e8806305e1 0x1912174c29d05d1 0xe9a322c2a3015a) (w 0x10433f46bf816a 0x205c31a82e88cff 0x100c1d9846485d3 0x179c02480d28d83))))) (q (q (q (q (w 0x12609b85ab1366 0x1b6236bc2270db1 0x10cc23146df8816 0x17662ec87508dc7) (w 0x18da380c4030d09 0x1b7e10a82270dbe 0x1fa442f85550931 0xd7c206449984e6)) (q (w 0x1f842d38782881b 0x1c26033870e8e0b 0x176625a84bd0bb1 0x1faa386c3490d21) (w 0x1c1431c88390dbe 0x1c562d187f68dbf 0x1f1a36fc12b0dbe 0x1c663c1890101ce))) (q (q (w 0x240438ec0a70279 0x1dac36f87828e43 0x1fec21983bb0d6e 0x1c643b546df8e0a) (w 0x1b7c37d80ab0ea2 0x117c35b87fb0866 0x16c06446df8e0a 0x236031808c8e33)) (q (w 0x1b7e36f859d0f05 0x12920b3c1670c89 0x97a0d8c1b1036a 0x18e408e81230dae) (w 0x100c38a44a58e0a 0x11941fb80550f8e 0x129638286b7094a 0x1ee438084990b79)))) (q (q (q (w 0x12412f83d111de 0x188c2528691026e 0x1262b0864f0cae 0x12224cc3d10bd5) (w 0x39c3e385450782 0x136c0ca81930ea2 0x1c1422f863909be 0x1adc3c186df0faa)) (q (w 0x179c07588108093 0x14402e812b0266 0xc240ca80cf019a 0x16b2252c6b707a2) (w 0x16b436c46458246 0x1c1435b811d0266 0x13f407682d28daf 0x13c34885e70692))) (q (q (w 0x1adc022805b00c2 0x324076c7050782 0x1f5425287b90d23 0x39c3e386d70dbe) (w 0x1b5e35b870508be 0x179c0ab825503d9 0x188c36b80b70162 0xf042b086570bea)) (q (w 0x1d4407387c70a8a 0x1c1422f86b70092 0x1dac3c186df0faa 0x1c5626681628093) (w 0x195c2fa86230dad 0xf042b087510f06 0x1d4407387c70a8a 0x1e0c382845f0d6e)))))) (q (q (q (q (q (w 0x179c30281ec8daf 0x1adc36b80b70162 0x12410a86df0faa 0x18161e886a48093) (w 0x332024c0490ed5 0x9e442446d78266 0x4dc38683b48e4b 0x1c3638286b7023a)) (q (w 0x1f5426e84e11279 0x93c024842b0dbe 0x64c37d84390ff6 0x93e0248705032a) (w 0x1514064874b01d9 0x18143dc87050782 0x1f543a887830266 0x3b63b586b70dbe))) (q (q (w 0x12943dc870d0d21 0x1f542b086570bea 0x1e0c1e085450dbe 0x1b6420287510d6e) (w 0x3b63b5870501da 0x1adc18284990579 0x344198250894b 0x10e437d84a5009e)) (q (w 0xea41c6855d0ff6 0x1f1c1b383cb074e 0x6540c9875101da 0x1f5438286b70612) (w 0x36024842b0dbe 0x12437d84390cf5 0x3405a824f0e0a 0x3636f87d50d6e)))) (q (q (q (w 0x1fec09e878f0075 0x117c2d1859d0fee 0x1f543a883730e0a 0x144a01dc7830d6e) (w 0x126030806706b6 0x3b635b84990ea1 0x3b43dc85d90ed5 0x1fda01dc00d0076)) (q (w 0xd042d18435028a 0x179c05785130df6 0x1c1426d84dd02ae 0x61c01e8189014e) (w 0x18e43a886b70f06 0x1dac01d800d096a 0xbfc26e87510092 0x1adc31c84db060a))) (q (q (w 0x3425a870508be 0x1fa425e87b88093 0x6240b9815b09f6 0x1d442f3805b0abe) (w 0x1243ea80b70162 0x137c0c984dd0076 0x3425a86b70c72 0x1e0c073876a801b)) (q (w 0x1d44382845f0d6e 0x24a006c00d0f8e 0x8a43ca403b805e 0x4cc11387a68093) (w 0x5162d1876c81db 0x103c28441938eae 0xbda0cac0a10802 0x1ec021424f84ea))))) (q (q (q (q (w 0x15ac103858e84a3 0x140423c877084eb 0x177c0a142ff897e 0xdd20a1c29b053a) (w 0x7c01d424f849e 0x212c40b83750726 0x1584480864f0c9a 0x9c1db835f0a8a)) (q (w 0x16842d1877a8077 0xc262d287e4860b 0x103e2cc85970ef5 0xc2620783090f0d) (w 0x17da054c0a9072d 0x103e2ac84790a02 0x12420cac09f0329 0x90a252c479097e))) (q (q (w 0x340cb4243801a 0x9160068244832f 0x232a116c00d0459 0x3410f44db801a) (w 0x137600688ae843f 0x42005c00d0015 0x3400a4011801a 0x137e00685f8802b)) (q (w 0x25aa0eac00d03a9 0x343a144e1801a 0x40e00681028a13 0x16da1d1c00d0745) (w 0x342da455f801a 0x9962a28264801b 0x1b4a2d0c0af0c49 0x171a2dac1330272)))) (q (q (q (w 0x34c0648859014e 0x15b6201856c8b6f 0x204a2e3c00b0cb1 0x3b436945d98aaa) (w 0x3b635787630ef6 0x1aea2f1c18d0bc5 0x1aba2f3c6a30b3a 0x17de35186bb0b3e)) (q (w 0xe6c14c80ad072d 0x1b1c1a0809f05da 0xd7c08e8125076a 0x205c39e8067004e) (w 0xedc2a285610c9a 0x72411680748737 0x6240d4835106b2 0x55c01682ed03da))) (q (q (w 0x2cc1cb86190532 0xe6c09e80a7015e 0x1c2c1af838f06e6 0x205c033845f0dce) (w 0xedc2a285610c9a 0x28c3ab873d09a2 0x9cc13f827d1182 0xedc1af82650ada)) (q (w 0x1e142f3802708fa 0x6a62cd877a8147 0x1dba051c59d0146 0x764268818902ae) (w 0x32405780b30c52 0xd7c132872b00ce 0x4ac3aa847d076e 0x1ff437f87870b82))))))) (q (q (q (q (q (w 0x1702051c5e70146 0x9f605184350b3a 0x9fe03384d111e1 0x10d413e81a90f0d) (w 0x155440540a38146 0x171a13ec159099a 0x1ba21cdc0150022 0x171e266847d82aa)) (q (w 0x52c0a386550e4d 0x13340aa83828bcf 0x9cc13e876e8707 0x1fb41db835f04ca) (w 0x85433545c18b82 0x17043fe45f9920e 0x170604580a30b3a 0x5642aa85f903d9))) (q (q (w 0x9cc327881b0eae 0x15842a2873d0efa 0xedc2a2835f04ca 0x16c0c442658f0a) (w 0x9940d445f98522 0x28e2e080a30f0e 0x996122850904bd 0x18a22e0c12b10c5)) (q (w 0x7b40f380b302ae 0x8a431cc1f1027a 0x1d541c783730aa2 0x65a32ac12b08be) (w 0x2544051424d849a 0x79428385928147 0x134417645078a6e 0x19ee26188548cd7)))) (q (q (q (w 0x1c22348c13501d1 0xa7c1cb46b787b2 0x52c0a381f28db3 0x9fe1ec827e8dbf) (w 0x1b62374c475090d 0x165435c40ad815a 0x1e1236cc0a30806 0x2cc31281f5044e)) (q (w 0x1b6c092813d015e 0x16541c786fd0ea6 0x10d422f83730db2 0x1b6605184050806) (w 0x1dea37dc13d0e91 0x19ea36cc6d90b3a 0x2304382c55502b2 0x166c36c470984e6))) (q (q (w 0x1c362ca87848db3 0x1ca63b1859f0ead 0x1cae36c80a30806 0x1cac3b685990ead) (w 0x49437346d98db2 0x1a943ba472b8b82 0x169c3c346a590b2 0x1b6405184030fca)) (q (w 0x1cbe36c86ba8e5b 0x1dbc2a882310c71 0x122c20286dd024a 0x28c1c7837308be) (w 0x1b6439687fd0eaa 0xc243fe40a38e5e 0x28e05186d90e5a 0xedc2a289a30d81))))) (q (q (w 0x18e626882ee8613 0x19aa36cc59d0d45 0xa64160877500ce 0x4f2160c34104e6) (w 0x195c3118465023a 0x15141c783730ac2 0x2404053845f076e 0x2ac2e0813c8cd7)) (q (w 0xe3c1b98901014e 0x22c335840508be 0x118a396c0a30db2 0x188c1ba83930582) (w 0x193432b884b102e 0x15141af85610c9e 0x2c1876e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,314468809833471633322033012780),(1,1769950938648330244),(5,119860593524869),(6,1040433780048076967),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,124521868339641412000743429),(19,67),(24,102762421323925919114084425),(29,31435539712245216116441109),(36,139100905971740),(38,8560262138234951311495),(42,990910129817165977),(44,62871559003799854209179781),(52,14020520895449146540148),(55,1040437628137422984),(56,7563957791726800871560),(59,9076770979996407218326),(62,314473645795076575262272897056),(68,812120101569158107083049582600),(69,168),(70,62871559003799853940744334),(73,2435096331165020241924),(74,38388006895682650913808457),(75,125908511531209),(77,1693417238344433737),(81,4649056945316288979029),(84,12617969311018801217555),(86,12617969311018801242119),(92,968371787091099795),(111,9224371956933029240979),(115,8265100717857529208985),(116,1013420428419661977),(118,8412724224885640658972),(122,711654512695975969),(129,4503239674595355770091976782979222),(158,67707742059738821945401494),(159,62870599741582824055120008),(160,1040449724912705683),(161,2150183035919168982243682177048642),(162,12953485436),(168,160531650748420),(174,102762421346446116274118676),(176,1026915284316102788),(177,1026919682631049348),(179,108211478896886720471162887),(180,1324114368627269638),(184,972870438983245957),(185,126455515504774),(188,58337681405923517195878537),(197,108202919607636520111628361),(198,1751958533056086060),(201,1474684),(202,262471398990104467994314973190),(203,102266259734690),(208,8523422693281852891271),(209,76171329511625752231428252),(212,17114333280),(216,13208337187768711503919),(220,3210030721795574898692),(221,7969952816526467080339),(229,564565947730717414970379796612),(230,1098986623591686278),(231,4624919275725802233863661182189600),(232,8560158544446727987336),(234,106115355779234),(239,4219251281450241898250381701554310),(241,513186355233304149532535233618764595011654),(245,14094852773211552800799),(246,12617949348),(250,103366241099909),(251,1098998720098902171),(254,115466288296754849356906558),(255,8523368650087532626056),(258,8117526774614171492486),(260,126035017979635242799349786),(261,999917878961578119),(264,9076897086833086128283),(265,87971198066697),(269,959366236768223379),(271,869298643609600157),(277,841868142865338989790855053332),(278,851279847053607069),(289,1148524020670759074),(290,869299742987010207),(291,1720444882952806462),(292,1013420427815624854),(294,9408699767386824523935),(295,4549814823795215699291035257717621498978050114),(296,59847953106111429574983815),(297,123158255353952),(299,1031430430090764457),(300,35062686128492424393801750),(304,1031445275242733721),(305,9076798003793396162710),(306,477901681540642181157739561119),(307,7969898751338826875015),(309,887298196832829572),(310,896305396087570564),(311,950348591616016516),(312,124804368744580),(314,1720444882952626235),(315,107599010100150317097787465),(317,9371914347487110922366),(318,125907236200617),(319,1013420430231675033),(320,117110606307506),(328,954875284611965060),(329,1026932878649892996),(330,1026937276696404133),(331,1026937276964839556),(336,564565040962565718358415966361),(338,1013428127148531847),(340,74357719601440902302261449),(346,8191327264457945718919),(349,963883583378350214),(350,1035941177416278150),(352,3894641113879649139858532746322005),(363,9003002017000365564103),(368,9003038028203050729604),(372,1022569908321500267456127115302),(378,206715166040137),(379,15053020595190753755202),(380,67705712652168438530211936),(381,8264857501485405077600),(382,124809335447748),(383,140203236565190),(384,932334193106534532),(386,2072672),(387,4686036001856158359583),(388,37782769222625340036915232),(389,119860593524899),(391,314470321470415540720478142508),(395,812121612837113087063264665670),(396,1842008532686258180),(430,5152341173534668555026307715653782),(443,990910679573143685),(446,1842030525603495980),(449,125907236135081),(450,120960776315076),(454,9408839395470833500310),(461,119860593524916),(462,1112510068736827602),(463,1823994134176776196),(465,58337607564905675761115289),(467,999917878962077846),(470,1013428127551529110),(474,35062686128491324949266464),(476,972895727280783495),(479,1013428676367425686),(497,126941712488478997090025498),(504,70125667467947571225632921),(508,106390158035981287140532256),(510,106390158035981287140098077),(518,1032479776197398126353835532365),(519,140203236565158),(525,1139534415280136405),(530,1135030266232471708),(532,6973441285741343375448),(542,519972560685230346670207241320874834755615),(547,1031441426146336915),(548,990910129817288885),(555,1148536116774953113),(557,1819512527466643500),(560,29319845722928921511714845),(563,314474552489441286233616810015),(568,1013431426689998984),(571,1612345298226036774),(573,15436906723),(574,9003056068993060544681),(576,107603142224867673034735684),(577,262470492037476332793191841836),(578,107598714970261185723138084),(581,1144031963700273247),(582,117110136520868),(586,1062977070777794724),(588,968384432145899670),(589,9003056068993060610221),(592,9408884439714182586569),(593,1031448573777617060),(594,1099008066954502340),(595,127005338443912),(598,1071984270166769830),(600,8412688192242479177875),(621,869298644079460514),(622,1139514621721690274),(623,7859128224801036189853),(624,65894390187793823386845316),(629,125906699329705),(633,9335097462319832473764),(634,1135037413527748780),(636,9298059812248247607377),(637,8781695141208057897161),(638,125906229469331),(639,1031427681311695017),(643,631423777164660392066855305378),(644,869296994543542434),(646,761195758468907153),(651,1589840494832894014),(654,20771540433842114880613154476613959702),(655,1148555906575147164),(656,8523368657784919343254),(657,287233524764600933983921111057),(658,15385134060406556999730),(675,73751411787505797157691526),(687,71939646596761015184359593),(694,4612154446120787550228),(696,7969952817076222886035),(698,1144052860663316666),(712,134153036538019),(720,76168193389470842753155196),(725,972895727750684819),(726,12986944728738130296861),(727,124826092160020613624643610),(728,12618144951404268740681),(729,1026930678283542597),(730,869283249036984348),(731,56828391438636113689259408825965535314),(732,945855437886111891),(733,14352044320389790793794),(734,1032479775975951629076266516540),(735,3547447),(736,869283249036443676),(739,1099004218327802025),(740,3547421),(741,3547423),(745,14499618272979467206722),(746,8560329705974398263431),(747,990909029500002437),(748,1031430429688086685),(749,972888031169290373),(750,963883583378350217),(751,14942340130748496445506),(752,126035018123768025208995866),(753,3910984495092619116572),(754,1098997070630109389),(755,12148039780),(756,15385147562958430838861),(757,972888031773270166),(758,1032474637598514425730978979908),(759,8523368657784919367830),(760,3449161),(761,3481929),(762,3514697),(763,10201579616),(764,4706043976286440924873786215661721),(765,7969952809929397239961),(766,187475121995864),(767,92368775725188),(769,623995532539951399431013286044),(770,7933005268139679883414),(771,8560329674634894049415),(773,3449175),(774,9408879927867479834831),(775,3514711),(777,1026900988382969956),(778,900800198816596040),(779,954843394345042004),(780,105562915258500),(785,3514721),(786,1134987379439861884),(787,972895727683575944),(788,1143994578694602878),(789,963850593599782998),(790,1035908187637710950),(791,4686035993059998212127),(792,4612154443372075573308),(793,7859218305040390627481),(794,3383655),(795,4686036001856426803260),(796,7969898772232433639560),(797,33551602663459632861003820),(798,9076798002144061571207),(799,1765480330611507246),(800,1819515279198765102),(801,8191327264457945768071),(802,12986944728738130272273),(803,977365238222078024),(804,83572682702980),(805,1008886589873487968),(808,972885831676248197),(809,2109610786955935926285395390889992),(810,42208120793700367761561216358061629525),(812,98965845491844),(813,657604719426961424),(815,9335151507164830122148),(816,4280108547545120710678),(820,314473646274705433077383626784),(821,418469978528418460660499406933),(827,14020097521899197530204),(829,9003051565391419875492),(830,8449581680390435315848),(831,9076770979996205637767),(834,6678284360167790911561),(835,972869339471618183),(840,1013420428419637401),(845,8560104494653659881605),(850,58034675061659177300262984),(851,9298190443029546213532),(859,1013420430365892761),(862,70125630574459423940616337),(863,8191327264457341788313),(864,106390084249006641502658592),(865,8301940149613870915734),(868,604183655912882370899107586198),(869,7969930299079226892424),(875,972883632921452694),(876,2089112),(879,16376045731),(881,106390158035981836896362576),(884,107598678058758090038738980),(885,711649014467035166),(893,67707742059733873673289824),(896,6678284360168126455881),(898,1040457421158785193),(900,69822845645164964259471429),(902,17114333308),(903,8302007721203017785480),(904,69823657410009289765077124),(905,1035937877538299975),(906,8596993480850920480900),(908,761196308224721029),(910,67707742059738821945401367),(912,37222724842570485575304488550442655829),(914,881448370657337257603008897060),(916,17114234976),(917,725165861937332252),(918,631407755355397291372656123989),(928,1144039663100477545),(930,1139528917520195737),(933,180877448249432),(941,1026930676807311390),(953,1026937276695650388),(965,1540282755446382614),(967,572025877991956511),(968,314474552895283167754157989920),(969,16913301621),(971,15302295669),(972,314474552969070144048996196384),(973,125357748813929),(974,1148538315999994054),(975,1135032463845720169),(978,959377232287178888),(980,959377232891216025),(981,8458230324885248585012813404741700),(1013,869298093987987519),(1018,8456732779),(1023,116561655111769),(1024,103366958043230825345597513),(1025,123159665344601),(1026,1720444885033271358),(1027,1720444885033271327),(1028,12617996333166656921622),(1031,3416421),(1032,968373436022988947),(1033,1098984424098644125),(1034,8560325171035266678918),(1035,3383639),(1036,1720444885033295903),(1037,3416445),(1038,2535603292888472296343975930331168),(1039,2535603292888878138225496202870864),(1040,106389051217824415410806801),(1042,12617996333166656643094),(1043,8560262140434176327816),(1044,3383679),(1045,689133764974657566),(1046,1098999269854716051),(1047,16577429685),(1048,9002984002601856082053),(1049,7969862721992052097160),(1050,13208364209916567396422),(1051,977380085454241864),(1052,4686036001856561020990),(1053,67707742059733873673289873),(1055,869283249036984350),(1056,7969682573058013659166),(1058,64987179143083960426365063),(1061,3416405),(1062,2352999702804366491168061698342932),(1063,977386682524008520),(1064,13023824702788267032646),(1067,945889557857576023181557948438),(1068,977386682524106824),(1070,990910679573217461),(1072,8191327264457543114887),(1075,67101249760377172994998414),(1076,8006589573650897764380),(1077,9335178535359059820653),(1079,134153036538003),(1080,7933005284632488460420),(1081,103366241132713),(1082,8560185559446818193543),(1083,972894631259349149),(1085,1134990675491397717),(1086,98966852280416),(1087,1044941227764777096),(1088,8781695141207319584934),(1089,88521223381088),(1090,127554691555464),(1091,3449209),(1093,1040442026653720711),(1096,106390158035981836895911967),(1097,972883632921452680),(1098,1044941227764793480),(1099,905329639316308104),(1100,968373436358566035),(1101,74357940935342691024781490),(1102,240188780772721991280060792854),(1103,869298093920936096),(1104,8560320698775009566884),(1105,74357940935341590908985522),(1106,8560262144832491298952),(1107,274854729019115366590001463342),(1108,9076798003793396162695),(1112,2535603292888472287334577115463712),(1114,8560081976655388745861),(1117,38388006895682650980876319),(1118,968391031363379333),(1119,240188780772721991280061104160),(1120,1026930679088848965),(1121,314466089824209518745889587232),(1124,14020592917858611003484),(1127,864795044452089884),(1128,1720444882952634419),(1129,7121298999746992791697),(1130,1040457422434017446),(1131,8560320698775009263749),(1132,240188780625143531241661005846),(1133,134154580041892),(1134,7748434239113395355795),(1135,9408947493956987871391),(1136,7674606730971398152334),(1138,113260906021007),(1140,1098997070764351684),(1142,74357239914028594649227462),(1147,7969880755084138324101),(1148,118757994471559),(1149,38388006927205649147723805),(1150,38388006927205099391909917),(1152,468426044132204566),(1154,124807187701924),(1155,15235195044),(1156,968391031027835033),(1157,9408911461862038323366),(1158,1040457422433992870),(1160,117658348609669),(1161,15101067388),(1162,1035933473250549831),(1164,13208332683068834390054),(1165,106692389603476584385929298),(1166,9076870068535266418886),(1167,9002984002601855557765),(1168,103366958029716727928602697),(1169,1720444885033402430),(1170,1134993975838171159),(1171,9298185943824139460677),(1173,314474552489441286234153926688),(1174,972894631594852533),(1175,887303695062114436),(1177,9408812373322977894601),(1178,119860593524928),(1179,1067469673342738564),(1181,7969961827575153287318),(1183,7969952822025367494789),(1185,14093884498193632993367),(1186,1040453574143418569),(1187,9076798001594171465878),(1188,869298644079050780),(1193,1032316),(1195,1148544913740849353),(1196,8560194582591139094664),(1197,812120101421584151194838286344),(1198,108312969494662),(1202,1144020420103487504),(1203,1720444884026376251),(1206,9408947490108965724326),(1209,70126220906306276918108296),(1210,8523368657784785150088),(1211,73752887684684622807498884),(1214,9372080983420290474079),(1215,99139185693987378546917384),(1216,2576175539736011349473519827648544),(1217,2576175539736011340464119670374431),(1218,122408425186410819356295234),(1219,138005085331620),(1221,106115020128413),(1223,574473094970082794893887996036),(1224,8560262142083443769477),(1226,1720444885033402462),(1228,99139259408901681300668424),(1229,9408902454662783434928),(1232,9408947490108965724358),(1237,549707643026093256057979797638),(1238,1693417238478651465),(1242,124826276897696022006521938),(1243,63778253305456582278062212),(1246,287233524764609941183981158429),(1249,1540282755446382623),(1251,972883633055670422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719914,get4 s2719914 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719914 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae363872b0279 0x114622884591269 0x28c36c82c10115 0x100c38642c18e5a) (w 0x17dc160c72d0582 0x17de053890088b3 0xe3c1b9859f0279 0x1c2448a470d907e)) (q (w 0x212c40b83750726 0x15141af864f0c9a 0x1584396c2bf076e 0x1dec373812d0d4a) (w 0x240405380ab0e1a 0x1c82386c3b70a8a 0x167c3f184110b6a 0x16661c783730b32))) (q (q (w 0x1862397c0a31201 0x40c00c804f01ae 0x104436381b90192 0x165c384878506f6) (w 0x205c1c9829d0efe 0xd7c327864d1096 0xfdc01383b70a8a 0x4b422580a70e16)) (q (w 0x6615f80ab0dce 0x1582081c0d70205 0x1b9c09686a50032 0x1dec39780a70156) (w 0xedc2a2870d0b32 0x28c16084590116 0x178200cc2c10e52 0x13f432d41b98ace)))) (q (q (q (w 0x13c030805b0d1e 0x112e35b87748583 0x19aa22cc0190d75 0x195437f45678806) (w 0x1cbc2b387fd0156 0x1d5422c80a30fca 0x169c00c876f0f0e 0x18da00cc0190f0e)) (q (w 0x100c184803b01ee 0x1ae201dc433076e 0x1a8c01d80a38b46 0x28c351403b8032) (w 0x1aba01dc03b0ada 0xee351803b0b4e 0x414051c0d904c9 0xc940eb807284cb))) (q (q (w 0x914132810104be 0xbec37940738146 0x7b40ab85a70df6 0x28e41f838f06e6) (w 0x89c47e85a70da5 0x10cc22080a3042a 0xc6412740a38032 0x169c3f14195832a)) (q (w 0x14240c4424f8452 0x9960ac8257099e 0x6421983050fc5 0xec04585a70146) (w 0x13dc00684aa8147 0x4142c684c701b2 0x11d436380010efe 0xfdc20884e708e6))))) (q (q (q (q (w 0x23040188489090e 0x13ac0a781530efa 0x159401381ed105e 0x2cc06440d98eea) (w 0x2bc0814105809e 0x16dc253877e8207 0x414081861900b6 0x18dc36388cf07ee)) (q (w 0x3a406c821511fa 0x10fc21d842b06be 0x1dec373812d0e16 0x193c206880f1096) (w 0x193441488170aca 0x11041db85450ac2 0x186206cc0190866 0x7b40f8815703ce))) (q (q (w 0x28404f81948207 0x186402d85b6813f 0x8ac38484fd0efe 0x205c056809f06f6) (w 0xd7c327864d1096 0x1dd401383b70a8a 0x158404fc77b01d2 0x151408281030092)) (q (w 0x4b421f843b076e 0x10cc3bd84410dce 0x3643c285510032 0x28e01d808b0146) (w 0x1d8c056c5a70ead 0x28c00c843301b3 0x170440b89c28147 0x19ac2b084050c9a)))) (q (q (q (w 0x24020cac3b70a8a 0x65441f822b8156 0x656051803b0116 0xe3c1b9845f0e41) (w 0x7b40bd825e85f7 0xffc14e88a682f7 0x89c47e863710d2 0xcc40da817b042a)) (q (w 0x3240668393132a 0x29c20688171052 0x240411b864f0c9a 0xd7c2b288390ac2) (w 0x9c00c83b70a8a 0xec051819505f6 0x17dc37d43098116 0x5ea192c38f06e6))) (q (q (w 0x29c49280c9048a 0x24040f68153028e 0xc2412783250b4a 0xec051819505f6) (w 0x2ac395417b8116 0x19ac4808405014e 0x6561c783730ef6 0x654096822b0dcd)) (q (w 0xbee202866a849f 0x28c01d824f0115 0x6d4320424f82f6 0x16c44ca85df053a) (w 0x205c41483ff0726 0x193c326872d081a 0xd7c2b288390ac2 0x1dd401383b70a8a)))))) (q (q (q (q (q (w 0x64051819501d2 0x5ec127808b0076 0x13c2fb80c88613 0x27a081c5510206) (w 0x205c20081050b62 0x8ac326872d0dce 0xedc2a2835f0ac2 0x1e1408180490032)) (q (w 0x93c07487750612 0x28c0bd819508be 0x1b12024c08b0076 0x1d5c43e813305f6) (w 0xe3c1b98720813f 0x5e40bf84ac8207 0x265411b84f704be 0x16943b641799072))) (q (q (w 0x229a0bcc17902f7 0x18dc20681b507fe 0x9c2b28839132a 0x642d888290c9e) (w 0x193440b8393053a 0xd7c1db85450ac2 0x5e410a817b0146 0x3241c982990e26)) (q (w 0x193405388171052 0x15141af85611202 0x3a43ae8757076e 0xec051809f0206) (w 0x6602480190116 0xee0c08715030d 0x244a024c5a30ead 0x37404e409f8b4e)))) (q (q (q (w 0x3a613f87748147 0x1e02081c3110595 0x162c21987df0b4e 0x13642b0864d1052) (w 0x641db854509aa 0x100c2cf87de82f3 0x1fd426c84d30af2 0x1584327881b0f02)) (q (w 0x5e43fc83b70a8a 0x6742f140198032 0x1ca0bdc1b502f3 0x1ce11381f510e6) (w 0x1ca0bfc5050955 0x4ac09e4073824e 0x7240b58186832b 0x13b4266849283eb))) (q (q (w 0x93e11881ec8457 0x21d213fc4f3032d 0xbee03386b709a2 0x9fa184c4c90c0d) (w 0x6dc26e84ff120a 0x133c13fc1850312 0x252188c15900ce 0x13c31240958806)) (q (w 0x24dc249432580b6 0x100611681ec86f7 0x9fa206c53503e5 0xc2213fc159110a) (w 0x54c0cb430980a6 0x11060f881ed03ca 0x2bc32c4459845a 0x16c027827088e7))))) (q (q (q (q (w 0x13f4266827f0456 0xa1424a427f82b2 0x11e4115448789de 0x65c006817e892b) (w 0x139e05985a089b3 0x13b605980af0c51 0x5ca279c1250e31 0x8543f544ff836e)) (q (w 0x85408e825e8acf 0x51c0a481828adb 0x2bc05986188b17 0x166641086828b2f) (w 0x16862ed85970199 0x61a2d8c54d0cbd 0x2212284c8850a12 0x12522dbc71700ce))) (q (q (w 0x16dc34e449582b2 0xa2c0ad867a8bb7 0x19c00685088bc3 0x178e2db87028a13) (w 0x1a8a16fc2df094d 0xc4639e870b0622 0x1a8c03384a70881 0x12dc3bf873d0e16)) (q (w 0x144a2fbc0190efa 0x14140e4855f05be 0x13741118583045e 0x1df425b877f0bee) (w 0x154400c84b50e16 0x168c3ba873d0092 0x168c02487750622 0x1df424a877e845f)))) (q (q (q (w 0x6411784bd0976 0x168c39e80490aa2 0xaa628182a8845f 0x93216fc34b0735) (w 0xd14234424b8496 0xd16014892e849b 0x121a1e3c3c70835 0x150433b441b8996)) (q (w 0x8ae2a6822a890f 0x24a154c4c50551 0x1b7c22c4093804e 0x1256264850888b3) (w 0x16f2220c5910881 0x155c16b44cb8a92 0x50e134814285af 0x1032134c5350a0d))) (q (q (w 0xb940fa440d8a4e 0xe1c18f829305ce 0x5842c881e5032e 0x123c1028005034e) (w 0x14dc2c3853d0716 0x7b42a8842103e2 0x12e40c541618462 0x69e2a6827e8317)) (q (w 0x9a20a1c4d70285 0x56411541f58296 0x36e06d8114840b 0x9b2115c4dd0881) (w 0x3941fa42698562 0x1d9425b876681cb 0x8ae2a8822a84ff 0xa4e35884b70d65))))))) (q (q (q (q (q (q (w 0xb9603384a70455 0xb9e25e84b70f69 0xb9c3d984bb0fcd 0x1ce4280890a85cf) (w 0x157a18fc149029a 0x64428284a70bba 0x54005827087eb 0x2cc23944218022)) (q (w 0x11ce1b588dc8883 0x2282247c29912fd 0x235a253c4790982 0xf8a25cc47902b6) (w 0xf8e21d83630ad2 0xc2c008801504d5 0x10a146c28f051a 0xade15b84b3067e))) (q (q (w 0xa8629985350541 0x225a19fc5db0e05 0xef43d8443b80ce 0x141e1b1892089af) (w 0x135a137c30b04dd 0x80412344d78776 0xd1c204846a848f 0x1a5c09186748813)) (q (w 0x14ce2c887068a13 0x19822a6c4f70a25 0x205c1748801048e 0x47c37f42479052) (w 0x52421d87168ad3 0x15a62b486dc8b07 0x4fe0308129027d 0x1b9c34185970a19)))) (q (q (q (w 0x48c00684c70d36 0x1b1c0c781910efe 0x150c0b0822b048e 0x22c385877d0eae) (w 0x19c26782f2848f 0x254a2c8c28707ae 0x1584326882903d6 0x15dc05583950a32)) (q (w 0x4fc11541eb8776 0x1d5c373870b0d06 0x39c3be413f8b46 0x16f63cb85430457) (w 0x11a41a08349027d 0x195c40b862303d6 0x117c2de85610c9a 0x254a09fc08b0776))) (q (q (w 0x15dc0f585a3048e 0x15843268817027e 0xeec22f808b0b7a 0x22c0d38048827f) (w 0x165c067413f827e 0x213c37380670bae 0x4ac06942478eea 0x1d74372883700ce)) (q (w 0xfdc0f5824701ce 0x195c40b862308ca 0xeec22f822f0c9a 0x1dd20f5c13f0116) (w 0x11a2123c75d01ce 0xbbc1a0829910a2 0xf5c03384cf0b22 0x14642de8247050e))))) (q (q (q (q (w 0xeec22f81eb0ac2 0x17aa0f5c13f0116 0x29c12c44cf87ae 0x117c3d4824684b3) (w 0x22c09f81eb023a 0x10cc2ca8786827f 0x1fba09fc5a3027e 0x18fa0f5c4d50316)) (q (w 0x62c48c85d30366 0xd94054418b83d6 0x6c02385c30006 0xa740b382cb05a2) (w 0x168c3514003804e 0xbba023c13f0037 0x19c223828704d2 0x1df2054c4b907ae))) (q (q (w 0x51c054413f897a 0x8ac35840a9894e 0x1a8c114890482cf 0x59c0d38159040a) (w 0x12dc045845f02cf 0x1dfa0d3c049008e 0x1aa20d9c6b301ce 0x16dc17241eb848e)) (q (w 0x12f40d981eb0036 0x12d4045845f02ce 0x11e0d38049008e 0x59e3bf84b70ef9) (w 0x69e3be84bd0ee9 0x1dd20d9c4bd0da9 0x1ef20f5c77f0976 0x1d72102c7f30976)))) (q (q (q (w 0x1aa2115c7670976 0xc12123c6b30976 0xa8c1cf4047808e 0xd44005426988b6) (w 0x75c469429d8696 0xb2e027864a8547 0xc6c23683eb0845 0xb4604781070202)) (q (w 0x22a14ec79d0539 0x140c48e42e589a2 0xd4629683a4860b 0x1d821b2c99104d5) (w 0xe6a1cfc75f045e 0x149c1a8435386a6 0x11b62a2875e86a3 0x129e2bf85150b01))) (q (q (w 0xe9c1d583ed08b9 0x1a04031875c87db 0xbfc020840e88bb 0x57c48388d6881f) (w 0x14d429e83a48a33 0x2261e180888aff 0xfdc20184490c2d 0x160600c87788893)) (q (w 0x1f02165c05b0595 0x12ba2c8c22f008e 0x15741568149029a 0x11341cd45978e3e) (w 0x19fc1b245b788a6 0x15740a083d105d6 0x11c1cf4365855a 0xc54081439f8ec2)))))) (q (q (q (q (q (w 0xc5626285968207 0x1232100c2010cc1 0x178a2cbc1470296 0x120a2dec4b50976) (w 0xcf408945c3865e 0x128a2e9c3a71356 0xcfa0a6c14d028e 0xcfe00c84b50976)) (q (w 0xaf2251c5830e05 0x169c39145db8666 0x1c6c19f882b1032 0x1c2c0a58147091a) (w 0x128a2eec0090d3a 0x1c6c337888705ea 0x51c34e870b091a 0x4e412445e38296))) (q (q (w 0x17fa124c69d0e16 0x2064370812b0c0a 0x178c2ee82490e46 0x123438d833f0c56) (w 0x24385814b028e 0x1a742de8013001e 0x155429942498e0e 0x1c0431b8727042a)) (q (w 0x17ae1e187070806 0x17ac39183cf077d 0x178c2ee82490c2a 0x1c6c19f862b0b7a) (w 0x1c1c0a58147091a 0x3c004869d0e16 0x167c38542498026 0x1c8c38085e6867f)))) (q (q (q (w 0x1c1c246871b067e 0x52e39a814b028e 0x52c34e84a30e15 0x2439a82490c52) (w 0x14ca0a5c00f0026 0x52c38382290aa2 0x8e44b3414b8e16 0x51c4c5870a8493)) (q (w 0x1064209830a867f 0x123620886848617 0x128e027805b0c55 0x14ce11784030ff9) (w 0x212c407872506e9 0xacc18245bd8a96 0x17762278262860b 0x34a2f1c4ed0199))) (q (q (w 0x178e09685e30046 0x1e1a2f3c0970f95 0xe24015827b077e 0x1f2c2a983670796) (w 0x17c44cc890c8bd7 0x11ac329861f040a 0x1143de83c502ee 0x1ef434a83490eaa)) (q (w 0x33408e8137019e 0x9ec1c383f704e6 0xd9c1e583890056 0x1f2c2f387870aa6) (w 0xa320bbc5eb0fca 0x1c441d583e50676 0x1aea102c55d06ce 0x105c005417782ee))))) (q (q (q (q (w 0xacc476433b883e 0x155c3b7446b8aba 0x17ae24c86ba8bcf 0xd9c2f585e712ed) (w 0x9ec35d45e78056 0x1aea015c02b0bce 0x5dc3aa802b0796 0x24243b7402b8f96)) (q (w 0xae3e5802b0d76 0x5de2a0840b0a45 0x1dba13dc1a50689 0x12c405f434581ce) (w 0x18cc0ac80cd11f2 0xf5409c85e30ede 0x1e1c01587cb068a 0x5da015c7550d76))) (q (q (w 0x7640c140bf8246 0xd1620b838682ef 0xeaa291c5571059 0x16743ab45e38162) (w 0x17ae21989808bcf 0x138627082a70015 0xf9419a831b0735 0x2dc0588658866b)) (q (w 0x17fe09587568bef 0x22d21a6c34d06a5 0xd7c426435383ae 0x1b12302c4030a92) (w 0xfcc2ba4607823e 0x2fa108c2110a7e 0x26429f43f3878a 0xe1c1c483e9040a)))) (q (q (q (w 0x11e42ae855306ce 0xc162ae8304840b 0xa34252c4ef0949 0x196410283050736) (w 0x11e439d85d50972 0x154c25a87070456 0x19c3504097812e 0x175c2fb420592ea)) (q (w 0x81419a86a1051b 0x9fc39d89450bde 0x25e1b380970f36 0x25e04b83cb0d41) (w 0x1db2102c5b70719 0x22a415e44298852 0xfcc34042bd8f3a 0x1d8400c875e8aeb))) (q (q (w 0x1cea2dbc3cf07aa 0xf2c1d245d580c2 0xf4435f45ef86ce 0x18ae09086a10dca) (w 0x24a31fc46f0ec5 0xe4c404801f005e 0x212c40b837906ea 0x10cc231861d0c36)) (q (w 0x7a40cb401f86be 0xa4432c8383013a 0x1ec39d84f30e0e 0x44c0df835b0f36) (w 0x2d419a83eb022a 0x1504077801f0ec2 0xd0445d86e5024a 0x1d8c1e083f70eda)))))))) (q (q (q (q (q (q (q (w 0xc6c211830307ce 0x12421286a10ebe 0x21841ac85d2805f 0x2d4092802f07a2) (w 0x7c45d87610dca 0x150419a83f70682 0xfac3b183c10eda 0xc6c21186a101de)) (q (w 0x7e3af8049084a 0x1e6c17f840f0575 0x179c3b7402f8456 0x7e237801f0127) (w 0x7c077c4130699 0x49c12081168577 0x19643ab86e501ae 0x157c3b7816f1176))) (q (q (w 0xccc19c82ff095a 0xd041cd8427066e 0x1db418d833507ee 0xaec3b183bb0092) (w 0x154c23e80970ec2 0x7c39d84b908f2 0x35e25a879b0456 0x8f43ab82a30dc9)) (q (w 0x15f42c78215046e 0x187430d881b1052 0x1dbc2b2843308c6 0x35c181802f06b6) (w 0xc6c1fb83410e76 0xeec024876d0a82 0x25c3b082bb0ec6 0x2a4350402f803e)))) (q (q (q (w 0xdcc41b83888153 0x1b9206bc369057e 0x29c09588d9086a 0x18e414c84cf01a6) (w 0x105c36286810246 0xdcc15f88370ec6 0x22ec3b7411780ce 0x2bc29f86e50ab2)) (q (w 0xe044ae84cf0132 0x7640338189022e 0xfa41b487570d42 0x2663b183bb07ee) (w 0x22ec08bc59d0edd 0x34c057813b0dca 0x9ac04e86a10ec6 0x1c1c144837f05c6))) (q (q (w 0x26429d83eb06d2 0xfdc20b80a90342 0xbc1ac87630776 0x7c04b87610576) (w 0xd04024876d096a 0x35e06b86a08483 0x68404c852b0482 0xbc1ac84b50152)) (q (w 0xaec024876d0682 0x1cec00f80970ec2 0x154c14380d68133 0xbc00f809904fe) (w 0x7e18d802f05be 0x2d437288bb0125 0x157413186a1005f 0x44c04381008133))))) (q (q (q (q (w 0x118c21c86e5016a 0x158410a86570c46 0x4c41f585410c6e 0x7c3b1809907be) (w 0xd041fb83350eda 0xc6c211830306b6 0x24c2378049084a 0x1a0431583b48133)) (q (w 0xd0404c8359055a 0x7c2a0833507ee 0x1243b6846f0ec6 0xf2c01782628133) (w 0xbe2ae83f70d42 0xe6c19985ef0d41 0xc6c19a8341005e 0x1243b6846f0ec6))) (q (q (w 0x24a017c0990aba 0x195c31184630866 0xd0401787610ac2 0x1d8c00f854107ee) (w 0xbe024876d08de 0x1d843ae89450ebd 0xbc1dd83c50782 0xbe19a846f0ec6)) (q (w 0x119a04cc31b05bd 0x16743b780a98872 0x35e05a86e50eae 0x35c4a385270711) (w 0xcd41fb834105aa 0xd64340812306ce 0x26420b86c50eda 0x20c42fb40998092)))) (q (q (q (w 0xd9c04c83a706a2 0x1a843b0875d0ebe 0xcd41dd83c50782 0x3bc3b140998762) (w 0x26604c863e81af 0x59439d843b0ead 0x138c248876508ee 0x193440d8635090e)) (q (w 0x149c29885610c9e 0x150410282630ede 0x4841da40ef87a2 0xd5c34087630263) (w 0x1b942a0834106b2 0xf9c07781a1816a 0xa6427082d505ba 0xc6c19a83f70e0e))) (q (q (w 0x1d9c00f80490eda 0xe9a077c099005e 0xfdc1e880ef0342 0x7c024876d066a) (w 0x44a077c6a10132 0x1ee2ed803f00f6 0x6fc043821f05a1 0x1ec4338115074e)) (q (w 0xcd438386e5016a 0x1242ea811d005e 0x105c1f580ef0d42 0x21c21c8116810f) (w 0x77418d834f0736 0x2d403d83a6810f 0x109408f83cb0dca 0xbc02483350d8a)))))) (q (q (q (q (q (w 0xbe08e845f01de 0xfac01780870ead 0x118c18d834f0736 0xed42b086570c46) (w 0x1243b68541003e 0x1a8404c83f70682 0x2d41e583a6805f 0xc0c19986e50846)) (q (w 0xbc340835b0242 0xd0422f83b50d42 0x150418d833507ee 0x26400f80490eda) (w 0x35a017c63f01de 0x158432b86230dc6 0x643af85e70ede 0x7c04c802f0ec2))) (q (q (w 0xd04024876d0a82 0xe741d5401f87ee 0xf241b3801f051a 0xfc2017c0670d96) (w 0x11541cd407b89a2 0x1744db4087889e 0x35e0f085ae8133 0x1cea077c60708c9)) (q (w 0x12fc182402f805e 0x10dc1a184628227 0x15e40bd8994822f 0x1934103881b1052) (w 0x158441c86370c9e 0x8ac2db417b8aca 0x1d8c43e86c30d0e 0x3220d0c03d02de)))) (q (q (q (w 0x3220eec03d009e 0xf402786c50266 0x8ac05f81448483 0x1182131c3b10eba) (w 0x20dc3b0840506be 0xec413182bf07a2 0x1a0409586e5019e 0x5bc0d081dd026e)) (q (w 0x686120803d009e 0x140c781c50075 0x1b9201dc1a1009e 0x8dc41c8439020a) (w 0x167412f876d0ede 0x8ac1e281d90b46 0xec10f81330eba 0x13c44b86c50e0e))) (q (q (w 0x684027806f0342 0x7762db80d28077 0x774120c4b51129 0x1b14099803b0ec6) (w 0x90201dc1a1009e 0x1db20eec1a1009e 0x2fe1e2839f017e 0x58c0d28511011d)) (q (w 0x75c0c38181099a 0x13c00280bf0d02 0x58e0ee803b0342 0x1d7c0b187a90eb9) (w 0x58e0ee87610032 0x1d720d2c0b70191 0x13c0d08263912e 0xc1c2cf876e84ff))))) (q (q (q (q (w 0x1104372827f077a 0x1db43b185b701a2 0x6943b0839f02c6 0x58e027800503ba) (w 0x2fe1c780bf04c5 0x2fa0d2c04f0771 0x13c0d287610482 0x1a0443e803b0342)) (q (w 0xed20d2c163026e 0x1d741a4806f0456 0xf443af846d080a 0xec405f87610796) (w 0x4dc34081a50482 0xec0b1811d10fa 0x148201dc04f0342 0xfbc27040bf8572))) (q (q (w 0xa342f18947013a 0x149c1c282830e0e 0xd9c1e483870a5e 0xabc01786a0813b) (w 0x1cea017c75d0792 0x13c045416380ce 0x17dc02d873a8343 0x10ac20f80ee834b)) (q (w 0x20643b7838d040a 0x193432b88290c46 0x25c1b385410ac2 0x221c0fe40ef87ee) (w 0x119430d861f1052 0x47c3b78439047a 0x1d1420e86c5040a 0xf2c1b380ef0eda)))) (q (q (q (w 0x332077c3f7012e 0xf2c0d286e50bfe 0xf140b1875c83bb 0x3be0d281dd01de) (w 0xbc02e8659013a 0x4dc3ab402f8eba 0x18844108681019a 0xa6421582cf0be6)) (q (w 0x149c13983ab0752 0xd9c0778387070a 0xf1404b80450796 0x6940ee80d9005e) (w 0xbc4498756805f 0x15d443e409d8796 0x1b140698757026e 0xf2c0178097013a))) (q (q (w 0x165421c876e813b 0x158432b862308ca 0xa3c1e2811f0f2e 0xe1c1c4876307ee) (w 0x1d142a783c70d8a 0xf2c1b3809d0eda 0x25c05a86e50bee 0x7c03d873a812f)) (q (w 0x25c3ae828d0512 0x33a00fc3cb0bee 0x7e00f802f0796 0x1a82017c0e10171) (w 0x38c05c407b803e 0x2760df8084812f 0xa601483210521 0x25b205cc0b51065))))))) (q (q (q (q (q (q (w 0x62a06cc52b0a4e 0xdc444d40e1893a 0x58e1b888a281df 0x6e20c5c5550935) (w 0x7fa0d2c36107fe 0x5e20dcc26d04d6 0x5b41164179840e 0x103427586a70956)) (q (w 0x6fe263847902b2 0x40c2438313062d 0x195c2fa864f1036 0x2652081c5410ac2) (w 0x12e20eec805036a 0x155c43741fd8986 0xbe0f4802e83ff 0x222082c12b0209))) (q (q (w 0x134c0bc4089897a 0x81626a863a82f3 0x18120a4c14906c9 0x9e42de42418766) (w 0x63e0c783f484c7 0x9fe3dd84bb0fe1 0x6fc28284590d4d 0xa362f081b88507)) (q (w 0x1bd20b9c2fb02e5 0x1a8a148c6f7096e 0xa0c3bf42a38b4e 0x155438587750976) (w 0x5cc184828c8507 0xf640c48185036e 0x15540ac828300ce 0x5ce38584b509fa)))) (q (q (q (w 0xe5c05380ab1081 0x10441ba8601102e 0xa6416c86910d8e 0x112c3ba885904e6) (w 0x5cc3be84bd01d2 0x6422f87850eae 0xedc1af8545045e 0xe0a074c2a30116)) (q (w 0x3a20b9c1550bf2 0x340bb40e98b4e 0x11e40c5815904ae 0x6de14284a482ef) (w 0x1554382815906f5 0x142c0c4425788f2 0x95c0df8493004a 0x11e42aa870502b2))) (q (q (w 0x3a43bc41bf82ee 0xcb410242578eee 0x2654231830f036a 0x48c34442839072) (w 0x13041458496850b 0x2c405b864a851b 0xcbc19889948577 0xcb41958994859f)) (q (w 0x36e09280da85a3 0xb563e480e90fad 0xb4a16cc3d5079e 0x17406542dd924e) (w 0x6ec2d582d480bb 0xb6403380c1064a 0x6ee09c87848197 0x249216ac2d901a6))))) (q (q (q (q (w 0xe3c40480a7032a 0x1ff421983b306e6 0x1f8c35c85a90116 0x55c1a942df81d2) (w 0x4f437e869309ce 0x1db408e811f0246 0xb7c40b861b0b5a 0x12d41b9838f0db6)) (q (w 0x1f8c3fe84330032 0x1ae407485a90116 0x1cd4039876c85bf 0x59421d879e85c7) (w 0x2344113820309d6 0xb8c37e823d0eda 0xdcc1c7813d014e 0x4cc04584330032))) (q (q (w 0x16fc35c85a905be 0x1ff430786710c22 0x2022171c0e90fc6 0x4cc17182fb8e3a) (w 0x10cc2d4808b05be 0xecc1b9838f0ffa 0xb7e35c80e90fc6 0x1e120adc15b0311)) (q (w 0xefa16fc2df0b3a 0x37408042d985b2 0xb8e15686bc8203 0xbfe05b80b10c49) (w 0x6ec06680cb01a5 0x32e3f183d50116 0x117c3a980e70f09 0x8c46d40cb8196)))) (q (q (q (w 0x9fa0ddc557123e 0x1cd425a879f037e 0x143c27d41bf8196 0x134440a89910312) (w 0x9fc156881484ff 0xbfc0ab890709a2 0x1f5c1e88499016e 0x19c06587c905be)) (q (w 0xc16294898684ff 0x236a184c58912a5 0xfbc07543178a5a 0x3ec29383a9021a) (w 0x79c2dc81f3041a 0xb7c3eb80cf064a 0xc5c0f680cb0f92 0x25f44de894881f7))) (q (q (w 0x30416a87e30f0a 0x1f5c08e80fb016a 0xf0c0df854505be 0x32c3e4827f0f76) (w 0x16ac19240fb83da 0x1f5c18480fb01a6 0x3ee06587c905be 0x32c3e485450ac1)) (q (w 0x13e427e82dc821b 0x6fc0228061064a 0x1f2413f87bb0786 0x47c2d642d58196) (w 0x1bf44be87851292 0x188c16a80c9016a 0x162417a86570bea 0x1f2416f87d712a6)))))) (q (q (q (q (q (w 0x9fc0df87bb0196 0x4ac4be85ac85bb 0x47406587c91292 0x7b416e87850612) (w 0x187c443810c85bb 0x3ec1e787e305ba 0xf0c0df82df0fae 0x32c3e4827f0f76)) (q (w 0x1b6c20283b481f7 0x151409b813309f2 0x1e1408e87bb0786 0x32c3e4827f037e) (w 0x3243a582d4821b 0xf0c0df8545021a 0x1f5c17f827f0f76 0x55c06587c905be))) (q (q (w 0xb643c2410d81f6 0x55c17f810d0fc6 0x1f2416f87d701f6 0xf4413340cb8196) (w 0x32c3a940fb816e 0x6ac19384f48197 0x18dc079817a821b 0x221c1fd83e308ca)) (q (w 0x10cc1dd86570c46 0x6fe21981dc8357 0x1a843af801f0ec1 0x34a00fc3c10776) (w 0x1d74350845d07a2 0xa6c4ad41dd823a 0x121c0bc857c84cf 0x26b20bcc5650a82)))) (q (q (q (w 0x11a213fc5450786 0xc4c2bc42d58686 0x56a16cc40708c6 0x10e4410415b80be) (w 0x4ac09b86e50d02 0x5c422042dd803e 0x209410142ff8256 0x19cc33785bf0c16)) (q (w 0x1b9440c823d0627 0x133c0b280a705fe 0x1d5c35088370876 0x1243b682bf003e) (w 0x1ec3b0843306e6 0x110217fc73b0ec6 0x6543b281d902b6 0x1804243837508fe))) (q (q (w 0x100c2a0801f0cba 0x6425a835f071e 0x1a843ab878f0dca 0x1db439d82ff0ebe) (w 0x10cc4da87630092 0x1d7c2b2801f06be 0x1243b6876305fe 0x3ce07981a482b7)) (q (w 0x10e403e812103b9 0x1d5c05c86e5047a 0x7c350806707a2 0x100c2b282bf0e76) (w 0x1db43b182ff0ebe 0x1260ad87610092 0x5cc10680db0469 0x10ac18681150736))))) (q (q (q (q (w 0x81422d8995130a 0x1243b187590ed2 0x168c3b681d904be 0x1d5c39d86a10256) (w 0x13dc27785128173 0x10ac043899506aa 0x83408881150102 0x2e40cc84d90322)) (q (w 0x19944148623022e 0x1db42b2857d0cba 0x11e412f85a3042a 0x12ec0ec855d0226) (w 0x1c1c25a879b0456 0x1243ae8763003e 0x1cec01d807b08da 0x2d411d8239046e))) (q (q (w 0x1d5c11e86e50256 0x168c21440818d42 0x1d8c00f81d904be 0x4ac04080878e76) (w 0x1a8411b823d0dca 0xe0c2d940818eae 0x1a041a482d304e6 0x914064850d008a)) (q (w 0x64c40c86e5016a 0x17d431182dd010e 0x158432686571052 0x1d8c39d801f0e0e) (w 0x11b43af80490eba 0x21e3ab86a100f6 0xe0c01482550359 0xa60ec84f102aa)))) (q (q (q (w 0xd24340811d11c1 0x22ec042834100fa 0x136437281910872 0x7c3838029048a) (w 0xec024875d0ec6 0xa62b284790e76 0x1f4164856d0995 0x206421c88bb0cda)) (q (w 0x143447240858aca 0x10ac27b81190956 0x197441488050b1a 0x4ac12f82150afa) (w 0xa404286e5016a 0x1d743b1801f0aca 0x1a8403d846d0ebe 0x1d5c0ec84b50102))) (q (q (w 0x11e4089855d0e76 0x124043879b0456 0x64a014c757028a 0x1d8c014875f0806) (w 0x804174402980f6 0x20608e80c880f7 0x17d4133804508d2 0xa6c1cc80a70d42)) (q (w 0xb640d5807b114e 0x195c311864f1036 0x8ec41489430aca 0x1d743b487591072) (w 0x158432688170092 0x10cc1cf876d0a82 0x1d8c00f80290ec2 0x250c03d88a70686))))))))) (q (q (q (q (q (q (q (q (w 0x206c414862305b2 0x193432b81ab0476 0x1da42b088390c9e 0x10cc3ae801f0eb2) (w 0xe7c3b685650a82 0x1d8c02480290ec2 0x182c0fd8398810b 0x144c1fd88c8810f)) (q (w 0x19bc4a184f7114e 0x10cc11d80870cc6 0xb7205cc5650a82 0xe6405380c90c46) (w 0x19c4350860b00c2 0x1a0405c88050cde 0xd241a38343058a 0x7c3ac87690682))) (q (q (w 0x12d43ab81d90866 0x1d841cf876d0976 0x1cec3ae87630052 0xe6205cc049010a) (w 0x149206dc2cd0426 0x65a088c1f90722 0x6bc06285350146 0x5940b4806f095e)) (q (w 0x174408888250406 0xa6c14f81430bbe 0xe1c13980db0532 0x102c1b5838b0d8a) (w 0x1b8c32c83f707f6 0x188c16e803b05b2 0x16fc40d860b0be2 0x19b433786710d42)))) (q (q (q (w 0x1da438388050ce6 0x1504219801f0eb2 0x12f425a87570aca 0x11e42e381fd0976) (w 0x1e6c2a9873b0456 0x1d7404a875f010a 0xa43b0839f0eda 0x1be05c87630092)) (q (w 0x171418c80a50041 0xbdc205819b033e 0x15f42bd80010b76 0x20a440d862305b2) (w 0x1d643b4866d0ce2 0x862b28541003e 0x81420384e9103d 0x1da40108943114e))) (q (q (w 0x1504219801f0eb2 0x8611d82390aca 0xfec1b1891b08c5 0x85432c80910042) (w 0x1c1c35083a30076 0x7642b28433003e 0x171c0fe84bb0eae 0x154c39d822b08f2)) (q (w 0x1db404a875f0f36 0x1b9405c8763073e 0xa7c14d806f047a 0xb1c16180290ec2) (w 0x86024875d010a 0x7641d1818f043d 0x229c36283290d42 0xb644a183fb0816))))) (q (q (q (q (w 0x198c30f866f0dc6 0x8ec3728021010e 0x171c05c806f047a 0x8ac25d855308f2) (w 0x1d5c04284b50f36 0x15042b280950ebe 0x1d841cf84330eda 0x1c1c024875d0052)) (q (w 0x1d8c00f87590ed2 0x7e05680930e76 0x863ec848b1255 0x18dc24a84b70fa1) (w 0x1f2014c215043a 0x159401dc11f047a 0x122c37884030fb2 0xd040ef868a8093))) (q (q (w 0x14ac45d81210552 0xf411b84590042 0x4f412f889f0fa2 0x5ec09984b7105e) (w 0x1bc424580490da2 0x13440e880290746 0x1c043d78067112e 0x200c0ec87d30e3e)) (q (w 0x100c2a0859d0fb2 0x168c06580e70f7e 0x622010c5a70f9a 0x13f40ac84cd0946) (w 0x860ec80210f9e 0x7a014c4db003d 0x32c35c40498452 0x62a042c04700df)))) (q (q (q (w 0x822043c479097e 0x24e2b581e10472 0x2fa051c4050f91 0x147c00f40a5816e) (w 0x1f5c16f87c8815b 0x36e20183788173 0x21c2088c4330481 0x37e2b7844d01be)) (q (w 0x23a208ac4351385 0x126208bc557039a 0xf044de41198162 0x51619184f48287) (w 0x6920aac70f0115 0x119416c82830212 0x159421c883904ea 0x195c311864d1052))) (q (q (w 0x193c40d8487033a 0x100c1e085450ac2 0x1f5c04280b88213 0x2e62a28142810b) (w 0x20a431182d90505 0x193432b81ab1036 0x158410c82170c9e 0x15942a083bb0c6e)) (q (w 0x159c31b41438816 0x102c367415b9072 0x16443e641698806 0x58e0b1801482e7) (w 0x1ba0bdc0bb017d 0x63e10a82291306 0x64628182b30959 0x15241af83b301b5)))))) (q (q (q (q (q (w 0x5fa06dc22f05be 0x23dc00f419382da 0x45e08b801e8333 0xea0cfc0b51275) (w 0xda41a2403b8872 0x6ae10a84ca834b 0x9ba0d6c4030f56 0x14f417041dd8016)) (q (w 0x8bc3bc41df92ee 0x440ee41e18eee 0x7e628b846483bb 0xdd20b1c1e902c5) (w 0x7a61af83b30806 0x3961b6844f01c9 0x7a0fec227003d 0x2d44e342018bf6))) (q (q (w 0x100c08486368407 0xa9c0cf41098782 0x8262628880833f 0x84e181844d0579) (w 0x7a0f3c1e7003d 0x204c00f415382a6 0x7be0f7801e843f 0x7a0f9c1f3003d)) (q (w 0x87400f41f183e2 0x896112801e843b 0x7a0f6c1ed003d 0x155c00f42278aa2) (w 0x8ae2aa801e8453 0x7a0abc157003d 0x88400f41e583ca 0x88e111801e8443)))) (q (q (q (w 0x7a0acc159003d 0x8c400f415f82be 0x8d642e801e8463 0x7a0e8c1d1003d) (w 0x24b400f422d845a 0x8ee484801e8473 0x7a0d1c1a3003d 0x241400f424189ba)) (q (w 0x99e483801e84ab 0x7a137c899003d 0x13f400f42758f56 0xa6e258801e8507) (w 0x7a14fc571003d 0x137c00f42b3927e 0xb0e275801e857b 0x7a0e6c1cd003d))) (q (q (w 0x1b2400f42c59022 0x86e10d801e858f 0x7a164c8bd003d 0x20bc00f405580aa) (w 0xb4e16b801e859b 0x7a073c0e7003d 0x18cc00f42d78d0a 0xb862a3801e85bb)) (q (w 0x7a174c701003d 0x176400f41f583ea 0x996132801e85ff 0x7a13ec27d003d) (w 0x1cc00f42c18582 0xc0e200801e80e7 0x7a18bc40d003d 0x21bc00f424f849e))))) (q (q (q (q (w 0x5860b0801e8633 0x7a188c311003d 0xa8400f42818502 0xc8628c801e8543) (w 0x7a191c449003d 0x148c00f43258b2e 0xcb619f801e8653 0x7a0ffc1ff003d)) (q (w 0x62c00f417782ee 0x32e065801e8317 0x7a182c305003d 0x123400f41bb8376) (w 0x1be037801e865f 0x7a010c021003d 0x63c00f4085810a 0x21e043801e831f))) (q (q (w 0x7a0d6c1ad003d 0x43c04e401f83be 0x43e23c828c813b 0x7ba0efc3cd12e5) (w 0x3aa110c1e50442 0x99c24b428d87d6 0xd9c1e489328667 0xf341b38234866b)) (q (w 0xce62b2843c866f 0x541d680b10545 0xcfe19b84190826 0xa2431680b70d65) (w 0x11ac1d6833f0712 0xf34153844506a2 0xcc0aa434586ce 0xa9c1d6833f017a)))) (q (q (q (w 0x20c418040bd879a 0x556153835106ce 0xa940aa814b0689 0xf3419f8445017a) (w 0xad40a58154817b 0xf342228345017a 0xb9417540bd867e 0xc2c005826d04d6)) (q (w 0xcfc1ab80bd0022 0xf3419b84130832 0x26e2a1809a817b 0x1d1a0a5c22f05bd) (w 0x47c44840218042 0x2a608f80a882ab 0x622117c36b12ed 0x79c23942a5896a))) (q (q (w 0x1ab40108778856b 0x2641eb867c85bf 0x77204cc447029a 0xda404c831b0696) (w 0xf5c11c8261088e 0x53634f8099850e 0x772029c0530115 0x9f20eec36b06d2)) (q (w 0x215a0a6c14d050e 0x8e641488170866 0x161a0a1c4330285 0x9862b1851b0902) (w 0x9f604582c30ee5 0xa1e113804903e1 0x232175c15703d9 0x2540a5408d826e))))))) (q (q (q (q (q (q (w 0x10e41e28838812b 0x1ac425e86a88603 0x5a405186da8617 0xf3c09c81708147) (w 0x110c03c810a82e3 0xaec157807680f3 0xa7c15980bd04d6 0xc9416e80990542)) (q (w 0x2661b383cb0476 0xf2c114819912ed 0x8404c823b06ce 0x87414682c48133) (w 0xc940e6826b03fa 0x80c11d80550452 0x12421340bd8796 0x82c03b83e5059a))) (q (q (w 0x33c36b8139006e 0xc741e580b711f2 0x262085c0550476 0x8ec08580bd051e) (w 0x9740f640998042 0x55c04540bd81a6 0x22a05ec0bd0217 0xb2c04541998312)) (q (w 0x32205ec007017a 0x6f42c9825d0742 0x16c0e28181060a 0xa4121808b02ae) (w 0x6062ad8009044a 0x6060c082eb0e91 0x1240dec2eb0115 0xcbc1fb80ec8407)))) (q (q (q (w 0xbac0af87db05ae 0x7140c440ed83da 0x22c25a815f00b6 0x104419786370fb6) (w 0x8540fe80290da6 0x1f9410180cb01da 0x2f41d886470302 0x2404c80210f82)) (q (w 0x2f40b8808a817b 0x5dc30940bd8042 0x12ec25e862d0116 0xa0c3ed40ed896a) (w 0x56a0afc4bd0116 0xbc36981d50822 0x20a440386f304de 0x57c39182f50c9a))) (q (q (w 0x8ac23c821082e3 0xebc14c80890fb6 0x85447d40898aba 0x8ac17f81f10da6) (w 0x6060fe81ec82ef 0xcbc37486d3029e 0x1f740bb87db04f2 0x195c40785f50112)) (q (w 0x5c417a842b0c9e 0xdbc0f385a30196 0x16ac1d88545058a 0x16240af80c9008a) (w 0x191c3e082bb04a6 0x2f42d3864b0b56 0x120a044c0210132 0x3e4036806b01ae))))) (q (q (q (q (w 0x19742e585c900f2 0x159411e857d0cce 0x6bc1f0859d0fca 0x85410e802901d6) (w 0x47406a87df0e46 0xcbc323835c80db 0x1f6c166836f0b12 0x104403681f10456)) (q (w 0x20fc2da81370d1a 0x151404488830256 0xb1414380cb0f82 0x192c0f380270576) (w 0x8404c80bd0b4e 0x1f6a036c5a704a6 0xaa408987b105ae 0x2fc15c83ed0a72))) (q (q (w 0x72a03cc5890aba 0x1ec4028808b04ca 0x201c337888704fe 0x1400783a70856) (w 0x104403c87dd107e 0x2dc3e0812b0b6a 0x8644148338800b 0x40c326823d042e)) (q (w 0xf0c13f84bb0c6e 0x1414c82af0f62 0x9c20880790fba 0x16d441f812b016e) (w 0x168c06540058f82 0x1b4129800500a3 0x9fa002c0990042 0x9e4374880f0c9e)))) (q (q (q (w 0x2260b7808a80f3 0x53c25d854500f1 0x564045407983da 0x7b403c87db017b) (w 0x7c203cc7dd04ba 0x20a05fc52b0a76 0x10c15b84b30386 0x4ac12e80bf0112)) (q (w 0x1e42ae82b9026e 0x2dc0028647018e 0x8403680990f82 0x2dc0d080c8800b) (w 0x1e60ec808a8087 0x8403680050085 0x2dc0d080d0800b 0x1b40028139079e))) (q (q (w 0x20643e540058042 0x206433c40438dde 0x79c0f9406d8d2a 0x26618a81b88107) (w 0x34637681090f79 0x1b5437a840502a9 0x1b3206bc3c10fda 0x263a075c6ed02aa)) (q (w 0x21fc132815710e2 0xf4403384d10b06 0x4c2081c2bf0232 0x1bac07684030692) (w 0x150430a86170cb6 0xc43de41138ffe 0xc631887ed0f96 0x13340b486370bfa)))))) (q (q (q (q (q (w 0x21fc0c08215096a 0x39c3ff815705d6 0x18dc018411988be 0xc410a81ec8063) (w 0x13342b0864f1096 0x40c2a087ff10fe 0x39c0b4859d0042 0x4c6002845f0116)) (q (w 0x35a075c0eb0f79 0xe8c075804305ae 0x20a43118031042a 0x193c32686571096) (w 0x5a42a087ff0ac2 0x51c0a981590063 0x39c08181d90262 0x22c2ce802108be))) (q (q (w 0x6cc3664043800a 0x8741d1875b0076 0xb9c3a0800d0aca 0x7440c4818702b2) (w 0x5a402184b50b16 0x40c3ff81d90b3a 0x117c04580e70042 0xb5c30b4043800a)) (q (w 0x2dc19186150c26 0xb0c06482950162 0x10c0fe81330302 0x39c081859d0232) (w 0x84045800508be 0xd74162404380a2 0x974166811306de 0x30406385a30196)))) (q (q (q (w 0x117c07381030256 0x306030805b009e 0x83c01884d905cd 0x2fc12f815302fa) (w 0x40c0ec82cd03da 0xb14009845f01ce 0x63c3a040d78506 0x35c11280310eb6)) (q (w 0x39c08187ff03b2 0x4c2a080c108be 0x3b408440eb8506 0x18a430b86150dd6) (w 0x13d419381068227 0xed41a08513028a 0x65c26c81c105ce 0x14ac12f815302fa))) (q (q (w 0x7f40c080dd0a4e 0xb1414180eb043e 0x9c089801303ce 0x39c08187ff03b2) (w 0x10c060805b009e 0x117c2ce80210116 0x3ae0658541000a 0xb02039c32d00e5)) (q (w 0xdf2083c4bd0692 0xbdc07c824900d6 0x1edc3668689114e 0x10bc2e48829020e) (w 0xc34333865d0656 0x10842be88b1103a 0x340c981910aca 0xb9c3a0849d0aba))))) (q (q (q (q (w 0xa401881af096a 0x3540718215044a 0xb14141802f01ae 0x40c3ff81d9004e) (w 0x117c060806101ce 0x3603980cb0a82 0x185432d80ed07e5 0x4c0064017802e)) (q (w 0x16740758073002e 0x1422f80e70206 0x18402d804f0042 0x36065808b0086) (w 0x1ae36a81230581 0x1ac16b82850d99 0x35c11280310ee6 0x1cc00b80130506))) (q (q (w 0x117c073810303b2 0x304030805b009e 0xc606887ac802f 0x98c03681210de9) (w 0x1f2c18086ee80d7 0x1934414803100d6 0x8dc17385610c9e 0x53c0a9817d09b2)) (q (w 0x37416680bf04be 0xb1414181fd0302 0x5c08980f50026 0x9c0658541001a) (w 0x39c08187ff03b2 0x18402d804f08be 0x22c2ce80430182 0x362d18021000a)))) (q (q (q (w 0x1bbc12f82370601 0x1cc3e5827d0f5a 0x28c20181fd0266 0x40c00685a30196) (w 0x22c073802103b2 0x162ce800508be 0x812006c1e90295 0x81c19881b504d2)) (q (w 0x19a445f85eb033a 0x1524201879100fa 0x10cc2b283b306be 0x15241d985ea802f) (w 0xeec21988388043 0x54c0ec83a28063 0x10e04581ed028e 0x7c200bc0a1002d))) (q (q (w 0x22a027c5290a6e 0x1ce1ed806b81ce 0x192a03ec005071e 0x1e3c3ad40a18226) (w 0xc1a051c0190e82 0x28c01586ef0ee6 0xc64060c22b0147 0x1f410088f90142)) (q (w 0x1674002802709ae 0x8c02185a30196 0x1cc069407d83da 0x1f6002838f00fa) (w 0x28a050c2c30115 0x30c48880a112ee 0x4ac2ce81ed071e 0x14bc00284d700fa)))))))) (q (q (q (q (q (q (w 0x1cc06740c38a7a 0x144002838f0186 0x7c406080ca80e7 0x7b403982870502) (w 0x135c2ce807d0256 0x39c00f4073800a 0x167405080a30452 0x8c00284d70256)) (q (w 0x1f403980c703da 0x39c3e0401f80a2 0x1f94379878f0116 0x2ac1894023800a) (w 0x1ce3778819047a 0x19bc08e860b05f5 0x15941c7858f1256 0x5c2e0407d8806))) (q (q (w 0xa4444586eb0122 0x44401386f90032 0x81200bc005023a 0x6741038331093e) (w 0x230c00b823f039e 0x4743c887990042 0x100c03e823704be 0x39c0b2807306be)) (q (w 0xb0c175843b03b2 0x8c002838f0916 0x22c2ce801f0086 0xfc19e809c802f) (w 0x18c12f82ed011a 0x259413983411076 0x4840f4846300da 0x212c30d8671023a)))) (q (q (q (w 0x182440b860f113a 0x4541b9835f096a 0x14cc2a080190156 0x122c00b802b0dfe) (w 0x140f6838f0046 0x5e2ce801f0086 0xe3c00b806b1005 0x5e2d38051000a)) (q (w 0x39c03083db01a5 0x4dc002838f0876 0x32c2c48022803f 0x94c2d380170092) (w 0x205c3c540218b4e 0x15f40b2865d00e6 0x15a407a8565003e 0x4f40b480a70a3a))) (q (q (w 0x15041dd808b01ce 0xe3c010859d0916 0x32c0fe8215000a 0x5c12e85a70092) (w 0x127c2af87c4803f 0x1e2c1cc84f70532 0x12d432e88170472 0x5a405386370afa)) (q (w 0x8541c780e7032a 0x169c10e822503fa 0x15042198565003e 0xeec00b80490196) (w 0x622010c08b000a 0x55c152402382ae 0x1f2c276801900b6 0xe3c07381950b3a))))) (q (q (q (q (w 0x5c12d85a7000a 0x86010808b003e 0x78a015c5a700d5 0x20a41de843f05a2) (w 0xb2c011403f8c9a 0x12d412d80070116 0x41417c8194800f 0x1f0400c80070116)) (q (w 0x169c00f80210056 0x1600b8005071e 0x22a003c1850115 0x50404c4017912e) (w 0x1aba00fc3d1071e 0x14141044021800a 0xae1e8819e8047 0x190a021c57301c9))) (q (q (w 0x156c109405188aa 0x1ae317814a80c7 0xcca036c6c10295 0x142d040738456) (w 0x23626a88a680fb 0x22a048c51504c1 0x54c045409983a6 0x2860e2808a813b)) (q (w 0x22a051c1d70115 0x131c04540c1899a 0x31e264808a8187 0x22a068c1db0115) (w 0x72404540d582ea 0x3760e3808a81af 0x22a030c0610115 0x19c045406580ca)))) (q (q (q (w 0x16e02d808a80cf 0x22a02bc0570115 0x5ac045404b8096 0x3960b6808a81c7) (w 0x22a02fc05f0115 0x61c04540e78306 0x3ae00286188117 0x3b61e8806705dd)) (q (w 0x3d6172806512b1 0x12a207cc5591341 0x9c4280831f04da 0x40e2ac80c30c52) (w 0x18a2082c0eb0c91 0xd5c0ef41038206 0x44604c8198820f 0x26604c80d7032d))) (q (q (w 0x44e03382e505e1 0x45635c80470d55 0xdda08cc1a10209 0xb9441341238676) (w 0x1e7420b80de8257 0x41206fc3350246 0x12b2057c0b3015e 0x662059c2b10112)) (q (w 0x143bd412381a2 0x1a40f841318d5e 0x1da034c229070e 0x944744037806e) (w 0xce019803680ef 0xa6c0f380bd03e5 0x13fc00340378452 0x15c09141338332)))))) (q (q (q (q (q (w 0x26540d885c280af 0x11d4187858d106a 0x140405941378aca 0x2740cc40b385ca) (w 0x4e60718035032e 0x4f606180e502fd 0x2c00880150209 0x462d287768017)) (q (w 0x560de83190c31 0x4c209cc13901cd 0x16043bb41418ffe 0x7b413981aa828b) (w 0x1ce06080bd00e6 0x6640a3c05b0209 0xc0c11080d70272 0x2f411580830182))) (q (q (w 0xba4039877c82a7 0x1dfc13f864f0282 0x16543c287750eee 0x412039c59b0ef6) (w 0x260098009001e 0x4c2007c59d00e5 0x42c08240138782 0x2dc058813300e7)) (q (w 0x44604e81108283 0x19c1e88141019d 0x50600782e50d46 0x4d40694155828a) (w 0x240a986a282af 0x7d410681ee82b3 0x92c01c80990236 0x4440038199007a)))) (q (q (q (w 0x1b9c033813308a2 0xd7c00484610d46 0x8ac20d81590d8e 0x1e140b38403017a) (w 0x4c0f087790ef6 0x5040aa84b5001e 0x3e3bb814104ae 0xe600380410265)) (q (w 0xf605180650331 0x7a007c59d001d 0x31c03380ed0516 0x10646a8089055a) (w 0xf440a4829d003d 0x82405980c300ce 0x255c29c82ad0a02 0x31e0f281f2803f))) (q (q (w 0x2f4115813d032e 0x3b60048479010e 0x1dd407682e90ef9 0x46c00f86a28237) (w 0x7e00785590612 0x30c06b80e50115 0x7e00f877a8237 0x50600f814b0ef1)) (q (w 0x12840cb81630205 0x8ac0db810f027a 0x162423c8087017a 0x21e05980c30ab2) (w 0x43e3ba80ed027d 0x10ac21a88df0dcd 0x4040868512827f 0x3dc06986c705b6))))) (q (q (q (w 0x35414c88bf023a 0x2fc08180d901f2 0x8540de801503da 0x3406d847f094e) (w 0x30c2c4884b1036 0x2cc1af84030aee 0x140409f80670efa 0x29c040400d8ab2)) (q (w 0x182430e839500da 0x46c0cb813f001a 0x14042ac80670222 0x1a8c043835f0186) (w 0x5043bc8145021e 0x151400785590012 0x16743bd801f0026 0x12c05d8250801b))) (q (q (w 0x32007c2b90112 0x14355400d8b36 0x36006801f8eee 0x12e3be80050d61) (w 0x2a036c35905c5 0x1dc0694081882a 0x109c08b810501fe 0x18c31e8037063a)) (w 0x156c1e5823b00aa 0x1654351822906ce 0x63801a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,314468809833471633322033012780),(1,59489890207579535826675440385354440720),(2,1581209),(3,127554490237064),(4,163),(5,14631420108),(6,2089172),(7,1040449722094067847),(8,139103322144852),(9,15033114709),(10,134153305030790),(11,110513871962248),(12,6980034645),(13,2072728),(15,1736788),(16,15033966688),(17,1040449724912885926),(19,67),(20,106115557081250),(21,968387732828315801),(23,118210050646163),(24,4686036001856762339390),(25,9076770979996406718599),(27,118761551626387),(28,1044961570743156872),(29,38387896215218208723165213),(30,1044945627421900945),(31,513186355233304156485002466593046312591430),(32,1040457422434017433),(33,990912328974688415),(35,16980287575),(36,16980123837),(37,1867876),(38,8560262138234951311495),(39,2056380),(40,972895730904850567),(41,13490004103),(42,120960709206169),(43,127554355863685),(44,62871559003799854209179781),(45,10268778629),(46,7969898751338826875013),(47,13490004101),(48,10268844169),(49,77077507511634893032980672),(50,13490069641),(51,13490135177),(52,940899719710407028085709815924),(53,572005537026842655),(54,8560329699926144655505),(55,2064508),(56,7563957791726800871560),(57,11074158726),(60,1581233),(61,8376922399833125869474380828450879),(62,972888031169339545),(64,1139532216055480524),(65,16375906451),(66,16913186940),(68,15503515783),(69,127555161342088),(70,33551455035463848864268334),(72,7221164290312465483973489165377604),(73,1878070867628875802),(74,572010484829167689),(75,986406527840805011),(76,12483698850),(77,206714964738121),(78,1417381),(79,1843324),(80,12953460911),(81,12953460881),(82,8523368657784918974599),(84,38388006895682650443603997),(86,140204578439324),(87,87421443301508),(92,3837359668178192695325),(94,1876133),(95,1859772),(96,1908965),(97,1908967),(99,16376094884),(101,16912687228),(104,1450129),(107,1450159),(110,11879702673),(111,631415616694129672019758039197),(112,59485508650031222213458178638443257922),(113,11745419399),(114,15503581351),(115,127555161342116),(116,15100207189),(117,84122438516868),(118,16510673125),(119,74357940935342691024519315),(121,1032479775164267866584403681309),(122,110514207752337),(125,968384431541919879),(130,9798992004),(131,8560329705424642711688),(132,38388006927210596950097951),(133,1351813),(136,15570673800),(137,972891882211819673),(138,83571205922900),(140,84122438541444),(141,15503581320),(145,127554355863688),(149,972890232944377992),(152,1835104),(153,1044961568394117254),(155,34897343597550057887119129673395410492580658888748),(156,8560127016499953287303),(158,135255434215599),(161,314474552821527718305911554077),(162,117661972824168),(163,84122438541446),(165,8322211925),(166,15369674953),(168,160531650748420),(169,125904954302617),(171,1013428673951506568),(173,3914940856760319666265607539228760),(174,102762421346446116274118676),(176,16980287645),(179,126459139588201),(185,139103255052384),(188,114852638899385029007622172),(189,8523368657784919023751),(191,9076843046387410395302),(192,12953354397),(197,127558718603437),(198,1751958533056086060),(203,102266259734690),(204,127555161325704),(208,10268778631),(209,9298257997024627933340),(210,1098998720098902173),(211,125357748912233),(212,17114333280),(214,1032479775533247790653750550596),(221,118761551110277),(222,1540229),(223,14093884498192760496175),(230,134153640575110),(231,4624919275725802233863661182189600),(238,117112150016204),(240,139102583947456),(242,1532083),(243,1466515),(245,126457260540009),(246,1540260),(248,16376103090),(249,16376021156),(251,1098998720098902171),(252,314470019017617731374748778528),(254,12953559197),(255,14295728275),(269,117108324352147),(273,16980091067),(275,2072821),(276,2007253),(277,2007269),(278,103915527094429),(279,73752887684684622135976068),(280,16980091037),(282,120960776315090),(285,118211795779737),(288,139100905914530),(290,869299742987010207),(291,126457260212329),(294,106389051217824415813468177),(295,16979886237),(298,15235252388),(300,45641229803505045830557778),(305,1032473428561973812063675949092),(307,1859748),(311,118208171581587),(314,1032498816114906718314473103428),(315,107599010100150317097787465),(317,108312969576589),(323,16980123826),(329,126459139260521),(331,1026937276964839556),(337,1843352),(346,959354142341644435),(350,959364588843057309),(354,118207836004499),(355,73752887684678023589863574),(356,118211795820677),(358,2023612),(359,1720444885033148487),(361,990909030104375495),(362,106389051217824415813804064),(364,7708187196958725059795520710180941),(367,1753174),(368,9002857874870361989254),(370,1908937),(372,563005485268770889),(378,206715166040137),(382,124809335447748),(387,4686036001856158359583),(389,125357748584553),(392,139103590490304),(395,2023588),(396,16376103059),(400,127558718496901),(404,120960776315027),(407,563005484463366173),(474,35062686128491324949266464),(505,4612154446119847567377),(508,106390158035981287140532256),(510,106390158035981287140098077),(516,106389051190796770332639261),(525,125907840344228),(530,1135030266232471708),(555,1148536116774953113),(568,1013431426689998984),(573,15436906723),(578,107598714970261185723138084),(583,99139259899807235830259720),(598,1071984270166769830),(624,8043748802220925706402),(634,1135037413527748780),(637,8781695141208057897161),(643,103366958029718377263194185),(644,702645114417979425),(678,1062977069368344687),(703,999917878962077875),(716,871567821409348409804527837215),(725,972895727750684819),(728,1139538264443338916),(747,990909029500002437),(750,9076784491345179041942),(751,14942340130748496445506),(754,1098997070630109389),(756,15385147562958430838861),(757,2576175539736011340464121482543136),(758,1032474637598514425730978979908),(762,3514697),(769,623995532539951399431013286044),(774,9408879927867479834831),(785,3514721),(787,972895727683575944),(792,4612154443372075573308),(794,3383655),(795,4686036001856426803260),(802,12986944728738130272273),(808,972885831676248197),(816,4280108547545120710678),(835,972869339471618183),(876,2089112),(941,1026930676807311390),(969,16913301621),(978,959377232287178888),(1023,116561655111769),(1031,3416421),(1035,3383639),(1036,1720444885033295903),(1037,3416445),(1044,3383679),(1052,4686036001856561020990),(1058,64987179143083960426365063),(1061,3416405),(1063,977386682524008520),(1072,8191327264457543114887),(1077,9335178535359059820653),(1080,7933005284632488460420),(1083,972894631259349149),(1085,1134990675491397717),(1102,240188780772721991280060792854),(1106,8560262144832491298952),(1117,38388006895682650980876319),(1120,1026930679088848965),(1148,118757994471559),(1169,1720444885033402430),(1173,314474552489441286234153926688),(1185,14093884498193632993367),(1186,1040453574143418569),(1198,108312969494662),(1211,73752887684684622807498884),(1217,2576175539736011340464119670374431),(1218,122408425186410819356295234),(1229,9408902454662783434928),(1242,124826276897696022006521938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719914 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x138203bc3c50d51 0x241e480df10ee 0x79c0778602810f 0x11ec438808705a6) (w 0xf240a682c9074a 0x8a42ca83670ab6 0x167400680630012 0x21e09d80d280c7)) (q (w 0x25740d2805b00ae 0x179401b800b01d6 0xf2c052823b0c1a 0x1674061822906ce) (w 0x18c00689450db2 0x3422b86a2806f 0xde2cd859d006e 0x8a41b383cb0bc9))) (q (q (w 0x18e061899a80af 0x113400580570d45 0x1674006803708a6 0xb9403388a4806f) (w 0x1b1c08f86e6814b 0x3ec02e81048167 0x35603380d280bb 0x1ddc3bd84030f09)) (q (w 0x36e43d86aa81b3 0x37e20f84170015 0x65a075c5dd0015 0x2412240ef8012) (w 0x3e6004822c81ef 0x902014c0090051 0x2415e40fb8012 0x40e00488708203)))) (q (q (q (w 0x262086c00902a5 0x2409c40998012 0xd2c15381128013 0x189c373410f87a2) (w 0x17c0298104822f 0x4e6117810480bf 0x4fe216843101c1 0x1de20a0c3c50261)) (q (w 0x443e441498b4a 0x5260a487d68023 0x12ac256848f05f9 0x1e1c01b8778829b) (w 0x261416a85de82a7 0x2020aac40907fa 0x5243e64081883a 0x3a402380108293))) (q (q (w 0x1f2a008c1730292 0x52c08a4149801a 0x30c0338106822b 0x3561e880d4820f) (w 0x5663bb80950ee9 0xf4405a802b01d5 0x30413385b08057 0x412065c0cb017a)) (q (w 0x39c0cc80350106 0x8ac06080790642 0x32c35c40eb817a 0x57c065801a82bf) (w 0x4340c582328037 0x7b40f981e50182 0xb3c01f40cb84ce 0xfec046864d1052))))) (q (q (q (q (w 0x250c16c817907ee 0x10cc0188143037e 0x206c2a086b50aca 0x188c32688290c9e) (w 0x2f406540318cae 0x6c2bb822b000a 0x6c07586a28037 0x2606b8008807f)) (q (w 0x4ea046c40b0151 0x13404c86870086 0x66400381330016 0x104033841b0072) (w 0x43406080bd021e 0x16c099400787a2 0x40c1784041820a 0x43421280068087))) (q (q (w 0xc42003c03f000a 0x20c02f404d8b46 0x1c35180790332 0x2f422f822b009a) (w 0x48c34140078182 0x1b1c02083f30342 0x434041877503d6 0xc5c076822b000a)) (q (w 0xb82026c0c1017a 0x6640738215006a 0x1a8c12380790c6e 0x8ac037804d01b6) (w 0x2f418b80ed0ffe 0x10201ac03f0182 0x20c07d82230012 0x168c2d886a304aa)))) (q (q (q (w 0x1c18b80ed006a 0x1e06080bd0456 0x54c004c0050d75 0xd400382de806b) (w 0x1a0a003c03f001a 0x26d4068861b0c8a 0x43403386c70332 0x12d41af83bb017a)) (q (w 0x1594219838f028a 0x52c006878702b2 0xd601f80050eee 0x8540fe85090bd5) (w 0xf40cc805305c2 0x1a8c11580bd00f2 0xeec01f86ab0806 0x6425a81150a8a))) (q (q (w 0x3435d80950d52 0x1c01a803f0d56 0xbe0178104800f 0x26201ac03f003d) (w 0x1040d08199018e 0x2f424e822b0106 0xa8c357403f8182 0x4c201fc007007e)) (q (w 0x15740764007800e 0x6c35980e90d5a 0x1e003803f006a 0x6f200dc1e501dd) (w 0x8a408789770b0a 0x1c02a808106ce 0x6f407f80d2806b 0x8a408789770376)))))) (q (q (q (q (q (w 0x15406f83cb06ce 0x40c2bf403f800e 0x206c3ba80690592 0x206401d866d0282) (w 0x1b9c36382c50a86 0x180c0fb83e50efa 0x8a40378565007e 0x1541fb83cb06ce)) (q (w 0x1a8c1e58035000e 0x1b201ac77b0ef2 0xd43bb403f898a 0xf244308104806b) (w 0x14d416340418592 0x2d432889770056 0x8a411d80570796 0xb2015c00706ce))) (q (q (w 0x2bc03a810b0512 0x33c08881250252 0x19c17280a500fa 0xac351402d87ae) (w 0x1222015c7770ef2 0xac01a404d890a 0x2d4137805c8057 0x19c067403587a2)) (q (w 0x21ac026405787a2 0x9d4027814f07ee 0x89c4078231049e 0x13e21b824c809b) (w 0x46201ac1250069 0x260a02ec0c900b6 0x93c10a806f01b2 0x2c4082810b037a)))) (q (q (q (w 0x33c373811d016e 0xf44033803501aa 0x1ba01ac6a30ef6 0xbd4174864f009a) (w 0xd40d387751182 0x1df42a5877b06e6 0xd601580070026 0x13608e807d0165)) (q (w 0x15c01f80b5010d 0x1c03383d102ce 0x2e421c8116807f 0xf44033804d007e) (w 0x24a01fc6c70ef6 0x173c0c6815501e2 0x3ec0a881af0b9a 0x57400e819b042a))) (q (q (w 0x98c2f682750c46 0x193c32b806f1096 0x1dd446082f505d2 0x1e043be803f034e) (w 0x1b1c20286a30026 0x9c01a80070ef6 0x22a00ec7790056 0xec403b803305ca)) (q (w 0x49c07b825e8057 0x5fc149403383fa 0x10e411e8839096a 0x38c01580330d32) (w 0x4140f280ef0142 0x7c416680bf00de 0x58404e810b03fe 0x8a4002818103fa))))) (q (q (q (q (w 0x168c037402b800e 0x7fc0de8104806b 0x7fc02f8042807f 0x206c172857d042a) (w 0x2064046866d0682 0x10e164840b0aca 0x144227812b0015 0xfc02f81030082)) (q (w 0x5a020c2c903fe 0x25a026c05301c6 0x8a4082860303ce 0x1fc422405186ce) (w 0x14402980bb01c6 0x15dc01580410052 0x1dc16483b1006a 0x10c34c4069800a))) (q (q (w 0x150c1d8807700d2 0x1401586970096 0x18da021c007006a 0x14410a817b0526) (w 0xd9c16483c90082 0x1c34b840b0aee 0x139421781368083 0x3c2bc815b0d66)) (q (w 0x20a401f812f0146 0x85c33a881b0c6a 0x193c32682150432 0x1aa42b0863707e6) (w 0xec34c80410616 0xd42b2840b0086 0x1ad42a1802b0d2e 0x1401386ab0096)))) (q (q (q (w 0x3ba007c01d000e 0x7c40f2809d009a 0xc640c0810b020a 0x1aba015c22903fa) (w 0x3e00e8005001e 0x19407a8071052d 0x1e4156867500b2 0xa4c08e81210682)) (q (w 0x36c084892b1176 0x1434b85a300de 0x8f421c802706e6 0x14ec27d403b800e) (w 0xa4c03784f7050e 0x2e449581f9096a 0x1401d8405023e 0xee003823d0872))) (q (q (w 0x163c13a83f70121 0x203c41482270092 0x9e4327864d00de 0xc2c35482f50212) (w 0x1421c823d0076 0xee003804b004e 0x1e417281110065 0x3ca020c26f00be)) (q (w 0x248a021c3f9085e 0xed400083410a9a 0x3d433a8509009e 0x10c09b86b3055a) (w 0x9cc03c82e509c6 0x18d441486230af2 0x85c40d85e9035a 0x193c32686570432))))))) (q (q (q (q (q (q (w 0x9c2a285610c6e 0x1a5c2b286b50096 0x5a000c007000a 0x3ba00bc0530112) (w 0x274085813d005e 0xbe2ae81ed017e 0xba011c0e50045 0xa4c00b80230052)) (q (w 0x1bc06d80410002 0x1c0098373000a 0x4c01d86990b46 0x600e8005001e) (w 0x435482e90069 0x7400780050096 0xb7c00e8021000e 0x77415581048003))) (q (q (w 0x175c08982350652 0x782007c3d7014a 0x16a2009c001071e 0x11c009401d8aee) (w 0x402009c00100de 0x30c08d81110036 0x24ac0fd889c8037 0x72010c3bb0866)) (q (w 0x1e12009c0130b12 0x168c042401d808e 0x8e0098001071e 0x17ac08d80650a11) (w 0x5c01f82150052 0x1a5c20581430526 0xeec00286b50056 0x193200bc0070a82)))) (q (q (q (w 0x26c018883900f6 0x150400b86a90616 0x14219804b0776 0x400380270452) (w 0x7b200bc0130046 0xa60fe8033013a 0xf4047827b05e5 0xa4284806506b2)) (q (w 0x1ac0108699023a 0x6425a830b00f2 0x1aac06d83bb06be 0x8c0038577000a) (w 0x41c7801707ba 0x22a000c013000a 0x4098401381ba 0xe405880728003))) (q (q (w 0xb940338057055e 0x5e1e783570226 0x55c2d588f9028d 0x1c0254019826a) (w 0x34c02d80ae8043 0x41c00b4023819a 0x1a8c1e78018802f 0x11c200cc0010b4e)) (q (w 0x15411d8977004a 0x2012c22906ce 0x943bb4029813e 0x5c3638775065e) (w 0xa8c0038005079e 0x8400c80010052 0xf54011401785be 0x440424019825a))))) (q (q (q (q (w 0x1b9a008c38f08be 0x3a010c699000a 0xf4c1ab806708e2 0x1a8c2d380008047) (w 0xc1a011c0010046 0x1dd40d38021077a 0x1c00080050032 0x4401180010546)) (q (w 0x4074801f0002 0x19c3d24001802e 0x3fc15581cc800b 0xd2c007811305e6) (w 0x1403381a50016 0xb9411483d710ee 0x38409f8506800b 0xad402e400b8686))) (q (q (w 0x1d6c0a6400f824a 0x39400780fd0dda 0x41407c80c50436 0x16c0d0803f0272) (w 0x30c280801b008a 0x1c2ac800d0452 0x41407180128023 0x79c04e810b01de)) (q (w 0x243c3401383ca 0x18c0b340098002 0x13d40e780d106b2 0x229421a840b0276) (w 0x1b9c05986c701a6 0xb4002884f0222 0x11c01b845f00ce 0x1c3ba82e50776)))) (q (q (q (w 0x524004801d0d46 0xdc16f859d0002 0x10d42cc40058012 0xafc00d801100c2) (w 0x3c0104011878a 0x4fc33080a70156 0x443bf847504ee 0xb7c02387930d46)) (q (w 0xafc0d3877d006e 0x7401380070002 0x18d4327880f05be 0x195c31185f50c9a) (w 0xdc1e2877d0136 0x2a007c0070012 0x423a800304ee 0x86c21582588007))) (q (q (w 0x85410685930c62 0x4c00a81050346 0x66407780890216 0x156428081110116) (w 0xc3bf811b0186 0x8a43518061015a 0xb7c0238793078a 0xafc0d3877d006e)) (q (w 0x1a0c06886c70816 0x3c36383f3000e 0x203c40b86350bea 0x26c327864d0cae) (w 0x9c3be801d034e 0xdc16f83c5057e 0x242ce80070012 0x60008149000a)))))) (w 0x24000859d0351 0x41b9800c8003 0x12 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h60 h74 h91 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1404 27) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719914 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u27 Z1358 27),Z2336,Z3707⟩,⟨(R Z349 u69 69),Z1735,Z2562,(R Z3901 u26 26)⟩,⟨(R Z718 u74 74),(R u101 Z1894 101),(R u120 Z2837 120),(R Z3981 u20 20)⟩,⟨(R Z1036 u92 92),Z2160,(R Z3184 u64 64),(R Z4073 u32 32)⟩⟩,⟨⟨Z61,Z1532,Z2374,Z3761⟩,⟨Z477,Z1782,Z2601,(R (R Z3923 u12 12) u26 26)⟩,⟨Z786,(R u101 Z1938 101),(R u57 Z2926 57),Z3999⟩,⟨(R u85 Z1103 85),Z2203,(R u128 (R u120 Z3304 120) 128),Z4092⟩⟩,⟨⟨(R u65 Z130 65),Z1582,Z2401,Z3824⟩,⟨Z596,Z1819,Z2676,Z3942⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,(R u60 (R u57 Z2947 57) 60),(R Z4021 u20 20)⟩,⟨(R u85 Z1170 85),(R u60 Z2235 60),Z3341,Z4115⟩⟩,⟨⟨Z184,Z1659,Z2444,Z3875⟩,⟨Z656,Z1853,(R u101 (R u85 Z2746 85) 101),Z3962⟩,⟨Z932,(R u57 Z2070 57),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z4040 u26 26)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2276,Z3591,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1470,Z2344,Z3718⟩,⟨Z385,Z1753,Z2567,Z3906⟩,⟨Z727,(R u101 Z1901 101),Z2849,(R Z3987 u32 32)⟩,⟨(R Z1041 u92 92),(R Z2167 u74 74),Z3211,Z4079⟩⟩,⟨⟨(R u65 Z68 65),Z1539,Z2381,Z3769⟩,⟨(R u27 Z528 27),Z1797,Z2641,(R Z3928 u12 12)⟩,⟨Z808,Z1958,(R u121 Z2931 121),Z4003⟩,⟨(R u85 Z1110 85),Z2219,(R u128 (R Z3313 u124 124) 128),Z4101⟩⟩,⟨⟨Z172,Z1589,Z2415,Z3835⟩,⟨(R (R Z612 u74 74) u92 92),Z1830,Z2683,Z3947⟩,⟨(R u85 (R u65 Z868 65) 85),Z2029,(R u57 Z2952 57),(R Z4025 u20 20)⟩,⟨(R u120 Z1215 120),Z2251,Z3458,Z4122⟩⟩,⟨⟨Z190,(R u37 (R u1 Z1678 1) 37),(R Z2460 u64 64),Z3880⟩,⟨(R Z666 u69 69),Z1864,Z2773,Z3967⟩,⟨(R Z959 u20 20),(R u121 Z2096 121),(R u57 Z3117 57),(R Z4044 u26 26)⟩,⟨(R u121 Z1280 121),(R u101 Z2310 101),Z3620,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1490 85),Z2348,Z3724⟩,⟨Z406,Z1760,Z2588,Z3913⟩,⟨Z771,(R u37 Z1907 37),(R u128 (R u120 Z2902 120) 128),Z3991⟩,⟨(R u85 Z1066 85),Z2185,(R (R Z3236 u59 59) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z115 65),Z1545,Z2387,Z3776⟩,⟨Z542,Z1801,Z2645,(R Z3932 u12 12)⟩,⟨Z814,(R u37 Z1970 37),(R u121 Z2936 121),Z4008⟩,⟨(R u21 Z1140 21),Z2223,Z3321,Z4105⟩⟩,⟨⟨Z176,(R Z1601 u91 91),Z2424,Z3860⟩,⟨(R Z616 u92 92),Z1843,(R u120 Z2692 120),Z3951⟩,⟨(R (R Z904 u20 20) u26 26),(R u120 Z2049 120),(R u121 Z2979 121),(R Z4029 u20 20)⟩,⟨Z1219,Z2258,Z3505,Z4126⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1704 65) 101),(R u128 Z2477 128),Z3885⟩,⟨Z672,Z1869,(R u120 Z2792 120),Z3971⟩,⟨(R Z983 u91 91),(R u121 Z2109 121),(R u121 Z3144 121),(R Z4065 u32 32)⟩,⟨(R (R Z1337 u74 74) u92 92),(R u101 Z2320 101),Z3654,Z4152⟩⟩⟩,⟨⟨⟨Z35,Z1520,Z2366,Z3756⟩,⟨(R u65 Z446 65),Z1765,Z2592,(R Z3919 u12 12)⟩,⟨Z775,(R u101 Z1932 101),(R u57 Z2917 57),Z3995⟩,⟨Z1076,(R Z2195 u59 59),(R u128 Z3294 128),Z4087⟩⟩,⟨⟨(R u65 Z126 65),(R u27 Z1566 27),Z2392,Z3810⟩,⟨Z551,Z1811,Z2650,(R Z3938 u12 12)⟩,⟨Z822,(R u101 Z1988 101),(R u121 Z2942 121),Z4016⟩,⟨(R u85 Z1166 85),Z2228,Z3328,Z4109⟩⟩,⟨⟨Z180,Z1646,Z2428,Z3866⟩,⟨Z647,Z1848,(R u37 (R u21 Z2720 21) 37),Z3956⟩,⟨Z924,(R u120 Z2056 120),(R u121 Z3036 121),(R Z4036 u26 26)⟩,⟨(R u120 Z1226 120),Z2267,Z3525,Z4132⟩⟩,⟨⟨Z309,Z1726,(R u121 Z2516 121),Z3897⟩,⟨Z695,(R u101 Z1889 101),Z2823,Z3975⟩,⟨Z1021,Z2140,(R Z3179 u64 64),(R Z4069 u32 32)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z2330,Z3663,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u27 Z1367 27) u59 59),Z2341,Z3708⟩,⟨(R Z350 u69 69),Z1749,Z2563,(R Z3903 u32 32)⟩,⟨(R Z719 u74 74),(R u101 Z1895 101),(R u120 Z2838 120),(R Z3982 u20 20)⟩,⟨(R Z1037 u92 92),Z2164,(R u128 Z3199 128),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z64 65),Z1533,Z2376,Z3762⟩,⟨(R (R Z480 u12 12) u26 26),Z1785,(R Z2615 u59 59),(R (R Z3925 u12 12) u32 32)⟩,⟨Z792,(R u101 Z1939 101),(R u57 Z2928 57),Z4000⟩,⟨(R u85 Z1107 85),Z2205,(R u128 (R u120 Z3305 120) 128),Z4094⟩⟩,⟨⟨Z139,Z1583,Z2402,Z3825⟩,⟨Z598,Z1821,Z2677,(R Z3943 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2016,(R u60 (R u57 Z2948 57) 60),(R Z4022 u20 20)⟩,⟨(R u85 Z1171 85),(R u60 Z2237 60),Z3352,Z4116⟩⟩,⟨⟨Z185,(R u37 (R u1 Z1666 1) 37),(R Z2456 u64 64),Z3876⟩,⟨Z657,Z1857,Z2753,(R Z3963 u20 20)⟩,⟨Z934,(R u57 Z2076 57),Z3105,(R Z4041 u26 26)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2299,Z3598,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1475 85),Z2345,Z3719⟩,⟨Z403,Z1754,Z2577,Z3908⟩,⟨Z748,(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),(R Z3988 u32 32)⟩,⟨(R u21 Z1049 21),(R Z2168 u74 74),(R (R Z3232 u59 59) u64 64),Z4080⟩⟩,⟨⟨(R u65 Z71 65),Z1540,Z2382,Z3773⟩,⟨(R u27 Z531 27),Z1798,Z2642,(R Z3929 u12 12)⟩,⟨Z809,(R u37 Z1960 37),(R u121 Z2932 121),Z4004⟩,⟨(R u85 Z1112 85),Z2220,Z3317,Z4102⟩⟩,⟨⟨Z173,Z1595,Z2418,Z3854⟩,⟨(R Z613 u74 74),Z1839,(R u120 Z2685 120),Z3948⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2043 120),(R u57 Z2954 57),(R Z4026 u20 20)⟩,⟨Z1216,Z2253,Z3467,Z4123⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1692 65) 101),(R Z2461 u64 64),Z3881⟩,⟨(R Z668 u69 69),Z1865,(R Z2776 u56 56),Z3968⟩,⟨Z968,(R u121 Z2100 121),(R u57 Z3118 57),(R Z4045 u26 26)⟩,⟨Z1319,(R u101 Z2311 101),Z3632,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1493 85),Z2356,Z3735⟩,⟨(R u1 Z408 1),Z1761,Z2589,Z3916⟩,⟨Z772,(R u37 Z1908 37),(R u120 Z2908 120),Z3992⟩,⟨(R u85 Z1068 85),(R Z2191 u59 59),Z3263,Z4084⟩⟩,⟨⟨(R u65 Z116 65),Z1550,Z2388,Z3780⟩,⟨Z543,Z1808,Z2646,(R Z3933 u12 12)⟩,⟨Z815,(R u101 Z1985 101),(R u121 Z2937 121),Z4013⟩,⟨(R u21 Z1142 21),Z2224,Z3322,Z4106⟩⟩,⟨⟨Z177,Z1634,Z2425,Z3861⟩,⟨(R (R Z617 u74 74) u92 92),Z1844,(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨Z920,(R u120 Z2051 120),(R u121 Z2980 121),(R Z4032 u20 20)⟩,⟨(R u120 Z1221 120),Z2260,Z3517,Z4127⟩⟩,⟨⟨(R Z296 u69 69),Z1712,Z2488,Z3886⟩,⟨Z674,Z1870,Z2797,Z3972⟩,⟨(R Z988 u91 91),Z2117,(R u121 Z3150 121),(R Z4066 u32 32)⟩,⟨(R (R Z1338 u74 74) u92 92),(R u101 Z2322 101),Z3656,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1521 u26 26) u32 32),Z2367,Z3758⟩,⟨(R u65 Z449 65),Z1770,Z2593,(R Z3920 u12 12)⟩,⟨Z776,(R u101 Z1933 101),(R u57 Z2923 57),Z3996⟩,⟨(R u21 Z1083 21),(R Z2196 u59 59),(R u128 (R u120 Z3298 120) 128),Z4088⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1571 27),Z2394,Z3816⟩,⟨Z556,Z1813,(R u60 Z2655 60),(R Z3939 u12 12)⟩,⟨Z827,(R u101 Z1995 101),(R u121 Z2943 121),(R (R Z4017 u20 20) u26 26)⟩,⟨(R u85 Z1167 85),(R u60 Z2229 60),Z3329,Z4112⟩⟩,⟨⟨Z181,(R u128 Z1647 128),Z2429,Z3868⟩,⟨Z648,Z1849,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨Z925,Z2059,(R u121 Z3037 121),(R Z4037 u26 26)⟩,⟨(R u120 Z1227 120),(R Z2270 u124 124),Z3577,Z4133⟩⟩,⟨⟨Z331,Z1727,Z2537,Z3898⟩,⟨Z700,(R u101 Z1890 101),Z2824,Z3976⟩,⟨Z1027,Z2141,(R Z3180 u64 64),(R Z4070 u32 32)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z2332,Z3665,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1447,Z2342,Z3713⟩,⟨(R Z352 u69 69),Z1750,Z2564,Z3904⟩,⟨(R Z720 u74 74),(R u101 Z1896 101),(R u120 Z2839 120),(R Z3983 u26 26)⟩,⟨(R Z1039 u92 92),(R Z2165 u74 74),(R u128 Z3200 128),(R Z4077 u32 32)⟩⟩,⟨⟨(R u65 Z65 65),Z1537,Z2378,Z3763⟩,⟨(R (R Z482 u12 12) u26 26),Z1787,(R Z2616 u59 59),(R Z3926 u12 12)⟩,⟨Z804,(R u101 Z1940 101),(R (R u57 Z2929 57) u59 59),Z4001⟩,⟨(R u85 Z1108 85),Z2217,(R u128 Z3306 128),Z4099⟩⟩,⟨⟨Z141,Z1587,Z2413,Z3830⟩,⟨Z600,Z1824,(R u120 Z2679 120),(R Z3944 u26 26)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2020,(R u60 (R u57 Z2949 57) 60),(R Z4023 u20 20)⟩,⟨Z1213,(R u60 Z2240 60),Z3412,Z4117⟩⟩,⟨⟨Z186,(R u37 (R u1 Z1672 1) 37),(R Z2458 u64 64),Z3878⟩,⟨Z660,Z1858,Z2770,(R Z3964 u26 26)⟩,⟨Z936,(R u57 Z2080 57),(R u57 Z3106 57),(R Z4042 u26 26)⟩,⟨(R u121 Z1268 121),(R u101 Z2304 101),Z3604,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),Z2346,Z3721⟩,⟨Z404,Z1755,Z2583,Z3909⟩,⟨Z754,Z1905,(R u128 (R u120 Z2894 120) 128),Z3989⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2169 u74 74),(R (R Z3233 u59 59) u64 64),Z4081⟩⟩,⟨⟨(R Z87 u74 74),Z1543,Z2383,Z3774⟩,⟨(R u27 Z532 27),Z1799,Z2643,(R Z3930 u12 12)⟩,⟨Z810,(R u37 Z1961 37),(R u121 Z2933 121),Z4005⟩,⟨Z1128,Z2221,Z3318,Z4103⟩⟩,⟨⟨Z174,Z1599,Z2420,Z3858⟩,⟨(R (R Z614 u74 74) u92 92),Z1840,(R u120 Z2686 120),Z3949⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2045 120),(R u121 Z2977 121),(R Z4027 u20 20)⟩,⟨(R u120 Z1217 120),Z2254,Z3488,Z4124⟩⟩,⟨⟨Z262,(R u101 (R u65 Z1698 65) 101),Z2472,Z3882⟩,⟨(R Z669 u69 69),Z1867,(R u120 Z2790 120),Z3969⟩,⟨Z969,(R u121 Z2102 121),(R u121 Z3132 121),(R Z4048 u26 26)⟩,⟨(R (R Z1335 u74 74) u92 92),(R u101 Z2313 101),Z3644,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,Z2361,Z3737⟩,⟨(R u1 Z411 1),Z1762,Z2590,Z3917⟩,⟨Z773,(R u37 Z1910 37),(R u57 Z2915 57),Z3993⟩,⟨(R u85 Z1073 85),(R Z2193 u59 59),(R u128 (R u120 Z3292 120) 128),Z4085⟩⟩,⟨⟨(R u65 Z117 65),Z1551,Z2389,Z3784⟩,⟨Z545,Z1809,Z2647,(R Z3934 u12 12)⟩,⟨Z816,(R u101 Z1986 101),(R u121 Z2938 121),Z4014⟩,⟨(R u21 Z1144 21),Z2225,Z3325,Z4107⟩⟩,⟨⟨Z178,(R u128 Z1636 128),Z2426,Z3862⟩,⟨Z618,Z1845,(R u37 (R u21 Z2716 21) 37),Z3953⟩,⟨Z922,(R u120 Z2053 120),(R u121 Z2981 121),(R Z4033 u20 20)⟩,⟨(R u120 Z1223 120),Z2262,Z3521,Z4128⟩⟩,⟨⟨(R Z297 u69 69),Z1723,(R u57 Z2490 57),(R Z3895 u12 12)⟩,⟨Z677,(R u37 Z1873 37),Z2804,Z3973⟩,⟨Z1016,Z2138,Z3155,(R Z4067 u32 32)⟩,⟨(R (R Z1340 u74 74) u92 92),Z2325,Z3658,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1527,Z2372,Z3759⟩,⟨(R Z455 u74 74),Z1773,Z2594,(R Z3921 u12 12)⟩,⟨Z777,(R u101 Z1936 101),(R u57 Z2924 57),Z3997⟩,⟨(R u21 Z1085 21),Z2198,(R u128 (R u120 Z3299 120) 128),Z4089⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1572 27),Z2398,Z3817⟩,⟨(R Z559 u91 91),Z1814,(R u60 Z2661 60),Z3940⟩,⟨Z830,(R u101 Z1997 101),(R u121 Z2944 121),(R (R Z4019 u20 20) u32 32)⟩,⟨(R u85 Z1168 85),(R u60 Z2231 60),Z3331,Z4113⟩⟩,⟨⟨Z182,(R u128 Z1648 128),Z2432,Z3873⟩,⟨Z650,Z1850,(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨Z927,Z2064,(R u121 Z3039 121),(R Z4038 u26 26)⟩,⟨(R u120 Z1228 120),(R Z2272 u124 124),Z3579,Z4134⟩⟩,⟨⟨Z334,Z1729,Z2541,Z3899⟩,⟨Z707,(R u101 Z1891 101),(R Z2829 u56 56),Z3979⟩,⟨Z1031,Z2143,(R Z3181 u64 64),(R Z4071 u32 32)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z2333,Z3668,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),Z2343,Z3716⟩,⟨Z383,Z1752,Z2565,Z3905⟩,⟨(R Z723 u74 74),(R u101 Z1898 101),(R u120 Z2841 120),(R Z3984 u26 26)⟩,⟨(R Z1040 u92 92),(R Z2166 u74 74),Z3209,(R Z4078 u32 32)⟩⟩,⟨⟨(R u65 Z67 65),Z1538,Z2379,Z3764⟩,⟨Z512,Z1796,(R Z2618 u59 59),(R Z3927 u12 12)⟩,⟨Z806,(R u101 Z1941 101),(R u121 Z2930 121),Z4002⟩,⟨(R u85 Z1109 85),Z2218,(R u128 (R u120 Z3310 120) 128),Z4100⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1588,Z2414,Z3833⟩,⟨Z609,Z1828,(R u120 Z2680 120),(R Z3946 u32 32)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2022,(R u57 Z2951 57),(R Z4024 u20 20)⟩,⟨Z1214,Z2250,Z3415,Z4119⟩⟩,⟨⟨Z187,(R u37 (R u1 Z1677 1) 37),(R Z2459 u64 64),Z3879⟩,⟨Z663,Z1859,Z2771,(R Z3966 u32 32)⟩,⟨(R u27 Z956 27),(R u121 Z2093 121),(R u57 Z3111 57),(R Z4043 u26 26)⟩,⟨(R u121 Z1271 121),(R u101 Z2307 101),Z3613,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1487 85),Z2347,Z3722⟩,⟨Z405,Z1758,Z2586,Z3910⟩,⟨Z767,(R u37 Z1906 37),(R u120 Z2895 120),Z3990⟩,⟨(R u85 Z1060 85),Z2170,(R (R Z3234 u59 59) u64 64),Z4082⟩⟩,⟨⟨(R u1 Z103 1),Z1544,Z2385,Z3775⟩,⟨Z539,Z1800,Z2644,(R Z3931 u12 12)⟩,⟨Z811,(R u37 Z1969 37),(R u121 Z2934 121),Z4006⟩,⟨Z1129,Z2222,Z3319,Z4104⟩⟩,⟨⟨Z175,(R Z1600 u91 91),Z2421,Z3859⟩,⟨(R (R Z615 u74 74) u92 92),Z1842,Z2689,Z3950⟩,⟨Z883,(R u120 Z2047 120),(R u121 Z2978 121),(R Z4028 u20 20)⟩,⟨(R u120 Z1218 120),Z2256,Z3495,Z4125⟩⟩,⟨⟨Z284,(R u101 (R u65 Z1703 65) 101),(R u128 Z2475 128),Z3883⟩,⟨Z671,Z1868,(R u120 Z2791 120),Z3970⟩,⟨Z972,(R u121 Z2106 121),(R u121 Z3143 121),(R Z4049 u26 26)⟩,⟨(R Z1336 u92 92),(R u101 Z2317 101),Z3652,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1510,Z2362,Z3739⟩,⟨(R u65 Z443 65),Z1763,Z2591,(R Z3918 u12 12)⟩,⟨Z774,(R u37 Z1911 37),(R u57 Z2916 57),Z3994⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2194 u59 59),(R u128 Z3293 128),Z4086⟩⟩,⟨⟨(R u65 Z118 65),Z1553,Z2390,Z3789⟩,⟨Z547,Z1810,(R u60 Z2649 60),(R Z3935 u12 12)⟩,⟨Z820,(R u101 Z1987 101),(R u121 Z2941 121),Z4015⟩,⟨(R u85 Z1156 85),(R u60 Z2226 60),Z3327,Z4108⟩⟩,⟨⟨Z179,(R u128 Z1641 128),Z2427,Z3863⟩,⟨Z645,Z1846,(R u37 (R u21 Z2719 21) 37),Z3954⟩,⟨Z923,(R u120 Z2054 120),(R u121 Z2982 121),(R (R Z4035 u26 26) u32 32)⟩,⟨Z1225,Z2264,Z3524,Z4131⟩⟩,⟨⟨(R Z298 u69 69),Z1724,Z2511,Z3896⟩,⟨Z683,(R u37 (R Z1888 u5 5) 37),Z2806,Z3974⟩,⟨Z1018,Z2139,Z3158,(R Z4068 u32 32)⟩,⟨(R u28 (R u27 Z1342 27) 28),Z2329,Z3661,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1529,Z2373,Z3760⟩,⟨Z466,Z1774,Z2600,(R (R Z3922 u12 12) u20 20)⟩,⟨Z781,(R u101 Z1937 101),(R u57 Z2925 57),Z3998⟩,⟨(R u21 Z1086 21),Z2201,(R u128 Z3300 128),Z4090⟩⟩,⟨⟨(R u65 Z129 65),Z1573,Z2399,Z3820⟩,⟨(R Z564 u91 91),Z1818,(R u120 Z2674 120),Z3941⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),(R u121 Z2945 121),(R Z4020 u20 20)⟩,⟨(R u85 Z1169 85),Z2234,Z3339,Z4114⟩⟩,⟨⟨Z183,(R Z1653 u92 92),Z2435,Z3874⟩,⟨Z651,Z1851,(R u101 (R u85 Z2745 85) 101),Z3961⟩,⟨Z929,(R u57 Z2067 57),(R (R Z3050 u91 91) u124 124),(R Z4039 u26 26)⟩,⟨Z1235,(R Z2275 u124 124),Z3589,Z4135⟩⟩,⟨⟨Z343,Z1732,Z2553,(R Z3900 u20 20)⟩,⟨Z713,(R u101 Z1892 101),(R Z2830 u56 56),Z3980⟩,⟨Z1034,Z2154,(R Z3182 u64 64),(R Z4072 u32 32)⟩,⟨(R u27 Z1353 27),Z2335,Z3670,(R u27 Z1353 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
