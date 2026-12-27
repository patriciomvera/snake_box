import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2687977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 8191075032088930599054) (lf 123158187999296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 864796144299262110) (lf 123710025162959)) (node (node (lf 40134926082057) (lf 3342697) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130181) (lf 138553766936676) (lf 125905424130181) (lf 125905424130181)) (lf 12101532530700077023300) (lf 128108608430249)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (lf 4094009357) (lf 8781650092566125265038) (lf 141303419363565)) (node (node (lf 1261025489527685140) (lf 15033720928) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550856883) (lf 15101255833) (lf 3260675))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 35736342732825) (lf 15302418532) (lf 35736342732825) (lf 35736342732825)) (lf 1597507) (lf 1585320401323032608)) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127005875314855) (lf 1794253) (lf 1925347)) (node (node (lf 29138736029701) (lf 109961632350236) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 101553901350691461298487312) (lf 1859763)) (node (node (lf 120407194837147) (lf 12215189544) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841255) (lf 14967087323) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954577) (lf 131954818023496) (lf 123705863954577) (lf 123705863954577)) (lf 97926681115943859833552900) (lf 128108474425541)) (node (node (lf 87420906365063) (lf 85771570872336) (lf 87420906365063) (lf 87420906365063)) (lf 10920940888539839889416) (lf 7315628109) (lf 139104396091597)) (node (node (lf 117110136316053) (lf 105563719991326) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605713) (lf 14430150867) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 105565196386356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026805) (lf 68725987057693) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 1925334) (lf 1466531) (lf 1466531)) (lf 127007486189767) (lf 1908841)) (node (node (lf 114909770817679) (lf 15771762704) (lf 114909770817679) (lf 114909770817679)) (lf 10994736881380318609442) (lf 5436465167) (lf 132507191861423)) (node (node (lf 87421443301511) (lf 12080930868) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 14832803989) (lf 141304224555201)) (node (node (lf 52228882882575) (lf 1597622) (lf 52228882882575) (lf 52228882882575)) (lf 35738356244511) (lf 139103053652125) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 8191210140077751713934) (lf 15772155968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1441187619047702560) (lf 122609976598687)) (node (node (lf 110510650499207) (lf 3342701) (lf 110510650499207) (lf 110510650499207)) (node (lf 125906229436549) (lf 2031846) (lf 125906229436549) (lf 125906229436549)) (lf 12101532530700077006856) (lf 136904835899561)) (node (node (lf 12013756563) (lf 15771828248) (lf 12013756563) (lf 12013756563)) (lf 11611185293) (lf 44535523123217) (lf 141303419347121)) (node (node (lf 10805780631) (lf 1884323) (lf 10805780631) (lf 10805780631)) (lf 1482805) (lf 16711950549) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293661) (lf 16107044931) (lf 53330676293661) (lf 53330676293661)) (lf 1630403) (lf 15101304993)) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (lf 127005338427527) (lf 1925327) (lf 62129722662989)) (node (node (lf 46732801187861) (lf 125354795368476) (lf 46732801187861) (lf 46732801187861)) (lf 11745419407) (lf 123709085573265) (lf 17181909224)) (node (node (lf 981886983952629915) (lf 109962437656616) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465887019158) (lf 16846119067) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (lf 125907571875973) (lf 1062977070778040484)) (node (node (lf 96217938911367) (lf 92368640737296) (lf 96217938911367) (lf 96217938911367)) (lf 128104447402149) (lf 15906513101) (lf 139104127590573)) (node (node (lf 117110136283269) (lf 14362591262) (lf 117110136283269) (lf 117110136283269)) (lf 62125695639569) (lf 14430134419) (lf 1153060609606910172)) (node (node (lf 720662262378037388) (lf 116560312827956) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3244315))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (lf 127008023109831) (lf 62129453998121)) (node (node (lf 97317584773257) (lf 86871619387416) (lf 97317584773257) (lf 97317584773257)) (lf 1433763) (lf 7449731087) (lf 1076488969238724782)) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833297) (lf 14430134423) (lf 141303419248833)) (node (node (lf 105014166282395) (lf 15033876576) (lf 105014166282395) (lf 105014166282395)) (lf 4362592287) (lf 9298154428528259072156) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 53328528793629) (lf 13422362691) (lf 53328528793629) (lf 53328528793629)) (lf 141300197744817) (lf 53332690051153)) (node (node (lf 92918464454789) (lf 3375473) (lf 92918464454789) (lf 92918464454789)) (node (lf 8412526037914533249156) (lf 2031723) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13490512009) (lf 136904835670185)) (node (node (lf 15944596496403) (lf 86871887822876) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 62127843418185) (lf 8892402629997261095088)) (node (node (lf 720660063086346376) (lf 1925283) (lf 720660063086346376) (lf 720660063086346376)) (lf 169328347742228) (lf 16711950489) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293649) (lf 16912449603) (lf 53330676293649) (lf 53330676293649)) (lf 46734412161093) (lf 1876069)) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 1679437) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 131951865233436) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 132506252353741) (lf 1135045110511911098)) (node (node (lf 33537051025429) (lf 125355600674856) (lf 33537051025429) (lf 33537051025429)) (lf 4094124059) (lf 68725987057755) (lf 3277077))) (node (node (node (lf 4764917767) (lf 3424597) (lf 4764917767) (lf 4764917767)) (node (lf 123708011454617) (lf 15772319828) (lf 123708011454617) (lf 123708011454617)) (lf 125908377182341) (lf 128108608413863)) (node (node (lf 44533509398541) (lf 13087408144) (lf 44533509398541) (lf 44533509398541)) (lf 8560081976655523119240) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 7822230220957683957892) (lf 10604077086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91882494649641645491191824) (lf 51132995510293) (lf 140754468831452)) (node (node (lf 990878240020267148) (lf 15436513332) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738221912093) (lf 121510733455517) (lf 3440925))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 40133852209159) (lf 40133852209159)) (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 7896134315035445444742) (lf 136904835916005)) (node (node (lf 7674638256168252850316) (lf 98966247473176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925307) (lf 16040730831) (lf 62129856913489)) (node (node (lf 100615985488007) (lf 1597603) (lf 100615985488007) (lf 100615985488007)) (lf 132504104607889) (lf 122609976533143) (lf 1157563658807279808)) (node (node (lf 122608365609119) (lf 1925302) (lf 122608365609119) (lf 122608365609119)) (lf 106115691405495) (lf 6510338127) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 35736342749201) (lf 1753155) (lf 35736342749201) (lf 35736342749201)) (lf 140750441922720) (lf 12986944728738600452128)) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 1324083581831888902) (lf 16644964464) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 745551) (lf 893035)) (node (node (lf 46732801122323) (lf 98966515908636) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 53331750363153) (lf 2056419)) (node (node (lf 10404224882845128286226) (lf 2031779) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12148162708) (lf 1794139) (lf 3293449))) (node (node (node (lf 11074117765) (lf 3539273) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954589) (lf 125357748158536) (lf 123705863954589) (lf 123705863954589)) (lf 55530236715013) (lf 1603340847951945796)) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (lf 57727649128457) (lf 5436448781) (lf 110016824868412175078228012)) (node (node (lf 117110136283283) (lf 10940039198) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622097) (lf 132506252353681) (lf 208915598770236)) (node (node (lf 51131384569877) (lf 131952670539816) (lf 51131384569877) (lf 51131384569877)) (lf 16845889723) (lf 68725987057749) (lf 3293463))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 303139) (lf 15034138720) (lf 303139) (lf 303139)) (lf 8412670172895966150788) (lf 1071984270166999206)) (node (node (lf 82209907429036952849072136) (lf 123154966773776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 385069) (lf 1695823) (lf 7449731119)) (node (node (lf 17044108140551) (lf 138549069316126) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783057) (lf 186922681532436) (lf 141304224751841)) (node (node (lf 34636831121431) (lf 16644472884) (lf 34636831121431) (lf 34636831121431)) (lf 68723570810925) (lf 139103322218653) (lf 3522847))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119098552453) (lf 15301697636) (lf 95119098552453) (lf 95119098552453)) (lf 40136939708425) (lf 132506789404873)) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 13893165199) (lf 13577312605488510992432)) (node (node (lf 7895918115861830975622) (lf 14228414548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827497320592) (lf 16711868629) (lf 3195139)) (node (node (lf 122606218076303) (lf 13087801408) (lf 122606218076303) (lf 122606218076303)) (lf 106115691307167) (lf 6375989279) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 123710025162911)) (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 1884267) (lf 99517413499013) (lf 99517413499013)) (lf 12101424440460528091144) (lf 136905372803301)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 1712209) (lf 132507192107185)) (node (node (lf 1261021641035644936) (lf 15301640227) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12282388627) (lf 16711868617) (lf 3293443))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 53328528777241) (lf 1884227) (lf 53328528777241) (lf 53328528777241)) (lf 565315) (lf 15101321437)) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127004935774343) (lf 1925325) (lf 2056427)) (node (node (lf 46730922074117) (lf 116558702215196) (lf 46730922074117) (lf 46730922074117)) (lf 11879702671) (lf 132505178595529) (lf 1728691)) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 14832853147) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123708011454623) (lf 16644636744) (lf 123708011454623) (lf 123708011454623)) (lf 125907840344261) (lf 130307497681093)) (node (node (lf 113809185431687) (lf 86871082516496) (lf 113809185431687) (lf 113809185431687)) (lf 10920940892388331929608) (lf 7315496973) (lf 139104396091565)) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446957) (lf 14698586323) (lf 141304224768237)) (node (node (lf 121506840682651) (lf 12080144436) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026781) (lf 68725718556749) (lf 3473689))) (node (node (node (lf 11208417415) (lf 3211615) (lf 11208417415) (lf 11208417415)) (node (lf 1859747) (lf 16107880560) (lf 1859747) (lf 1859747)) (lf 127008023060679) (lf 62129454227529)) (node (node (lf 114910844559503) (lf 131951059927056) (lf 114910844559503) (lf 114910844559503)) (lf 1433773) (lf 6375989319) (lf 131407143362735)) (node (node (lf 100615985504407) (lf 1490979) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 14295802005) (lf 141303956250849)) (node (node (lf 52231030431767) (lf 13423263816) (lf 52231030431767) (lf 52231030431767)) (lf 4362592315) (lf 9298167940976811344076) (lf 3326247)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 1008928926708973774)) (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (node (lf 6641602578041397330052) (lf 16913318012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912455614661) (lf 136905372803273)) (node (node (lf 14161240211) (lf 131951596797976) (lf 14161240211) (lf 14161240211)) (lf 15906218149) (lf 62128917192783) (lf 141303419314385)) (node (node (lf 10268893321) (lf 876579) (lf 10268893321) (lf 10268893321)) (lf 33538661720085) (lf 16711852233) (lf 3416479))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 35736342700049) (lf 16107724912) (lf 35736342700049) (lf 35736342700049)) (lf 1728707) (lf 9445746397716005126304)) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 127005875298439) (lf 1794243) (lf 62129722662957)) (node (node (lf 46732801122309) (lf 15436316700) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 132505178595473) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 116559507521576) (lf 981886983818403986) (lf 981886983818403986)) (lf 100617260679318) (lf 9224371956933029675162) (lf 3490065))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 113810124955783) (lf 98965710602256) (lf 113810124955783) (lf 113810124955783)) (lf 97318121824393) (lf 14027432077) (lf 139104127393965)) (node (node (lf 7822122132367603810436) (lf 123155906297886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446929) (lf 14698569875) (lf 140754468946156)) (node (node (lf 8117288054694580748428) (lf 14362771508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977645) (lf 139103322218715) (lf 3293467))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 29139809902597) (lf 15436873824) (lf 29139809902597) (lf 29139809902597)) (lf 118211393151111) (lf 1621357445551784008)) (node (node (lf 6493974569610265067656) (lf 10200834072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532079) (lf 100949364644900102929432590) (lf 1974385)) (node (node (lf 100615985488019) (lf 548899) (lf 100615985488019) (lf 100615985488019)) (lf 106114751733905) (lf 14967038151) (lf 1157563659344281824)) (node (node (lf 122606352326811) (lf 15302312036) (lf 122606352326811) (lf 122606352326811)) (lf 4228341791) (lf 1826911) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1597573) (lf 1597573)) (node (lf 18144022437905) (lf 13423370312) (lf 18144022437905) (lf 18144022437905)) (lf 141300197744801) (lf 53332690051105)) (node (node (lf 110510650499205) (lf 3408241) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412526040113556504708) (lf 2031851) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13490495625) (lf 9150666052579048063176)) (node (node (lf 29138736029715) (lf 10469269532) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 62128917192781) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (lf 1387141674136010772) (lf 16711753881) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 88521357631641) (lf 116561655005256) (lf 88521357631641) (lf 88521357631641)) (lf 55530505183301) (lf 59930430971973)) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 5436448837) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 16644276252) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 123709085556881) (lf 2072701)) (node (node (lf 51129237069845) (lf 15436415016) (lf 51129237069845) (lf 51129237069845)) (lf 4228341787) (lf 53332555816989) (lf 3211543))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (node (lf 123708011454609) (lf 131955623329876) (lf 123708011454609) (lf 123708011454609)) (lf 8412670172896167502018) (lf 127008828350631)) (node (node (lf 44533509398537) (lf 109960827043856) (lf 44533509398537) (lf 44533509398537)) (lf 1044928033423917192) (lf 15906611405) (lf 1957999)) (node (node (lf 7822230220957885309060) (lf 15771877406) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783081) (lf 186923151433796) (lf 7449862207)) (node (node (lf 990879889489035404) (lf 12080472116) (lf 990879889489035404) (lf 990879889489035404)) (lf 68723839311917) (lf 139103053766813) (lf 3490077))) (node (node (node (lf 40134925950983) (lf 3539297) (lf 40134925950983) (lf 40134925950983)) (node (lf 55528894275589) (lf 16644833376) (lf 55528894275589) (lf 55528894275589)) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 7674638256168252850312) (lf 12215058456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1053944579064430754) (lf 14027448463) (lf 62129856716849)) (node (node (lf 118208171532423) (lf 13422362659) (lf 118208171532423) (lf 118208171532423)) (lf 7084346957107568115856) (lf 999917328870719638) (lf 1157561459784024256)) (node (node (lf 87421577519247) (lf 16107618416) (lf 87421577519247) (lf 87421577519247)) (lf 106115691405471) (lf 53332689936415) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 53328528793617) (lf 1753283) (lf 53328528793617) (lf 53328528793617)) (lf 1153027620231053472) (lf 1585320401457348640)) (node (node (lf 110512261177481) (lf 3539313) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617059377319) (lf 138554572243056) (lf 100617059377319) (lf 100617059377319)) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 15944596496389) (lf 12215091228) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 62127843385361) (lf 2056403)) (node (node (lf 10404369013426366930962) (lf 16912449571) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 99517749035156) (lf 6376104027) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 88521357598865) (lf 15436677192) (lf 88521357598865) (lf 88521357598865)) (lf 55531042086981) (lf 1603340847951945764)) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (lf 10920688686960707141640) (lf 6241755205) (lf 139104396091621)) (node (node (lf 86321931657349) (lf 92369580261406) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446959) (lf 8855446076609906966728) (lf 208915598639164)) (node (node (lf 85835946946058649289785356) (lf 16644374568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12550824091) (lf 53332555767837) (lf 3326231))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (node (lf 319523) (lf 15302574180) (lf 319523) (lf 319523)) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 82209907429036952849055752) (lf 125353990062096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 483373) (lf 5436465223) (lf 13503521126143666798638)) (node (node (lf 1252017190627065862) (lf 11274616867) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 132504104607919) (lf 1531274456545656852) (lf 141304224751809)) (node (node (lf 52229017165847) (lf 138550545711156) (lf 52229017165847) (lf 52229017165847)) (lf 68723570810909) (lf 139103053717709) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3506533) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 57729796874309) (lf 132506789404841)) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 16040845519) (lf 13577312605488510795824)) (node (node (lf 7896026202252887867526) (lf 1753123) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282405043) (lf 14430150809) (lf 3219847)) (node (node (lf 122608365592731) (lf 109964048269376) (lf 122608365592731) (lf 122608365592731)) (lf 105015911309471) (lf 12913153249393756454942) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 8191210140627843104910) (lf 15436611648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356260913) (lf 123710025097375)) (node (node (lf 84122371432583) (lf 3244397) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229502117) (lf 1925350) (lf 125906229502117) (lf 125906229502117)) (lf 12101532526851584983048) (lf 132506789388489)) (node (node (lf 12013723795) (lf 15436283928) (lf 12013723795) (lf 12013723795)) (lf 11879686309) (lf 53331750412361) (lf 141303419363537)) (node (node (lf 1261025489527685128) (lf 15302156388) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824083) (lf 14430052505) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732817) (lf 1884355) (lf 35736342732817) (lf 35736342732817)) (lf 581699) (lf 17248821471)) (node (node (lf 9887797121271134789636) (lf 3375485) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 100617059360903) (lf 1695939) (lf 1941613)) (node (node (lf 46732801155093) (lf 14362574876) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 114912858284177) (lf 137454121795762)) (node (node (lf 120407060603027) (lf 11274838056) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 14967070875) (lf 3244303))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 88521223381137) (lf 138551887888456) (lf 88521223381137) (lf 88521223381137)) (lf 112713432342661) (lf 130307497435301)) (node (node (lf 96217938927759) (lf 9663963152) (lf 96217938927759) (lf 96217938927759)) (lf 10920940892388331913224) (lf 14027432133) (lf 132507057627309)) (node (node (lf 117108525670533) (lf 109961766567966) (lf 117108525670533) (lf 117108525670533)) (lf 35737416572945) (lf 14295916691) (lf 141304224768221)) (node (node (lf 121506840682645) (lf 13087703092) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311931) (lf 68725718556701) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 2031830) (lf 1351717) (lf 1351717)) (lf 118210990497927) (lf 62129454227497)) (node (node (lf 97316510998665) (lf 16644177936) (lf 97316510998665) (lf 97316510998665)) (lf 1532077) (lf 7449731143) (lf 1080995317913796814)) (node (node (lf 118208171548823) (lf 1491107) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 990909030104334484) (lf 141303956250817)) (node (node (lf 86441664369572614550798358) (lf 14228570196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356146207) (lf 8265136760400524181660) (lf 3375401)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 16644571200) (lf 18144022470681) (lf 18144022470681)) (lf 1441187619047604256) (lf 1008928926708908190)) (node (node (lf 110512261111943) (lf 3285391) (lf 110512261111943) (lf 110512261111943)) (node (lf 8412526040113757855906) (lf 16107044971) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13490512069) (lf 136905372803241)) (node (node (lf 7748434236364146507923) (lf 16644243480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218125) (lf 53331750412305) (lf 9445818464107210014928)) (node (node (lf 10805780629) (lf 1925155) (lf 10805780629) (lf 10805780629)) (lf 169328817643556) (lf 16711852185) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 53328528744465) (lf 2031683) (lf 53328528744465) (lf 53328528744465)) (lf 1859779) (lf 15504023779)) (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (lf 6715398561535624495238) (lf 1925339) (lf 68727060930637)) (node (node (lf 83418980732527781374738436) (lf 10469859356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 132505178579145) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 14362673192) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465886920854) (lf 1810525) (lf 3522833))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454621) (lf 15436775508) (lf 123708011454621) (lf 123708011454621)) (lf 117111747289221) (lf 1062975421309026468)) (node (node (lf 927837190414786694) (lf 12214992912) (lf 927837190414786694) (lf 927837190414786694)) (lf 792726454291169416) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 7822230220957885309074) (lf 125354929586206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 91880723694654925561987088) (lf 8043744303020015894674) (lf 140754468946140)) (node (node (lf 990879889489084564) (lf 123157382692916) (lf 990879889489084564) (lf 990879889489084564)) (lf 35738221977629) (lf 123709890977949) (lf 3326235))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13745036271623) (lf 13745036271623)) (node (lf 55528894308389) (lf 15033262176) (lf 55528894308389) (lf 55528894308389)) (lf 127007486173319) (lf 1621357445551554600)) (node (node (lf 7674566190327676371080) (lf 10939990040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925295) (lf 14027448519) (lf 62129856946257)) (node (node (lf 118208171532435) (lf 1597475) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607913) (lf 14967038103) (lf 1157563659344281792)) (node (node (lf 105014166282391) (lf 1884342) (lf 105014166282391) (lf 105014166282391)) (lf 4228243487) (lf 6510338139) (lf 3506473)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 14227767363) (lf 35736342749209) (lf 35736342749209)) (lf 106115624206496) (lf 53332689952801)) (node (node (lf 92919001325701) (lf 3441009) (lf 92919001325701) (lf 92919001325701)) (node (lf 1368103) (lf 16912449643) (lf 1368103) (lf 1368103)) (lf 8560226109437932765320) (lf 9150666052579047833768)) (node (node (lf 46730922074131) (lf 10940022812) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 53331750395921) (lf 9445818464106941382832)) (node (node (lf 32437673631771) (lf 16107462768) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136010772) (lf 1008923978503880856) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 88521357631633) (lf 14362935368) (lf 88521357631633) (lf 88521357631633)) (lf 55531042054213) (lf 59930430971941)) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128485) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 132505178579089) (lf 68726792364093)) (node (node (lf 51131384569883) (lf 11275165736) (lf 51131384569883) (lf 51131384569883)) (lf 12819325107) (lf 68725718605909) (lf 3227927))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 8264866511433774596240) (lf 16644735060) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7822338331541218279556) (lf 131407143297191)) (node (node (lf 82208726765350394861289480) (lf 116557896908816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1044931881915957384) (lf 15906480269) (lf 7584211023)) (node (node (lf 1237015) (lf 131951999451166) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 1531274456545656852) (lf 210014103650366)) (node (node (lf 1302559) (lf 15772057652) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 139103322218701) (lf 3522845))) (node (node (node (lf 13745036271621) (lf 3391845) (lf 13745036271621) (lf 13745036271621)) (node (lf 88255274378863047984037892) (lf 138553498501216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1646665) (lf 128108608659625)) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 14966972615) (lf 62129722499121)) (node (node (lf 118209782210711) (lf 13423108168) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497320616) (lf 15101255893) (lf 3162371)) (node (node (lf 105014032031895) (lf 2031798) (lf 105014032031895) (lf 105014032031895)) (lf 106115691372719) (lf 6510338079) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 53330676293663) (lf 15033983072) (lf 53330676293663) (lf 53330676293663)) (lf 1153027620231053472) (lf 12986944728738600452128)) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 16913465468) (lf 127005338443943) (lf 127005338443943)) (lf 1695949) (lf 1941739)) (node (node (lf 29139004497941) (lf 105563585773596) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 62128917192721) (lf 2056371)) (node (node (lf 87421711769747) (lf 16912769148) (lf 87421711769747) (lf 87421711769747)) (lf 99517749035156) (lf 6241869851) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910169) (lf 13422649416) (lf 106113677910169) (lf 106113677910169)) (lf 55531042021381) (lf 1603338648727093284)) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940892388331929636) (lf 7315497029) (lf 132507057823949)) (node (node (lf 99516339658901) (lf 98966650126366) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 8855446076609906933904) (lf 1711436585126035516)) (node (node (lf 85837127537679366701088780) (lf 138549740404776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16845856923) (lf 68725987057741) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (node (lf 1351843) (lf 1884374) (lf 1351843) (lf 1351843)) (lf 1468216364241534982) (lf 1071984270166769830)) (node (node (lf 88520417992841) (lf 15436218384) (lf 88520417992841) (lf 88520417992841)) (lf 483375) (lf 6376005711) (lf 132507192058063)) (node (node (lf 87421443301523) (lf 11275624488) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849681) (lf 1531274456545656852) (lf 141304224686305)) (node (node (lf 34636696870935) (lf 12886392896) (lf 34636696870935) (lf 34636696870935)) (lf 95509714816837451367415836) (lf 121510330736797) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 3539301) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 131956697071716) (lf 99517145063557) (lf 99517145063557)) (lf 44535120437257) (lf 136904835915977)) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 4094009381) (lf 14966972559) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 1753251) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 15101255881) (lf 3227907)) (node (node (lf 122608365592719) (lf 116561118134336) (lf 122608365592719) (lf 122608365592719)) (lf 105015642808479) (lf 123710025195735) (lf 3178801))))) (node (node (node (node (node (lf 286727) (lf 3424565) (lf 286727) (lf 286727)) (node (lf 8191210140627843072142) (lf 12885778496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1441187619047702576) (lf 122610245099679)) (node (node (lf 92918464454791) (lf 3309933) (lf 92918464454791) (lf 92918464454791)) (node (lf 125905692565637) (lf 16108011632) (lf 125905692565637) (lf 125905692565637)) (lf 12101532530700077023240) (lf 132506789388457)) (node (node (lf 14161207443) (lf 10201423896) (lf 14161207443) (lf 14161207443)) (lf 15906250925) (lf 62127843434569) (lf 141303419363505)) (node (node (lf 1261025489527668744) (lf 1884195) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 6863008549520194945170) (lf 16711868569) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777233) (lf 1597547) (lf 53328528777233) (lf 53328528777233)) (lf 1614019) (lf 15101305041)) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (lf 127005875364007) (lf 1794255) (lf 68727060930661)) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 132506252353743) (lf 17249018089)) (node (node (lf 102815008776339) (lf 13087604776) (lf 102815008776339) (lf 102815008776339)) (lf 104465887019174) (lf 14698569883) (lf 3440913))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (node (lf 106113677893785) (lf 14363033684) (lf 106113677893785) (lf 106113677893785)) (lf 125908377215173) (lf 1062977070778040516)) (node (node (lf 113810124972175) (lf 10939924496) (lf 113810124972175) (lf 113810124972175)) (lf 97318121824421) (lf 14832771277) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 116558836432926) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 14698602707) (lf 141304224653533)) (node (node (lf 121506840682637) (lf 109963242962996) (lf 121506840682637) (lf 121506840682637)) (lf 33539064504349) (lf 105181121531399715726917660) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 29140078370853) (lf 16913186940) (lf 29140078370853) (lf 29140078370853)) (lf 127007083520135) (lf 57731139051561)) (node (node (lf 97317584773261) (lf 85772107743256) (lf 97317584773261) (lf 97317584773261)) (lf 1925293) (lf 5302181903) (lf 1080995317913600174)) (node (node (lf 100615582834823) (lf 12885426211) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607917) (lf 14430134471) (lf 141303956119745)) (node (node (lf 86441664369572614550798350) (lf 1753270) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4362592303) (lf 9298167940976811344028) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 35736342749213) (lf 138551351017536) (lf 35736342749213) (lf 35736342749213)) (lf 1441187618913386528) (lf 1843297)) (node (node (lf 84122371432581) (lf 3342703) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412490009117514285188) (lf 16108052592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027399367) (lf 132506789159081)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 1062946280693858444) (lf 53331750395977) (lf 9445818464107210014896)) (node (node (lf 10268876937) (lf 1335403) (lf 10268876937) (lf 10268876937)) (lf 169328817643540) (lf 16711950537) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293657) (lf 2031811) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 8634112179769926238370)) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 83418980840616371454885892) (lf 15771861020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452239) (lf 114912724066449) (lf 16846119099)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 53332555817045) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3391829) (lf 2617434119) (lf 2617434119)) (node (lf 106113677861009) (lf 14227955796) (lf 106113677861009) (lf 106113677861009)) (lf 125907840311429) (lf 1062977070777794724)) (node (node (lf 927837191354310790) (lf 105562780467216) (lf 927837191354310790) (lf 927837191354310790)) (lf 1044931881915957412) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 7822230218758660702340) (lf 15436333086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 91882494582086001678942224) (lf 1744981) (lf 139105000063196)) (node (node (lf 990879889489084556) (lf 125356405981236) (lf 990879889489084556) (lf 990879889489084556)) (lf 68723839311925) (lf 139103053766869) (lf 3391773))) (node (node (node (lf 22541666164743) (lf 3490145) (lf 22541666164743) (lf 22541666164743)) (node (lf 55528088969221) (lf 15772418144) (lf 55528088969221) (lf 55528088969221)) (lf 127008023044231) (lf 132506789404901)) (node (node (lf 7674638247921714299016) (lf 92369177608216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532067) (lf 14966989007) (lf 62129856946225)) (node (node (lf 118209782145171) (lf 1335363) (lf 118209782145171) (lf 118209782145171)) (lf 132503030800529) (lf 14430036119) (lf 1157563659344150720)) (node (node (lf 105014166282383) (lf 1491051) (lf 105014166282383) (lf 105014166282383)) (lf 11732417495893935505438) (lf 53332690034719) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 14228676692) (lf 53328528793625) (lf 53328528793625)) (lf 140750441922736) (lf 1585320401457348688)) (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (node (lf 25841275035655) (lf 16913358972) (lf 25841275035655) (lf 25841275035655)) (lf 647245) (lf 9150666052578913616040)) (node (node (lf 29139004465171) (lf 92369446043676) (lf 29139004465171) (lf 29139004465171)) (lf 3288719375) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 50029859676187) (lf 2031651) (lf 50029859676187) (lf 50029859676187)) (lf 12148162724) (lf 1117015867118911640) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910173) (lf 123158724870216) (lf 106113677910173) (lf 106113677910173)) (lf 46734143692805) (lf 59930162274341)) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727112224777) (lf 7315529805) (lf 110016824881924623630434348)) (node (node (lf 117108525670547) (lf 10603487262) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 132505178546321) (lf 208915598770268)) (node (node (lf 33537050976269) (lf 15771959336) (lf 33537050976269) (lf 33537050976269)) (lf 12819325083) (lf 53332555767885) (lf 3277079))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 8412634141899923931268) (lf 1071984270166999238)) (node (node (lf 82209907356971112272592904) (lf 14362476560) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 7584210991)) (node (node (lf 17044108140563) (lf 16644292638) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849705) (lf 186923151433748) (lf 141304224751857)) (node (node (lf 18144022454295) (lf 131953475846196) (lf 18144022454295) (lf 18144022454295)) (lf 33538661785629) (lf 123709890863261) (lf 3359007))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517413531813) (lf 15436906596) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453701) (lf 136905372803303)) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 16040714439) (lf 13577312605488510992464)) (node (node (lf 118209782145159) (lf 14227767331) (lf 118209782145159) (lf 118209782145159)) (lf 8855234388183685070992) (lf 14430150857) (lf 3187075)) (node (node (lf 105014032031887) (lf 16912924796) (lf 105014032031887) (lf 105014032031887)) (lf 106115691372703) (lf 6376087583) (lf 3260715)))) (node (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18143888220177) (lf 15301640259) (lf 18143888220177) (lf 18143888220177)) (lf 140750441808032) (lf 1585320401457250336)) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 100616656707719) (lf 1679555) (lf 1958123)) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 101553901283135817486237712) (lf 1859795)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 12148048020) (lf 1558297154291458074) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 106113677910161) (lf 15772221512) (lf 106113677910161) (lf 106113677910161)) (lf 97926681079912863791333380) (lf 13134568226422339960868)) (node (node (lf 9961593105864873598982) (lf 83572547584016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 89464347790445215167578120) (lf 5167947789) (lf 132507057823917)) (node (node (lf 99516071190661) (lf 12215107614) (lf 99516071190661) (lf 99516071190661)) (lf 62125695672361) (lf 8855446076609772716176) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280084) (lf 12215287860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1126004372998078618) (lf 53332555702301) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 1753195) (lf 1368227) (lf 1368227)) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 97317584773263) (lf 9664552976) (lf 97317584773263) (lf 97317584773263)) (lf 876591) (lf 7449747535) (lf 132507192058031)) (node (node (lf 100615582834835) (lf 12080021539) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 14832804037) (lf 141304224686273)) (node (node (lf 34636696838159) (lf 1491011) (lf 34636696838159) (lf 34636696838159)) (lf 1564735) (lf 139103053717661) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 3228009) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229469349) (lf 16644866148) (lf 125906229469349) (lf 125906229469349)) (lf 57729796874249) (lf 136904835915945)) (node (node (lf 10403094675) (lf 14362542104) (lf 10403094675) (lf 10403094675)) (lf 3020201997) (lf 16040714383) (lf 13577312604388730732592)) (node (node (lf 10330320810210796666888) (lf 15033172003) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170899) (lf 16711950551) (lf 3252619)) (node (node (lf 7010483411371519295630) (lf 14362869824) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 864796144299327662) (lf 123710025195679) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf343a785df1265 0x2a8644f886a953f 0x2a9630d8aa38f82 0x2a9e0a18283073d) (w 0xe7a554c37b0751 0x722555c14304fa 0x22ac39b4aad8612 0x18fc43b8aaf8f1a)) (q (w 0x2ac635384350cc6 0x21d2559c6810929 0x134405b4ab59152 0x2ade092838e816f) (w 0x21a455cc8a9114d 0x186c55ec7371577 0x134426681d0957f 0x1bc03b800a9583))) (q (q (w 0x2b1619780cc9587 0x7a563c7210cb1 0x22ca564c133027e 0x2ae44494acb916a) (w 0x2b3e08e838e959b 0x2b461c183810355 0x275c4ed86bb139d 0x1d6c3ac8a0095a7)) (q (w 0x29d43b38a0e95ab 0xfe41794ad795aa 0x22a43e74ad987e6 0x201c44f87d08f9f) (w 0x2b76454881895b7 0x1e8c56fc8a31079 0x1400080bf0936 0x22cc45a8866800b)))) (q (q (q (w 0x227c40340bf8c3e 0x2b8e454884e95c3 0x2b6c1c94ae590d2 0xa8432d4adb8382) (w 0x2ba6231865a95cf 0x207c575c87110dd 0x2012577c61f15db 0x227c4284af195ba)) (q (w 0x1e44405839095e7 0x21a43104af590aa 0x103a57bc84f0f16 0xa8c0344af995de) (w 0x2bf645a881695f7 0xbca57fc23303fd 0x8cc1004b0186be 0x2c161ef840c9607))) (q (q (w 0x2c1e2d686a50e9d 0x1d42584c8b51121 0x1e143dc4b0b8d76 0x1ee638e874a8f0b) (w 0x210a3e9c7910fa5 0xb8424d87f910ca 0x2c3e14f83aa961b 0x4e4588c37f0731)) (q (w 0x2c5609c801e9627 0x1fea58bc465003d 0x15623fdc2e10f12 0x21a458cc78b109e) (w 0xe0c1d44b1b8c3e 0x2c7e39682f2963b 0xe623dac89d0f69 0x207c2064b2186f6))))) (q (q (q (q (w 0x2c8e30f886f0f22 0x1eea0efc1e103be 0xc1417941e18f12 0x2c9645488048f77) (w 0x28be4cc8a2f003d 0x2c9e2f086c10ea1 0x2154594c8711015 0x2bd657a85589657)) (q (w 0x2cb62c2859314c9 0x2cb452185871469 0x21e444c8852965f 0x1972598c63d0ab2) (w 0xa6c1d64b338542 0x2cde0a38b20966b 0x103a57ecafd1165 0x2bdc2ae4b3995e2))) (q (q (w 0x2cf643888549677 0xb4a58bc429162d 0x1d4259fc25d04be 0x1c8c1d54b418d4a) (w 0x2d1639585aa9687 0xb825a3c5d3095d 0x2c2445947f98ff2 0x2c2615182d49167)) (q (w 0x6942d54b498d02 0x250c00f4b4b8a96 0xeac4b249439272 0x2c6a5a6c25f04c2) (w 0x91c20f4b1b8bea 0x11a42308a34969f 0x2d4e175838696a3 0xe3c5aacae11155)))) (q (q (q (w 0xf6c5acc73b16af 0x22aa5adc11d0b82 0x2d5439d4b5d913e 0x52458a4b5f872a) (w 0xd1c59c8394962b 0x170439d4b3984da 0x299c3ad89fe96c3 0x1dc25b1c3db079a)) (q (w 0x224c37f4b658e22 0x2da63248a4a96cf 0x22ac3c688070719 0x1d943538a5296d7) (w 0x1ce42dc89fd1496 0x9b41c64b6d8e76 0x1e3443b863a96df 0xc7c20a4b719156))) (q (q (w 0x19244814b73864e 0x2dde35286a716eb 0x23bc5bcc2a111e5 0x2df656e88a696f7) (w 0x22a43f34b7f8812 0x206a5c1c8051703 0x1b3a5c2c7e9113e 0x16943054b87899e)) (q (w 0x2e2610381ff09ea 0x1c92223c4470c95 0x118c47f4b8b8e5e 0x2e3e10e88e8971b) (w 0x82c47383cd081d 0x10325c8c207046a 0x23a45c9c21d07d2 0x1a945ba4b919722)))))) (q (q (q (q (q (w 0xaf437f826504da 0x1e343c787e9112e 0x20ca5bac81b103a 0x2e5e4358b95913e) (w 0x2e6e30f8b99890e 0x22fa5cec23100fe 0x22743be4b9f80fe 0x2e8e00587f51743)) (q (w 0x10bc5d2c6471205 0x1cdc24086a50d4e 0x1e2c3c688a71066 0x192c18586ce974f) (w 0xc2c16b4ba98c8e 0x1c925d5c6cf060e 0x227c3f44bad8e62 0x20fa5d8c895175f))) (q (q (w 0x2e8624d800b1742 0x1c941d483b90e61 0x15e447f4bb38706 0x2ede55e8616976b) (w 0x2ee63c588a70e75 0x18845ddcabb0e75 0x2efe2288ba8977b 0xe6a5e0c89d107d)) (q (w 0x1a945d24bc386f6 0x20c25d2c42f086a 0x154a5e2c84f1152 0x2dd45c84bc795ca) (w 0xe841d1837b11e2 0x2dec4798347052a 0x2dd628b86530ca2 0x16ec2d581a111cd)))) (q (q (q (w 0x1e3443586210b5a 0x121c2fa883311d2 0x2de4477807f173a 0x116c5ba88bf0462) (w 0x1d6c47a8bb511fa 0x1c943ab890b0a2e 0x11a425785470e56 0x194c47f84291212)) (q (w 0x6842e985aa96eb 0x2dd43348b7a9723 0x1bfa5bac7571216 0x19a41a38481174a) (w 0x20cc44b8b7911de 0x21ac436878d0f1e 0x23d4329865108b6 0x191a5bdc90b0a2e))) (q (q (w 0x10d44818b9d8d8e 0x1b1c3244ba5885e 0xe1439687249793 0x9ec00f82f31797) (w 0x1b1c3238649089e 0x239c05680ec979b 0x8c4114806b117e 0x2f3e20682c30416)) (q (w 0x5d45e8c20b040d 0xfa43a988e90c3e 0x1bf44798bcf07be 0x206c43588950fda) (w 0x20cc41b878d0f22 0x23bc33483470902 0x116c5ba8ba516f2 0x23f43298651052a))))) (q (q (q (q (w 0x1d6c47a88ff176a 0x2dd63ab890b0a2e 0x23a25e7c235040d 0x82c11a861f0bea) (w 0x2f5615388f297a7 0x16ec4738bd303a5 0x21ac2ac8553021e 0x20cc3c5878d109e)) (q (w 0x240c33184811062 0x13242658ba50c8e 0x14f429d84c5098e 0x1944307845b16ea) (w 0x11d45da88fd0ca6 0x242c28b88ff08d2 0x74c4734b758eae 0x15642a9810f0b76))) (q (q (w 0x1204418878b109e 0x2e9432389030cc6 0x131c26484cb01c2 0x11d4307853b098a) (w 0x2d1a070c90b0a2e 0xfc26b4b478bc2 0x12bc179801f0d96 0x73c0d0819f01fe)) (q (w 0x2d2a5d2cb4703a6 0x29c257801f0e56 0x2f4e5a38ba5015a 0x16ec1148b7b0c41) (w 0x2dee485851711ea 0x239c5ebc23517a5 0x33406780e116f6 0x116c2148b750652)))) (q (q (q (w 0x194c328806704be 0x11a45da88fd1212 0x3863ab875b11fe 0xbcc00f803d061d) (w 0x74c0e7872d01fe 0x132426580e30e9e 0x3340678bd30a76 0x38e5a3825f0652)) (q (w 0xffa5bac26d0c79 0x2dee1038201076e 0x2e1a3c3c7890f0d 0xb5c32583070e12) (w 0xe5a3c4c27f0c92 0xb5c1b182f306fa 0x1e2c4278552970f 0x50c09a801e97a7))) (q (q (w 0x239c5ecc37b0732 0x2f6e1e783d511e2 0x1cbc5eec3810e49 0x1afc25782f30a8e) (w 0x10d448186470d7a 0x21442a98909085e 0x2f6c39d88ab0f1a 0x19c12f8429055a)) (q (w 0x23fc23486530ca2 0x2de45da88fd0b72 0x384487876511ea 0xa1c4814bdf97aa) (w 0x192a5bbcb770d4e 0x10bc21a8903050e 0x229c3c588310902 0x7c1798b770e6e))))))) (q (q (q (q (q (q (w 0x116c21483830702 0x2e9c4354b779212 0x23a42fa861710d2 0x15bc5bb83a907ee) (w 0x16e4307845b0ee2 0xab44858517121e 0x2f7c485866917aa 0x194c328806704be)) (q (w 0x23bc5da88fd11fe 0x1dc2070c0e116f2 0x4d45884b778c1e 0x2de6555801f1623) (w 0xaf25d3c1351641 0x2f563328bb584da 0x2c825efc38105e5 0x2e3447d4be18286))) (q (q (w 0x38647f856b01c2 0x155a5c6c72b0e49 0xbca5f1c5bb0252 0x1cac39684af0d96) (w 0x2f965a387510e9a 0x2aee39b8abb0c41 0x3845f3c6510e51 0x1e34428855281c3)) (q (w 0x2fae39d8be99156 0x2fb613686670c79 0x10625f7c43517d1 0x10d44fd4bf187e2) (w 0x2b9430d4bf39406 0x27ac35389f297eb 0x2dfe5bf873a97ef 0xe3c5fccaf10811)))) (q (q (q (w 0x2ff628b862097f7 0x1ce25ffcbbb0c35 0x21c441b4c0196fa 0x121c602c7ed1807) (w 0x19a428b82c3180f 0xa844f24c09868e 0x1f1e3c987c69817 0x302c4d54c0d830e)) (q (w 0x303e11b841e9817 0x187a608c1550309 0x33c0794c138a3a 0x199c60382c0982b) (w 0x305e21a8552980f 0x26fa60cc11f1231 0x2bcc4554c1b8542 0x10bc39b8555183b))) (q (q (w 0x307e324864b0d4a 0x30864578b3d0aad 0x1df40054c238e76 0x2f142414c258efe) (w 0x193c52d4c278aaa 0xe4435286a704ca 0x1e44455880b0e6e 0x155c42888550f1a)) (q (w 0x191c52d48558b72 0x1652614c6a50d4e 0x2e044274c2b8c1e 0x10d433385550582) (w 0xc9c18f84169703 0x30be4028390985b 0x3022552caa5030d 0x280c53e8c318102))))) (q (q (q (q (w 0x199c2424c339362 0x30de5e98830986b 0x30e60408667090a 0x80a61dc2e50e61) (w 0x30a45314c3d833e 0x28e43538a409853 0x31062fa8948987f 0x1c4402084c508a9)) (q (w 0x151c5c54c438c92 0x1af417984af1717 0x191a622c69d0d7e 0x20461a4c479886) (w 0x267c4e389cf186b 0x20c4455873b079e 0x213c428878b0f1a 0x10d44e74c498aa6))) (q (q (w 0xf3c5ac4c4b938e 0x1c42627c125189b 0x188439b85030d4a 0x1e3443488ab18a3) (w 0x16e442788510f16 0x27ac21a89e298a7 0x315e25e873698ab 0x315415e82a11351)) (q (w 0x18c421a86370c66 0x20ec3bb88830d6a 0x12f42f685f10936 0x1cdc30d83d30d32) (w 0x229c3f4886f0e76 0x207c3c5878d0f22 0xa5420688191036 0x314262cc4230b72)))) (q (q (q (w 0x1e2c3c888a710de 0x31462dc8819103e 0x316e48b80811241 0xf40c3801f026a) (w 0xdec1cc8397021e 0x312c62a82a118bb 0x1e343e0864718bf 0x1c44281862110d6)) (q (w 0x317a630c42f04be 0x2c4448d4c5f84be 0x9fc1448c5d003e 0x11f4160899e98bb) (w 0x26fc4e382a108f6 0x317c325826518ba 0x1efc3f388690c42 0x1a9439b88a70f16))) (q (q (w 0x314420483d518c2 0xa5412f8c590666 0x100c3b886eb045e 0x313c217860f0e66) (w 0x2f7c1d44c518b72 0x268262cc25f054e 0x9fc23d847d0582 0x188462c89bf13c6)) (q (w 0x229c3c587e710d2 0x1a942b782650e6e 0x191c35f864b0d3a 0x118c3298651052a) (w 0x2aa223dc42f0b72 0x11ec6258c550ade 0x10a46278c5107be 0x194c32a865100ce)))))) (q (q (q (q (q (w 0x1dc411785b908c6 0x11ee30787330806 0xa844d484351361 0xe84622447d98aa) (w 0x1afc12f82a718b2 0x4944df4c518d3a 0x314c179855506fa 0x16e438486bf188a)) (q (w 0xb1c6214c4593e2 0xa7462286470c92 0x24fa621c54f04be 0x14642fa88cd179e) (w 0x20c443484830c36 0x1a9439b88a70f16 0x155408f891b188e 0xc9c18f808118a6))) (q (q (w 0x310c15689a10652 0x97c22d842913c6 0x194c32a865100ce 0x16e42a7846908c6) (w 0x1ccc2018771045e 0x128c5d94bcf8c1e 0x10400f84550942 0x31445d9c6470c92)) (q (w 0x15bc2b38bcf1887 0x19c12f84290ad6 0x11a423186530ca2 0x1ccc20187710a9e) (w 0x12025e7c47b0c1e 0x271c4e7899f0cce 0x21ac3c688331642 0x155428181250c42)))) (q (q (q (w 0x31162dc8c530e22 0x2aa435183b905e5 0xa36146837b0e4a 0x314c622810f0aa9) (w 0xc141464c458b72 0x31761bd8396851b 0xf3c4e385191195 0x21443c688ab0e76)) (q (w 0x317e2dc8b3b0aba 0x1884550caa10fd1 0x20428c82c318c3 0x273c4cf88cb0cce) (w 0x317462f8125138e 0xccc11785b906d2 0x318e1dc872498bf 0x97c1798c590702))) (q (q (w 0xdec4ea4c65854e 0x1a8c3928c4f18cf 0x31141468c5f18ca 0x97c22d856f0ace) (w 0x194c32a8651052a 0xa8411785b908c6 0x1e4c3f7428d854e 0x11ec22d8c488fdf)) (q (w 0x306c2dc8bcf08c6 0x2e1a60dc5b9189e 0xb1e12f82c70596 0x2aac165c37f003d) (w 0x47c48d8b878732 0xb1c6298555021e 0xa742dc825f13e2 0x314c2a942c7845e))))) (q (q (q (q (w 0xb1c156831f188b 0x97c2148c1b051a 0x16e432a865100ce 0x1ccc2018771045e) (w 0xa365e7847b0c1e 0x267a163c29d05e5 0x31125e7c6390cce 0x1dc423d828d0e12)) (q (w 0x19443078403045e 0x2f9c39980e10caa 0x2f3c4e7428d8b72 0x21dc2aa8125138e) (w 0x1cdc455878d10a2 0x1a9c3b289d688f7 0x26e25e7c9cf1382 0x268a60dca4117da))) (q (q (w 0x306c3b289fb17da 0x19a453e4c1b8d4e 0x280c0408765090a 0x21e460d89b11472) (w 0x214c3c5878f1062 0x2f3c092855d109e 0x159c5d9447b88f6 0x26e25d9c4290ade)) (q (w 0x268c4d887650d4e 0x1a945d9847a9837 0x21443c688ab0e6e 0x19c12f845b0aa6) (w 0x118c39986530ca2 0x155a23dc2a10a9e 0x20c4622c78b109e 0x20428b8669090e)))) (q (q (q (w 0x31262dc86a71472 0x312453e84351481 0x145c33484869893 0x1cda62fc08118a7) (w 0x1d946248c699842 0x312c23e812517e6 0x159c6324c498b72 0x192c34e830b0ade)) (q (w 0x11ec2178c490c8e 0x118c329865108b6 0x67c0e7447b8b72 0x31ae09285569893) (w 0x67c1794c6d937e 0x1e344288c6c98df 0x191c35287371156 0x1e4c4064c6d8b72))) (q (q (w 0x26841b580f48f27 0x20426284d1119a 0x1154105822d00d6 0x145c0208b3b184e) (w 0x1d9409289f3183e 0x10bc4ee89bf13c6 0x153c22d842918da 0x2fdc5574c6d8b72)) (q (w 0x27742ab876510a2 0x31c628b8c26955f 0x10f621e84371471 0x2aba5d1cba305c1) (w 0x1202639c5b9024a 0x198c28b878b1062 0x1d9439b89d7114e 0x273c4e08bcf1896)))))))) (q (q (q (q (q (q (q (w 0x11ec6368c73138e 0x118c329865108b6 0xa345f380e10b72 0x134407788e288f7) (w 0x28428185170a32 0x82c020862108aa 0x1a945b986470c92 0xca443588ab0e6e)) (q (w 0x314c4f94bcf863e 0x26843b2845b0102 0x10a45e7878d1066 0xab43b285b90a9e) (w 0x31725e7c06704be 0x31ce6328c6d850a 0x192c01b84cf08a9 0x31d613f87890c92))) (q (q (w 0x1cc41758bb30559 0x15241bf84a10e4a 0x1924020801f08aa 0x19c12f84290c8e) (w 0xca418f80ee98ef 0x2f0c5e782ad119e 0x146408780370076 0x120c2aa84550a06)) (q (w 0x10a42178645099e 0x153c033825f08b6 0x1e2c41880810562 0x22ac3c68851114e) (w 0x2f3e2dc86a50e6e 0x12845d4876513b9 0x97c15682eb0e62 0x5bc6324c798e66)))) (q (q (q (w 0x15241bf872518f2 0x192c1428289003e 0x2f3c4d14c7984be 0xb8c367876513f6) (w 0x15540878bc3055a 0x31e42178645099e 0x1cdc455878d10a2 0x10a434e86a518ea)) (q (w 0x194c328806704be 0x1ccc231854f01c2 0x11ec1468be70b72 0x11542518c76979f) (w 0x191c324804104fe 0x1944214847b179e 0x1ccc231854f0ca6 0x31de5cb8620979f))) (q (q (w 0x1464630cc610575 0x20460488e3068a 0x14746304c79845e 0x2904469834700f6) (w 0x30ba630c22f18f2 0x30244eb4c79824a 0x192a604c0811382 0x15541328c7b885e)) (q (w 0x31e6092884f18f2 0x31f64d18c4f133d 0xb8263fc5170901 0xa844f147f58fea) (w 0xa844ee4c819352 0x320c61a89a29907 0x1574427878b1062 0x1d945018bf313f6))))) (q (q (q (q (w 0x15762dc846308b6 0x1214641c66714f9 0x29f2642c08118a6 0x2046428c53086a) (w 0x22ac39b8c1b187e 0x21443c5878d1062 0x126a428c5b9109e 0x21442ab4c1b907e)) (q (w 0xa8455748518b72 0x116c146855d10a2 0x2f9c2dc846301c2 0x2ac44f5455d979e) (w 0x9941bd89f313c6 0x21462dc839f0732 0x16e422d8c391345 0x1d944fd8bf31406))) (q (q (w 0x21443b2891d170e 0x97c214828d08f6 0x2f3c5f3846300ce 0x3842ae811f021e) (w 0xe6413e82ca851b 0x2044dc42cb873e 0x226444b447b8a2e 0x1bfc428c86d0abb)) (q (w 0x2e5c24048978c42 0x145c21a86630c42 0x12025c3c9b1155f 0x16aa5e7c4350cc6) (w 0x1ac0c34c398342 0xbcc2a48bca990f 0x2f2e140827b003e 0x1efa644c5bb1675)))) (q (q (q (w 0x20c2645c8051152 0xd1c5ea4c8d956a 0x29044e38a3917ab 0x32144dc4c8f9352) (w 0x323c6198435179e 0x21ac3c687e91066 0xb02648c22f0c3e 0x199c649c8390fde)) (q (w 0x324c6294c95990a 0x268c50580810cd2 0x1e2c6174c9393f6 0x61c64cc7bf192f) (w 0x20460481251937 0x134405080ee9813 0x26a264ec041098a 0x47c4904b87970e))) (q (q (w 0x328655a87e6993f 0x28fc1858c6513c5 0xe445c18c8e9947 0x7c4e38287024a) (w 0x278c632838306f6 0x28fc132829504be 0x7bc07a4b8393f6 0x28e432384c5193a)) (q (w 0x1ac03d866511a6 0x1e343f482bb057a 0xf7c200840d1036 0x31941d483050612) (w 0x28fc1328295054e 0x7be4fd89a9068e 0x278a652c42f0c8d 0x1cac39684af03de)))))) (q (q (q (q (q (w 0x8bc6518b830e4a 0x1d5c3ad8a3f13f6 0x2e0e01e839883df 0x245a651c0350141) (w 0x2e1c2d685bb03a6 0x329e184803d050e 0x10bc2dd811f18e1 0x12bc5d284d7122e)) (q (w 0xea43a2872b0802 0x329c00f83830e4a 0x3ac29e88c900fa 0x26dc307845b0852) (w 0xc2c184830505ca 0xa142dd8b868e8b 0x31c62a78153122e 0x103456ecadd185d))) (q (q (w 0x2e9c464899f0696 0x4340878c71046a 0xea41ef840103d2 0x116c214801f0706) (w 0x20c20f4c2e504ca 0x267c5e78125192e 0x145c14382831866 0xa541328c931862)) (q (w 0x7dc638810c994f 0x1d141d480e3019e 0x329c00f81e90706 0x26dc4d082a718ca) (w 0x116c649822f1862 0x99414a825f0c1e 0x328c2b587570eb6 0x2f9c2b7856703de)))) (q (q (q (w 0x194c070846308d2 0x7a621480670ca2 0x20461984351929 0xab45a9872483df) (w 0x191c1448c650e86 0x97c0078041050e 0x2d4e1328c088e8b 0x327449885bb18c1)) (q (w 0x12bc194831f026a 0x1cac15686470732 0xa143928c650e86 0x1d1400f8b5306fe) (w 0x26e4547822f03de 0x10a40f48a411416 0x19c14a825f08b6 0x11a423180e10ca6))) (q (q (w 0x2f9c3ab875b04ca 0x7a632885670ade 0x18f23a2c2a113e5 0x2f3c418878b10ea) (w 0x145c23e89eb0cc6 0x1a7422a864690eb 0x278a5a9cbcb0946 0x1d145a9887590ea)) (q (w 0x19c12f845b0852 0x118c2a786530ca2 0xa7415082b104ca 0xa0443a89f28e8b) (w 0x7a415882a10e8a 0x116c1328be70eae 0x4941c841e988c6 0x21d63ab87288e8b))))) (q (q (q (q (w 0x19441508b5393e6 0x30263ad87289797 0x246c4f585bb155d 0xfc3258c6193c6) (w 0x116c21482cb1556 0x280a638c06704be 0x145c5e7848318f6 0x2a9c1794c7b93f6)) (q (w 0x8bc1118a09123a 0xdfc1be801f18e2 0x19c12f8429072e 0x2dee0718b7a98e3) (w 0x85c504891d1282 0x183c105822f0446 0x327644c8834992b 0x61c63d8ca78f86))) (q (q (w 0x2dee11a8b7a98f7 0x37606f80dd05ad 0x16ec217864b1251 0x145c5e786210906) (w 0x20d43e0878d10d6 0x37e4f187c30f1e 0x61a60cc1251831 0x80a06fcc1901be)) (q (w 0x1cb439283bb076a 0x1ac16b836105e6 0x3345bd80dd01be 0x19c3758c950c1e) (w 0x37622d825f0852 0x1c941dd83b50411 0x4241c34b7b8e5a 0xd84057830e8213)))) (q (q (q (w 0x1d0c39584af119a 0xbcc10481090e4a 0x10a406e8b7b07fe 0xc3a057c25f18e2) (w 0xb5c03580df0156 0x2d1c63040dd86c2 0x374179872d0e9e 0x2c6a06ec45b0852)) (q (w 0x278c23e893f0a2e 0x133c0488043021e 0xe14366801f09aa 0xa84158825f05ca) (w 0x16ac25740df8dd6 0x37c17981090d96 0x3743a387430e4a 0x194c328825f0852))) (q (q (w 0x376033829d0542 0x16ac39283bb05e5 0x12bc3a387430d92 0x233206fcbcd0c92) (w 0x325405780df01ba 0x31c421480670dd6 0x194432982a1053a 0x2be15089f104be)) (q (w 0x2f3c06ecca7030d 0x26fc4f5807d024a 0x14744f880df13c6 0x159c6388c95015e) (w 0x116c214856b0ade 0x118c329806704be 0x302414e82a108d2 0x1562057c6eb0ca2))))))) (q (q (q (q (q (q (w 0x2e5c30f40df978a 0x234a23ecbcf07ff 0x2ba58dc5170a3a 0x1ca40708bcb03d2) (w 0x29c0e940af8ca2 0x277461889a0978b 0x1e2c42785549797 0x18843258869085e)) (q (w 0x245c2dd811f170e 0x2e1e28b822f1862 0x17d42d581a11275 0x1b243658c91095e) (w 0x2d1c375845b0e9e 0x10325a3c429136e 0xccc3c68bcd9036 0x2d45e7830f1066))) (q (q (w 0x192425783df1866 0x1c743a1872b0752 0x15bc2b38c65168e 0x8bc28b86eb0ad6) (w 0x3174214846917ca 0x194c2318b87054e 0x30c412f89b70ca2 0x116c5e5845b052a)) (q (w 0xa545e54b47852a 0x14ec07a4b8788b6 0x2f2422a80370076 0xccc4678c330c96) (w 0xb0c105822d04da 0x10a40928c7b1926 0x19a4375854f0c1e 0x314c41b87910fda)))) (q (q (q (w 0x2f2e22d89a30102 0x2e1c5e58c5d1381 0x194c3288295168e 0x7a4070846908c6) (w 0x1f44644b47815e 0x3746294b878102 0x30245a340dd8102 0x2a8c3104b478ca2)) (q (w 0x1b243244bcb830e 0x318664b87e697cb 0x28e46478c7184da 0x2aa44e38be5024a) (w 0x2dec4f182a705e6 0x28fc375829504be 0x194c2b389a913f6 0x3840578c0903d2))) (q (q (w 0x2dee5a384630ca2 0xca4066823501c5 0x20644548c7881c7 0xf3459c840f1472) (w 0x49407189210b76 0xca41568aa9138e 0x97c307842916f6 0x1bac234865300ce)) (q (w 0x27ec1a3822f147e 0x26a432880e11812 0x38e0578463168e 0x323a5bdc17513c5) (w 0xbcc3f48be5072e 0x206c1d083fb0f1a 0xf7c193840d055a 0x28fc033829504be))))) (q (q (q (q (w 0x31ec2b580e298f7 0x1bac0f4865316f6 0x30244fd8347045e 0x2d1c4d4865101c2) (w 0x1562071c0af08c6 0x4943258b7b885e 0x278a63dc9c7191e 0x213c3f48c7b18ba)) (q (w 0x206440d878b0f1a 0x38c4a283e9081a 0x30244fd822f068e 0xa543758b471352) (w 0x38423186530ca2 0x2902071c0af03d2 0x213e231865110ea 0x7bc1368c5d13ad))) (q (q (w 0x26e46328be51866 0x1ca43ad8757151e 0x194c328829508b6 0x24720f7c5670ade) (w 0x2d4a5a3c22f0446 0x2bc071884f03de 0x2be32880e103d2 0x2a071cae30f7d)) (q (w 0x326a0f4c7770eea 0x97c62141ef84da 0x9945e189da8eeb 0x61c160810f024a) (w 0x1e3c3c887c30fda 0x199c61a8835106e 0x159c3ba8a81086a 0xa844de80810ade)))) (q (q (q (w 0x116c214822f13ee 0x194c3288067052a 0x118c52284690a9e 0x1d945f347759536) (w 0x1dd654d8775141e 0x2564427c3f70829 0x4940c3820b042e 0x276a5a9ca450102)) (q (w 0x9941998b5318ba 0x1f0c3f682c10586 0x20d441b878f0f22 0x19a40408c53141e) (w 0x27dc15089bd1862 0xa340578a450eea 0x38414a845b08c6 0xa362dd8556815f))) (q (q (w 0x1f0c3bac8990fd5 0x2d4e0578a66906b 0x1cdc45887930e89 0x155c07181809887) (w 0x3246071855698f7 0x2152649c2590e89 0x19443078595091a 0x1d9453181250a9e)) (q (w 0x2f9c2dc8c4f13fe 0x30a2246c0e1015e 0x2bc4f34855885e 0x104c2088c149853) (w 0xf542044c1587ee 0x235c1ef8c1513fe 0x61c0aa807b1552 0x31143df88190302)))))) (q (q (q (q (q (w 0x123c248822308c2 0x2f644d689250b2a 0x10a461482a1054e 0x153c033825f0c1e) (w 0x2f9c24689cb0b72 0x305607080af16a6 0x279c5ecc25f17b1 0x305408f8c29924a)) (q (w 0x19c214848d1396 0x12365a980af01c2 0x12343ad80af13fd 0x30bc1368a5a96a7) (w 0x249260ac12518f2 0x140c4a488d717ae 0x78c03d8b630bd6 0x103c206861b0c42))) (q (q (w 0x20644348181030e 0x2d4460a878b0f7e 0xa9c4d683471862 0x97c22d84290542) (w 0x194c3288067052a 0x298c5308125045e 0x15620f1c9e70eae 0x1fc43bb8825087e)) (q (w 0xf8c1f383cb05c2 0x21345ea840d081e 0xd1c09287e5102e 0x684257477780ee) (w 0x8d45d281cf0a5e 0x2d8e44f87c08fcb 0x2f5e0c08ba59036 0xfa40ab8c15881a)))) (q (q (q (w 0x7c05387e51292 0x56a3f2ca6101ee 0x1e343e0818103be 0x142c275861f10d6) (w 0x20fc24d85f10daa 0x1df43bd877f0f66 0x211c3f28ac30ef2 0x1ec46b87770f2a)) (q (w 0x297c092842900de 0xd1c1178a1912f6 0x77e22d8c31146a 0x684275c381077d) (w 0x2f943a184af05e6 0x296c4a486491792 0x2f541ef83e904ca 0x206c3f5840d0576))) (q (q (w 0x1f043e1878d0f1e 0xd1c5a881df030e 0xa8415389ad1862 0x2984531892513ce) (w 0x16b42dd85b70b5e 0x116c214812503c6 0x1944033829504be 0x77e11787570ca6)) (q (w 0xd1c2068c451031 0xa8455489ad07be 0x2d4c0ef89cb045e 0x12343ab80af14c6) (w 0x279c070811f0b76 0x99415d41e3815e 0x78c0aa8c7a8eef 0x47c2dd8b53045e))))) (q (q (q (q (w 0x77c4e58c2901c2 0x1234033842916a6 0x194439480e1015e 0x77e2bc89fe815f) (w 0x61a0f1c58b08e1 0xffc629448d80f2 0x162c523477b8a2e 0x27923bfc4630efb)) (q (w 0x1e56150878f815e 0x1e543d9c57913cd 0x9b460347958542 0x1fae3d989e48fcb) (w 0x30c45198463148d 0x116c3c782a11356 0x27f43ab8a53052a 0x3840578be70eb6))) (q (q (w 0x20fe2fa89468f1f 0x298c4d68c311469 0x211e2bc858b13fe 0x2b0e179874317b9) (w 0x1d6c14a845b108d 0x3845f3878f0eae 0x145c53148478542 0x1eca603ca3516a7)) (q (w 0xb2a3c7c78f108e 0x2c84156484784be 0xb2a617c25f1853 0x10a412f8067162a) (w 0x31e6228864a8597 0x61264ac2a70f65 0x2040c24c9b974a 0xb2c64a8c289953)))) (q (q (q (w 0x19c12f8429162a 0x2aa41ef8b7e8597 0x291c4f28a570ade 0xf542e080e1045e) (w 0x1e3c05782cb14ae 0x2de612f8b78962b 0x2c544918bd913c9 0x2bc16580670852)) (q (w 0x2bc15389e4962b 0x170455d4c298596 0x248c35382231577 0x294463a8b791496) (w 0x2de6519851714ae 0x1a9c3c588a70e6d 0x248c52588310b82 0x2045ec8c7318a6))) (q (q (w 0x28cc5bc89ab055a 0x291c3bf856f0ace 0x19c12f845b0852 0x194452880e10ca6) (w 0x2c544fe876514a6 0xb2c3c78a5717ce 0x2da2165cc29015e 0x4840c3456784ca)) (q (w 0x248c12481d28eff 0xf6c2d680a9007e 0x1ce439b86cf08aa 0x2ecc32586a5099e) (w 0x9b41a48a4b11aa 0x1fb416082c304ca 0x1e2c3c889e5114e 0x19a44fe8831106e))))))))) (q (q (q (q (q (q (q (q (w 0x10a43758c3118a6 0x20452b8a5108b6 0x1f9452547919466 0x10a43888c470a06) (w 0xb023f2ca3308b6 0x292a41bc26d0cce 0x6140aa883718a2 0x229c3c587bf0fce)) (q (w 0x20414a86a50e72 0x2c563b289fd079e 0x1fa441b85670575 0xccc207881b0f1a) (w 0xf3c4f28b150fca 0x294c3b289fd045e 0x97c21480810f22 0x19543288067052a))) (q (q (w 0xb2c4e480e10ca6 0x11a43c78a5717ce 0x2bc52384631466 0x15e4057c0af1816) (w 0x1e460ce81cc8acf 0x1f96033842903c5 0x3c258ac56713cd 0x20141c74b698156)) (q (w 0x2d4c5a84b798f16 0x2ca41c74b5388d2 0xd940784b298f8a 0x67c00f82f30162) (w 0xfdc5c4820502d6 0x10a4492894911ae 0x74a5d9c06704be 0x67c0a282f30162)))) (q (q (q (w 0x2f660b58205003e 0x2eca605c3f71711 0x82c1118217045a 0x12a427c84ed09ea) (w 0x183c033842908e2 0x1a9c2d688969853 0x296c3348bd90692 0x145c49289ad1766)) (q (w 0x754033825f0852 0x2d443078c0b07ee 0x13b425482a70542 0x10a423884f909ea) (w 0x1f3c3df4bb380ce 0x17041ed8181037e 0x2efc5318bb3023a 0x64c0818155003e))) (q (q (w 0x183c1fb82051816 0x1274329865104be 0x11c427a84f90952 0x6123e7c0670852) (w 0x17d41ff4bb3994e 0x145c4d6894918be 0xffe531845b16a2 0x1f3c11b8b5b1249)) (q (w 0x162c2388c2907fe 0x19c21487650af2 0xa84057878f01c2 0x3c21ffcb15054e) (w 0xffc4ff47cf86d2 0x299a1ffc0af0af2 0x1e3c1ff8b5b8af2 0x1e3c53343ff815e))))) (q (q (q (q (w 0x31925ecc0af0af2 0x302e38d86a31876 0x302c0aa8b290301 0x129c1e7822f0ca6) (w 0xffc5ec85670fca 0x3843c780af162a 0x120433189b89653 0x100c6478c851866)) (q (w 0x30c60e889109853 0x206c207833316c9 0x100c30787c10f1a 0x39c0e647c1845e) (w 0xef41b98c5b03a2 0x2ddc388873105ca 0x16b435287c1030a 0x8bc201873b0e72))) (q (q (w 0x24ea073c1550d46 0xfa43e0c9450102 0x1cc417286d096cb 0x323a368c6a30e22) (w 0x1b44614847b88f6 0x11ea5bbc42f08a2 0x9941c6447b977e 0x11ec368864b1853)) (q (w 0x2ddc2b285ad0c42 0xccc5b2816b003e 0x201c0c28409081e 0x1f9c40c883110d2) (w 0x22ac3c5878d0f7e 0x10a40aa80e7114e 0x1a8c1e7822f08b6 0x2ca40878c0b0e36)))) (q (q (q (w 0x127425384ed08c2 0x19c14a825f0fca 0x1e3c32986550ca2 0xa9c15080af0596) (w 0xffc5ec80e1162a 0x192c52d40e78ace 0x1fa41c6883704ca 0x206c3c5878d100a)) (q (w 0x2041f484091032 0xa545a889ad1292 0xf3c11786530ca2 0x20451a447b8542) (w 0x81a2b3c11d030e 0x20411a818502aa 0x11ec51a88d7124a 0x13e427a83450ace))) (q (q (w 0x384117846108d2 0x229c45487bf162a 0xccc38886a50e72 0x1e3c20187710ca2) (w 0xf3c32a84ed0c1e 0x103c1ef89ad17b2 0x11a411783cf0812 0x20da23dcbd901c2)) (q (w 0x28d452d85678102 0x1ce43528647135a 0x22a444f88a70fd2 0xa5423d88191036) (w 0x118423486530ca2 0x11ee5ec83cf01c2 0x20424282b50719 0x208c40689ad16a2)))))) (q (q (q (q (q (w 0x1c4435287411162 0x20c420783330ee2 0x1954328845b1032 0x11a4276878f0c1e) (w 0xf3c070822f0806 0x2ee423d842f17b2 0x1c9215acbd9079e 0x20da368c5450706)) (q (w 0x296c0408c35180a 0x7c2288b51135a 0xad42e080e70da2 0x2c545ec847b085e) (w 0x10a422d825f052a 0x11a4057865300ce 0x67408640e181c2 0x3844e540e7826e))) (q (q (w 0x272a070c4690596 0x11a416580e107fe 0x8dc56840e18f2a 0xa844d142b58412) (w 0x3845f342cb93ba 0x10a42bc81e281c3 0xffe606887283c7 0x19c05780e103c5)) (q (w 0x3865768620815f 0x2bc0f1c5871395 0x1e2e2c389e688f7 0x2b244238c2f054e) (w 0x10a4057806704be 0x161c057447b88f6 0x1e3e04780ec8f1b 0x2b0a3cac78d14cd)))) (q (q (q (w 0x3c3248be50a9a 0x114e22984550082 0x3c3f2c54d0e49 0x1b24179828b0702) (w 0x1fa6323864b0e86 0x296c5e78c0517a9 0x26b45318b5313fe 0x114c3f4845b165e)) (q (w 0x97c3ca87570eb6 0x129c24e82a70712 0x1e34033842908e2 0xa5423d82a10ca6) (w 0x1e3452380af0ca2 0x2ba229c6510e52 0x161c238447b8b26 0x163423d84530952))) (q (q (w 0x114e05780670852 0x3cc07584cb0a75 0x132e2fa893e88f7 0x114e3c6845313cd) (w 0x7323cac7570e29 0x4a45ac47e98342 0x8745ff480587b6 0x43c2ab4807879e)) (q (w 0x211e5fc838c901b 0x229e1ed821117fd 0x1f92454c6a70e6d 0x2c0c5c4819d0742) (w 0x24923f2c4290466 0x13e460587e5100a 0x164c4a48471094e 0x194c03384290b0e))))) (q (q (q (q (w 0x153c39980af0c1e 0x11c23f2c4530b72 0x13d42c38ac38b26 0x19c214878b0fca) (w 0x163405747e5815e 0x2b442c38a4695a3 0x2eb23f2c0af0fca 0xeec3924aed870e)) (q (w 0xed46314b03877a 0x15345768b03040a 0x13e44a4816302ba 0x164c0c48471094e) (w 0x10a412f8ad10b0e 0x1ccc057865300ce 0x5763f2838908a6 0x10a42b884f51585))) (q (q (w 0x59456143b580ce 0xed40ae84a912a6 0x2bc03384290fca 0x1abc1ec873882bb) (w 0x1cdc42a8480876b 0x21c444f88af1066 0x19a430b886f10d6 0x27fc3b28a6316a6)) (q (w 0x28d44d685b9100e 0x16342c98471148e 0x10a422d89e70542 0x2bc329865100ce) (w 0x161c0ae85f508a6 0x2b7c431415d815e 0xca406644538936 0x1f961a2840e8ca7)))) (q (q (q (w 0x272a403cbc70c35 0x279a0aec78d02ba 0x57412f8ac91642 0x19c3c68429015e) (w 0x133c32440af97ce 0x884207415d8c96 0x1714402478d87aa 0x5ac0d38208900b)) (q (w 0x58c1d4485587f6 0x21be41a818690c7 0x2b0e04086690586 0x2b2623484610b29) (w 0x19a4568c0810585 0x6c00b817895bf 0x2c5607e814a95db 0x1d2c38e8305072d))) (q (q (w 0x146c2434b29860e 0x2d4e2e28c2296a3 0x6560ca81971619 0x5fa0cbc8b30df9) (w 0x1d8c39448b381c6 0xb942004b658cee 0x18b432d4b7785c6 0x340bc4b898ce2)) (q (w 0x22cc2ac4bad801e 0x21da459c20d023e 0x2e0c62e4b5d96ba 0x10d42ac4b8386f6) (w 0x2f660b78a2e978f 0x2f9e040807b11a5 0xb941be828f072d 0x302e126841e97f3))))))) (q (q (q (q (q (q (w 0x308e2438ca702fd 0x30be09a8143145d 0x30ce03280670755 0x317407e803d145d) (w 0x1b9a61dc37b0732 0x32342424c4789ee 0x314e18481d298a3 0x2252631c62d0cb1)) (q (w 0x2fc41794c73913e 0x2fc620f836706b6 0x2b6243bc89f10ed 0x227e20c841f06ce) (w 0x197a63ac1691699 0xa543698c8588b6 0xbcc1b2841e991f 0x18fc5ae873e992b))) (q (q (w 0xa540aa83aa8e7f 0x21e644c887896bb 0x1bfc419cc731065 0x1fc28d8c738912) (w 0x107c1b28ad8994f 0x3141984cab8832 0x32b615383a68663 0xefa657c3f105e5)) (q (w 0xd41cf4cb1833e 0x1aec3a54cb38066 0x1eee19087ba996b 0x1eea65bc05b0cb5) (w 0x107c1cc839f06fa 0x1cdc56686fe9973 0x32ee01b864a959b 0xe5a65ecc1d0e6d)))) (q (q (q (w 0x146c2444cbf8e42 0x1e1e3c3800a9983 0x1222661c3070c99 0xaac1d54cc580fe) (w 0x33260628206998f 0xe6a665c0c101e5 0xcac1d34ccd8512 0x2aa419383aa999f)) (q (w 0x334e1798cd186f6 0x20cc2434cd58e5a 0xd1c1a288e299af 0x2086411882099b3) (w 0xff41d68329040d 0x337629c80f499b7 0x3aa66fc30506e9 0x1c92670c05900be))) (q (q (w 0xd244694ce38202 0x340a54ce59482 0x18c1d34ce7802a 0x33ae183874a99d3) (w 0x195a676c65f1511 0xd245054cef8c5a 0x208c3ec4cf1919e 0x27dc1ea891a8fb3)) (q (w 0x2a2c1ea892a99e7 0x29141ea892099eb 0x126c5e0882699ef 0x1c643264bc1887e) (w 0x1c7434e874a99f3 0x32e620c83991972 0x2a0267dcb1f0e99 0xa3a67eca45086a))))) (q (q (q (q (w 0x2b1267fc0390612 0xec05b4ac589fe 0x194e02f8652816f 0xe1a67fc25d19fd) (w 0x1a8c398438784c2 0x1ba634f86e88e63 0x11ca372c69f0dc9 0x10b431744738852)) (q (w 0x11c621484708c5f 0x11622a6c42b0a99 0x109c22a4459884e 0x115e213845688ab) (w 0xaba156c25f0559 0x1a7c37342af84be 0x1b3634e86cc8dcf 0xa3a367c69d0d9d))) (q (q (w 0x974145428f84ba 0xa4612e82908517 0x422149c25d0525 0x9743dd41098776) (w 0x1eee34f8c468777 0x1ada35cc6990d71 0x1a6435a46b78d32 0xa6612d82988d6b)) (q (w 0x10fa220c4230881 0x109422e443f8846 0x1b6e34d86da88bb 0x2d2213ac25904e9) (w 0x1a745d54b49811a 0x2fe61778bf89757 0x229a623c23f1955 0xd2465348a78b82)))) (q (q (q (w 0x2f6e47c8bda994f 0x2a64ac2491929 0x1de400547838f06 0x2e3c0800a8ef3) (w 0xb823c0c7f105c1 0x1fdc17047f18fe6 0x1fce41d849a85c3 0x126a3fbc83d0935)) (q (w 0x210c24d483b9082 0x126e422849a907b 0x1f5a2cfc8590b3d 0x22d42cf47d7916a) (w 0x1ea644c87a88b3f 0x1f123d5c8710f55 0x208c3ea47c590e2 0x1eb641187ac8fab))) (q (q (w 0x1fca3c0c8a10f01 0x228c3bc47f39142 0x1fc645187f08ef3 0x1f6a3fbc8a30fed) (w 0x22743f047db913a 0x208e44e88268fc3 0x21fa413c89d1055 0x2234005482b913a)) (q (w 0xb8644682e08017 0x1e6241dc88d1075 0x21943cf479990ca 0x1f2e43287ca8f3f) (w 0x212a416c8651059 0x219442f484190ca 0x1e0e43287829087 0x1f3241ec8651079)))))) (q (q (q (q (q (w 0x20543f147cd902a 0x1e8640a87a08fc7 0x7a252c4a5003d 0x109c00f442b8856) (w 0x20564b6801e884f 0x7a422ca27003d 0x10a400f44218842 0x10b6216801e8853)) (q (w 0x7a24fc49f003d 0x269c00f44ab8956 0x2166510801e9097 0x7a42fca13003d) (w 0x27e400f4865942e 0x21fe515801e90e3 0x7a446ca1b003d 0x289400f489993c2))) (q (q (w 0x228647c801e913b 0x7a451ca1d003d 0x234400f48b5938a 0x7e48f801e91a3) (w 0x12ba00ec01d095d 0x4c25748f992e2 0x6600c84ae8027 0x18ba257c99111f1)) (q (w 0x984084462f84c6 0x205612b88148213 0x1082422c98f1089 0x98c216442192de) (w 0x212e4ae884a885b 0x217a42cc98510b1 0x25e4432485f92ea 0x21c64b4887090cb)))) (q (q (q (w 0x223243fc99510fd 0x259444c48f992fa 0x22764c4889c9133 0x228a450c8ed1141) (w 0x258445a48a39302 0x231e46388d0916b 0xeb200fc915003d 0x19a465348d198b2)) (q (w 0x1e263448788922b 0xe4248fc8ed17b5 0x9b431f495d84da 0x25be5928b6e92db) (w 0x4c00c801d145d 0x57c21349719526 0x2de440c49a782ce 0x1a9c5b58738938b))) (q (q (w 0xc841bc49e184da 0x284e13e839a93f3 0xf5448c4a1786f6 0x2ec437f4a1b879e) (w 0x1474510c2c5143b 0x32ba512c34900f6 0x107c20c835906ca 0x28ae2d6861a944f)) (q (w 0x20625b5c71d0e99 0xeaa5d8c40f12de 0x2ff25edc17719c2 0x317c5214c59845e) (w 0xe5a653c45b08c6 0x2fe41be8cab807a 0x2ca419082f317f3 0x32be65c841f0832))))) (q (q (q (q (w 0x32e61cf8cff03a5 0x1552680cab50c75 0x145c2444d03823e 0x33f452280811a0b) (w 0x47c59d4d0794ae 0x10d46824d098b76 0x342e491892118b6 0x61c686c0e30aa9)) (q (w 0x34462dd811f1a1f 0x225a63bcc770911 0x61a689c6a90a26 0xc2c3664d159922) (w 0xc1c58f44d389a6 0xa3a68bc7510e9a 0xe5c1cc803d0616 0x34663a8874d0e3a))) (q (q (w 0xe9c13282950579 0xe6268dc37b18ba 0xbca68ec37d17f2 0x126a68fc36506b2) (w 0x1e1c690c50b0a26 0x349638e874e9a47 0x2ac056839d0d9a 0x61a693c1d319fe)) (q (w 0x2c1c37f4d298236 0x17bc30d4b078c42 0x1bf43a9861e8bdf 0x34b61a3840e9a57) (w 0x34be34c869b0df1 0x34c612d82590579 0x6741bf872b077d 0x314517897105e6)))) (q (q (q (w 0x2b405580c1018e 0x266407a80f3014e 0x151c5c84d339526 0x25c25c8c72b0c0e) (w 0x34cc52185250a5e 0x226a69ac06b0102 0x5b40864d378f8e 0x6741bf8d398a92)) (q (w 0x224517437f826a 0x145c6998a430126 0x347c4724d338a06 0x347a69dc9991526) (w 0x34f646689f112ca 0x34ca69fcd1d1a3d 0x226c37c4d3386fe 0x21cc44d8d2a9a83))) (q (q (w 0x56c00587b69a57 0x4546a1c04f0f6f 0x61c0c282c30246 0x35163f78d310f8e) (w 0x351e2dd811f0aad 0x352646682491235 0x1ae26a5c1771875 0x126a35cc83d110e)) (q (w 0x188430f85b70be2 0xfdc1d44d4d9a42 0xdec6a8c1751a9f 0x35564fa89571aa7) (w 0x5643c34d57842e 0x6146a28123022a 0x30ea6acc7c7030e 0xa5447283ab17b6)))))))) (q (q (q (q (q (q (q (w 0xb1415e841300f6 0x3174132837b1a36 0x55c2d78d229a37 0x186c30f807700de) (w 0x1f1457581870302 0x43c1828d1b0fda 0xe6467f803d051e 0x35541bd85f518ba)) (q (w 0x29546ab82b113ea 0x29945488997145a 0x348e3328a7e9a37 0x186a6adc5af0aa5) (w 0x357e2d78d5d8bda 0x2d7615e8b5d0301 0x1bfc6b0c5ad1681 0x16bc2f74d638c42))) (q (q (w 0x4540ab81808bdf 0x359e62288689acb 0x1d442d68d698c36 0xf4147830b1ad7) (w 0x17d41cc8397021e 0x27d46aa837b042e 0x348c68d8a650562 0x1b4c37e4d1b94aa)) (q (w 0x1bc6b28c249adb 0x306c6908d5900ee 0x144c28587c70bde 0x43c132839c9ab3) (w 0x156431e837b1adf 0x35c62118a1f13be 0x345c1ce85ad1019 0x16b467d480d99be)))) (q (q (q (w 0x1d4c544861b054e 0x1aac6a08a931332 0x357c6a687fb05ea 0x28b4548899710e6) (w 0x33ee6af8d4c8d57 0x21a41ee8ae30519 0x1e0467d810f101e 0x994134839d0ff6)) (q (w 0x20843f7840f057a 0x5d41d782950d56 0xfa41f183e712ae 0x265c399838907be) (w 0x29941178a2d1522 0x2032146c9f506f6 0x8d41d78d33063e 0x266437582b102ea))) (q (q (w 0x1474472837b1526 0xe741558c2e863f 0x18ec65382650cbe 0x1c6437c86d31512) (w 0x28ac3a8874d0d4a 0x3c2355c37b045e 0x17841838971018e 0x2ac11a874d0e96)) (q (w 0x15cc2318a88901b 0xff4179880d0e36 0x5d45c8831f07f6 0x1aac2f585f512ae) (w 0x290c4728d471266 0x358c28185170a3a 0x2ad45ca855d15d6 0x206c40e881f15c6))))) (q (q (q (q (w 0x1dcc146840d1032 0x2a4c4cc86eb0c1e 0x29944fa8a0d045e 0xf741708810851b) (w 0x1aae2db8d12863f 0x2d8c0c38d6f0589 0xa3453f480d975e 0xa366918a551a36)) (q (w 0x1594693830d016d 0x177c0a3874f03a6 0x74c67f839c816f 0x2da408c5df028e) (w 0x1ec205bc8110e3a 0x16cc6ae400b8016 0x2046182828e8f63 0xb0c088811b1a85))) (q (q (w 0x1fbc3e38187030a 0x9940878b5c9457 0x2d761bd8c5d0732 0x24ca617c04108ad) (w 0x2de1058223016e 0x145c653c5771485 0x1824303897099f7 0x1f1c3f78b5c9a27)) (q (w 0x2d762fa861f10e6 0x28ac439889b1ac5 0x1dcc2bb8a430102 0x2cdc4998b5d1aaa) (w 0x265c691860f19f6 0x1bac2a080b7145a 0xa3453289f50562 0xa360888782816f)))) (q (q (q (w 0x4c00c801d10e1 0xb1431b86fe96bb 0x33ee04085170912 0x122268dc57714a9) (w 0x3d2699c081086a 0x332a6a0c0a70126 0x16b42ab4ccb8112 0x353605580ea9a87)) (q (w 0x354c4f14d5d8182 0x280c6a989ea9ac7 0x35d628986209ae7 0x35de03781590309) (w 0x18ee12c863b1305 0x28326bcc1751281 0x35f61a38d7b9aae 0x92409a81ad039d))) (q (q (w 0x16ec3a789330e56 0x43c1858d690b5a 0x347467f803d051e 0x7542fa83970732) (w 0xac44fa8d5506f6 0xd1c506834911ca 0x15843a84d7d9afa 0x5dc5ed83a90826)) (q (w 0x33fc1478a2f0616 0xe6462e81390292 0x295419989f506f6 0xd244728a651afa) (w 0xac405b8347141a 0x2fdc2dc8736816f 0x18825fbc9e513ee 0x1dac20f4d7d8b72)))))) (q (q (q (q (q (w 0x134401d84569aff 0x36060a381d30aca 0x15dc6c0824919c9 0x11d46c04ce58a82) (w 0x355c5324ce599ca 0x360e1a38d57941a 0x36166a08ccb145d 0x35fe49982491afd)) (q (w 0x1cdc4558af31a8e 0x239419986eb0c1e 0x16e41a38a0d0692 0x2a7453f86a7153a) (w 0x15046724d47816e 0xd1c6aa8a0c99cb 0x9246724d8794ca 0x33962d685c11266))) (q (q (w 0x35fe50683331afd 0x29926c4c8a914fd 0x34826c5c5f51aaa 0x1d541f587fb0b3e) (w 0x1bcc6c381951596 0x362c30e850b0a26 0x2a444cb8d89114a 0xcfc6bf8d83145a)) (q (w 0x2834672860f066e 0x2a741a488e5068e 0x295453286eb016e 0x29546728abd1a8e) (w 0xd1c4728a0d1a8e 0x1a9c53286eb0692 0x187605b8a9d14fe 0x2a72379c22f1af5)))) (q (q (q (w 0x1d4c20648a59152 0x35646aa8a0d157b 0x157457586f90c36 0x22c445688af1042) (w 0x265c3798897114a 0x1a9c5328a2d1522 0x8bc6ab48a5953a 0x225e28b889699cb)) (q (w 0x351e0b68173145d 0x329a5ecc17717b1 0x229452a8ce5112e 0x29fc3538a651a46) (w 0x225e30e80b7153a 0x290c040851718e5 0x51c2b28577085e 0x170452a89330a82))) (q (q (w 0x187444b85ad0b72 0x29fc5328a9d0d4e 0x61a05bcd23016e 0x13c160461d821e) (w 0x1fbc3e3806f030a 0x1fcc44186b6912f 0x220e34c82fb096e 0x1ff2452c2650581)) (q (w 0x21221a8c3510f02 0x1ff628f87818fe6 0x61a198c3fd0661 0x108c61a4849805e) (w 0x1a6439b4c73884a 0x96c12c82c099cb 0x1d0617c87409aaf 0x1cea6acc43b17a5))))) (q (q (q (q (w 0x12cc31c4d7b878a 0x2c0974d7f8d62 0x4be132839e8017 0x360e03b8123030d) (w 0xa3a424c0771091 0x66c0f34d87807a 0x363604082c09b13 0x35dc0c281570ef1)) (q (w 0x45408885c89b1f 0x306c41d8c2510ba 0x36465b5839c8223 0x15926c9c4630cad) (w 0xec40f34d958a82 0x30943fa83e10812 0x36663db8d979aee 0x1ce26cdc081090d))) (q (q (w 0x102217cc6b305f2 0x3e40054d9d87c6 0x368602084269b3f 0x61a424c8490c79) (w 0xf842044da38102 0xc5c6c44da5878a 0x8d42bb8d80862f 0x35bc0c34d818a82)) (q (w 0x225e3e3806f112e 0x155a6b7c5df1b01 0x17d430d4d89822a 0x7400c88589b4f) (w 0xbec3a04da98026 0x36ae2178d948e83 0x9be13780770589 0x6140c3804f1b3d)))) (q (q (q (w 0xb126d6cd310586 0x36c60c38daf906a 0x4ba6d9c10f1b55 0x4be0c382c5021e) (w 0x15926dac2370359 0x36826dbc541028e 0x9bc6d64da184ba 0x36ee0ba83ae9b73)) (q (w 0x4be3e387ef025d 0x25125aeca0916b9 0xf942064d639ac6 0x1ed63da815a9b7b) (w 0x10346bd831b0fea 0x13c6728d311042 0x61c07c87ef0586 0x18e2672c7c7030a))) (q (q (w 0x34741794dbf8d32 0x1b7423485009b83 0x370e30480c70a56 0x1cda6e2c01d0851) (w 0x35945d044b7896e 0x2e866c185ef1aee 0x221e41e88870d69 0x306a6e3c88f0db5)) (q (w 0x2e8a6e4c45d104e 0x36946c18d771aca 0xcf419a88210f8e 0x12dc26e8b0c9b97) (w 0x188430d85ef1af6 0xcd46e588731162 0x2e8a6e5c5b9067a 0x35dc6b283e507a6))))))) (q (q (q (q (w 0x10342078da51b06 0x186c43988210f8e 0x2a8c0c24ba38b72 0x1e1c3d8849a9b9b) (w 0x36726e7c0f91b3e 0xcf43fc4d9d878a 0xf9c5864dd1866a 0x19626e9c40d07a6)) (q (w 0x23e26eac6df054e 0x298400e80130032 0x37661fa84169baf 0x361a6edc3f7082d) (w 0x2c8462e8ddb1652 0x2c13288489b0f 0x2ad41c48897073e 0x6140c380f91062))) (q (q (w 0x3ba424c8390f8e 0x6b400a80a1019e 0x127425088e5046a 0x146417182e5060a) (w 0x74414784570a06 0x212467f80410912 0xac40be8cb9073e 0xdec53f8a2d132e)) (q (w 0x2046db842f13ea 0x24cc0a385771486 0x295453285ad0b82 0x2e5c24448498b72) (w 0x1d526eec61f172f 0x205c5658ddf8db6 0x378e11a8d849bc3 0x379e4ab8de586fe)))) (q (q (q (w 0x36966bd8b7d1b49 0x80c1b4835d18dd 0x239429b82351b0a 0x33941bf817500f6) (w 0x2994549899912ae 0xf7c1e988691572 0x103c1ea8933081a 0x31ba6f4c8731042)) (q (w 0x8d46c2820306d2 0x612637ca931332 0x36745864deb8f6e 0x21a44108d591bdb) (w 0x2fa439b4def90e6 0x18843fe86b10966 0x290c2bb8a551bde 0x2fa65168a91132e))) (q (w 0x21cc21988211bd9 0x17b42f8862118ee 0x35ec5be8d9c9bdb 0x2042878dec9bdf) (w 0xcd419e8be9161a 0x28b45488997068a 0x37b62f685f11bde 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262470492037476321796196261893),(5,1703885830509216145507382959587332),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(87,1121523314164293729),(91,74961813346618281858244633),(95,1724931989905735712),(110,279803768023161506162335227924),(111,180875367579668),(112,1445708812874547232),(113,2793753),(115,64383048328718116948459667),(132,100067639189659),(136,1382790497486574173689316830798016512346079236),(151,1072110781751615842688633610248),(174,1044961022799618212),(202,17613853160286055090968586459025743899),(203,14130714927699528908848),(239,136903493419072),(240,3350807),(241,136901278507060),(244,14351864145614343290884),(247,30527332484806378459922440),(311,89464348029139843910148101),(314,10773348923201055662084),(325,810742502202318980),(326,1002751380351690879196421210116),(327,1026915284316102788),(328,1026919682362613892),(329,1026919682631049348),(332,161631296610310),(342,819750800968704134),(343,1035923583082487942),(346,36890498926227297430136111252773191822),(355,70730683680981960566825122),(357,1040437078246555688),(368,14794766160564486242338),(380,1711436584655921197),(395,3189390417520020448685580660267959151621275666),(399,2515281252579394438835855339831324),(408,71937838568131166416920721),(424,2271892338242268744948661323317264),(447,968373436358566035),(451,837769598330101906),(474,1711436585461260333),(477,1053947328648847525),(511,1589788262325714952),(528,80273342496835),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(542,1026930671908069381),(543,11953940561512800755716),(544,11953940565911115702276),(547,8560320698775009566884),(553,12950091770787864870978),(554,954875284611965060),(555,1026932878649892996),(556,1026937276964839556),(558,179225630400518),(568,963883583378350214),(569,1035941177416278150),(573,4868332964281059952614886513688712),(574,2292162378420493901112137591865376),(582,10330505461644010881029),(589,15053020595190753755202),(591,923326993851793540),(594,932334193106534532),(597,986377388634980484),(599,119860593524899),(603,1711436584052203597),(613,100066162122847),(617,1080994217999442085),(629,1126004372998119578),(678,981902380739747986),(686,3481969),(691,89464237222577360865640473),(719,1860038329325281306),(759,12986944727088862855199),(782,1261089811427696648),(791,128658297356515),(797,1603406818918072355),(809,113260906021007),(853,279805884676485121273340756000),(858,13429734148748914294828),(859,13429788193594314162220),(860,2515288693821595319438654726225964),(870,1080994217999302828),(871,1135039063399170220),(872,1126024165952250003),(877,1648379043718479918),(882,131957436235982),(883,131957436039342),(884,131407076245678),(889,9150553433992134402073),(920,138555311210682),(927,309517654655852345188548050980),(928,1711436584051941421),(930,1387155418031357977),(954,3481897),(955,10921215611965601529864),(956,14499438098204019703812),(957,279803768797938284000541147144),(958,136903560601684),(959,10330415389651463372805),(960,12433582936723997425730),(961,14942159955973048942596),(962,3318039),(963,15089733908562725355524),(964,5213203265182545509298726564601992),(965,16711598233),(966,11806479192864883712025),(967,62870046267194771252543621),(968,8117288055794293702803),(969,3547445),(970,76473745654672370307825840),(972,3318025),(975,3318029),(976,3350797),(980,3481873),(981,3514641),(982,3547409),(984,1585320401255530525),(985,16711852214),(986,1787945546284154886),(987,19948530537359028045004804),(988,140754468831411),(989,131957435981998),(992,7379454321084650954761),(994,3514649),(995,3547417),(997,3318043),(998,3350811),(999,72845455256526777146785932),(1001,3514653),(1002,3547421),(1003,3383583),(1004,3547423),(1005,3252517),(1008,3252519),(1009,3350823),(1010,11806208974137992675345),(1012,8117553768722198667412),(1013,16711598164),(1015,3547433),(1016,14499618255385133416482),(1017,14352044320389790793794),(1018,14610298719827390726178),(1019,14499618272979467206722),(1020,14905446625006743552034),(1021,15089914065743839068194),(1022,2271892346101135253292025345753104),(1026,68725181423645),(1027,3579091739247865528352),(1030,8539342631232610667954960385384456),(1032,1026918033095172228),(1034,80273342496803),(1040,3547457),(1041,3252549),(1043,3252551),(1045,3252585),(1046,3318087),(1049,3023177),(1050,2433305),(1051,89464237222577360865640456),(1053,14794766178158820032578),(1054,14942340130748496445506),(1055,954849988931477588),(1056,3318097),(1057,3318109),(1058,80273342496875),(1059,2398355985748044578848),(1060,41210692706894101631404963142660522009),(1061,756685010740740136),(1063,869295345208918175),(1064,3023201),(1066,8191196642473344655502),(1068,1026900988382969956),(1071,900800198816596040),(1073,855784546461016217),(1074,954843394345042004),(1079,1337586683192967176),(1080,864771401797632064),(1082,139104932995304),(1083,3449189),(1084,3481957),(1087,1080944183911415920),(1089,307042983687519094362476134449),(1091,2271899778577775274351287710793772),(1094,963859390498128004),(1099,1072110784481986167176779997191),(1100,100065357119620),(1102,126453636186244),(1103,77380144839928221734797471),(1104,684627416702812184),(1105,1008886589873487968),(1106,10921215642751927107592),(1107,4612122919271846371357),(1108,1711436585461653596),(1113,25692182563632427506515976),(1114,810728206269186100),(1123,657604719426961424),(1128,8634116662475879710870),(1148,117657543164036),(1162,4169450589554852831249),(1167,55313964661118766353457176),(1185,711649014467035166),(1198,1387164214124421140),(1206,107598382910851808959569961),(1207,1878056573977665577),(1208,136354073264332),(1235,7268841412844082880644),(1250,176475643224084),(1264,4612194980714644938793),(1276,8855301951524280041616),(1289,815249400431542405),(1291,824258248953725061),(1293,810733703222796349),(1294,10957874945921974403120),(1296,279807093712908618807726342152),(1298,279807093712985176152765308945),(1299,77379886400858107520745617),(1301,589386340809768511102438387829159074406408),(1303,136349240836228),(1359,626473226892776360596723966005),(1360,2892073),(1361,2892057),(1362,29319919527889374464344072),(1363,99517413433477),(1364,104465887043734),(1365,99517144998021),(1366,6383316631413488566420),(1367,279804977834523939713378205728),(1368,37783101282031965672382500),(1369,69823140833611887920095368),(1370,3416421),(1371,1387155418501259289),(1372,3416445),(1373,4612172460518826835997),(1374,11806416158963915948064),(1375,4612172460519766851616),(1376,923346236043640980),(1377,279796513545776008663348224020),(1378,131401304367238),(1379,1071984270166614182),(1380,8523404684932469547160),(1381,3383679),(1382,37783101313563760603562032),(1383,1387141674135953433),(1384,89464347903039054343880729),(1385,8744567407048492089396),(1386,1157564209166024768),(1387,1157562001754161216),(1388,8633945526239057166495),(1389,227799103071321209012989624332),(1390,176475173322772),(1391,89464679944432381115809817),(1392,3449141),(1393,3416405),(1394,2892117),(1395,8560329705973257527465),(1396,8560329705974398525606),(1397,3514721),(1398,963859941059395735),(1399,1445708813008764960),(1400,2629941),(1401,3449173),(1402,382843355278901268),(1403,1535780805421957152),(1404,29319919473864323226796064),(1405,69822771754588833749991559),(1406,3137857),(1407,57429843203460139597349006),(1408,70729281728435107755532450),(1409,124258908332187),(1410,1441256888481480736),(1411,61151627840759837453125275979012767776),(1412,8560329678483520290951),(1413,1153060609002873052),(1414,2150158270771006118241827568320546),(1415,824256599686299783),(1416,12147990675),(1417,14295670931),(1418,7822122132367738052740),(1419,7933005284632488460420),(1420,229253879201812),(1421,900799097895395409),(1422,104465886789779),(1423,9335183033458041913506),(1424,12282405012),(1425,29319919473864323361013792),(1426,3416373),(1427,1153060609002676381),(1428,1153060604975915181),(1429,2793781),(1430,1646745),(1431,1253448),(1432,3837377677627759034388),(1433,8781695141206178586793),(1434,855784546259771542),(1435,117110270763165),(1436,279804976653788186213557207060),(1437,29319845709414273399390228),(1438,3514709),(1439,127554691555464),(1440,140754468700269),(1441,116010759012502),(1442,9335052421375286984858),(1443,864776896871931929),(1444,1040442026653720711),(1445,9224371956933029240979),(1446,1335446),(1447,1153027619291373721),(1448,99136086640974748803276808),(1449,562996686692261908),(1450,3121461),(1451,209460992057364),(1452,563000534983155732),(1453,138555176951932),(1454,981897982156210240),(1455,4612100382582011887636),(1456,1711436584387575837),(1457,3449113),(1458,136905372786913),(1459,15348200035464847687728),(1460,62870636653085369849487502),(1461,140754468700339),(1462,7707952025831872387701378308898876),(1463,1387164214594281513),(1464,1715930838636208164),(1465,106114617499808),(1466,13134550210372348321833),(1467,105565935476894),(1468,229252201357332),(1469,186930197864468),(1470,3121473),(1471,4612100385331395133472),(1472,2048751176628414298903363234988040),(1473,12282404997),(1474,2629929),(1475,756683907134595081),(1476,1121523316177813670),(1477,1017933926738911410),(1478,1139534965237235890),(1479,5829855727766254919704),(1480,1139531116677685405),(1481,1441205211434975263),(1482,3449161),(1483,13023869734385554587656),(1484,13023869734385554604040),(1485,257520848090832965900962103304),(1486,9335097462319832735940),(1487,5608458756888971116553),(1488,32156158269903500675845639862292422335080144560153),(1489,11419163613188379689935629776353675937587967287321),(1490,2629913),(1491,100617461932179),(1492,623994323983129723818510745796),(1493,76171182140357687318487176),(1494,963857191877664901),(1495,3449129),(1496,30527775292244086824968224),(1497,1481701871268839432),(1498,89464348029142593159110694),(1499,4612172460519766851664),(1500,229256563753020),(1501,194072191664188),(1502,4612122918174146920480),(1503,5111761502069798697521240633606277),(1504,2150183033198643116711202311913476),(1505,100617461989524),(1506,8117288054694178070661),(1507,1531279404348022804),(1508,9335097462319832735908),(1509,29319845686869884097691656),(1510,1891547581784653856),(1511,99136086627470547662479430),(1512,8191210140077483212833),(1513,229254349103172),(1514,89464680070542517336350758),(1515,1445673074249875476),(1516,1117010917370028164),(1517,532369531816794499237045960839),(1518,1126024165750956215),(1519,8633900483645847994530),(1520,100617461932165),(1521,1531277205324603421),(1522,9335097462319832473764),(1523,900799093062967305),(1524,1520396470058429654153707867634273538301276240386571108368),(1525,563000536661000252),(1526,13134536684180303421481),(1527,1715926989540073545),(1528,77380144839928223144100000),(1529,8412616123095850721344),(1530,1535780805556273184),(1531,114857251103392190334156897),(1532,1026923531525750933),(1533,2398355985748044546068),(1534,12987016787981905764384),(1535,4612122919274463854624),(1536,176480005750844),(1537,3514697),(1538,2695465),(1539,1080981571735658577),(1540,139104932921537),(1541,1153045212618424477),(1542,1950076232515354632),(1543,1153027619291390109),(1544,1261090910939324424),(1545,12987016787982039646225),(1546,19647332181193240051105812),(1547,1531279404817883209),(1548,810733700538114069),(1549,14610298737421724516418),(1550,3121493),(1551,574473397570256365454703108116),(1552,209463139803156),(1553,2109568691251538281200733216997384),(1554,14647012050793696116740),(1555,227806659853984634505198206984),(1556,169335864131637),(1557,963886881912848481),(1558,140750441799847),(1559,1026932878649893029),(1560,66496749943567612698148892),(1561,109413689344135),(1562,99135643779503741924089881),(1563,180875837481028),(1564,75566055071195379098968221),(1565,1116993325049766022),(1566,67102393593621030745907350),(1567,8855464086055177527368),(1568,117658348167263),(1569,37782916774054981492047897),(1570,229254349103124),(1571,9445786914165840142481),(1572,8117409653534122811532),(1573,8412616116498780954676),(1574,563000535318700052),(1575,4612100396326712680473),(1576,13171443683126738976776),(1577,8117346605888185802900),(1578,1026930678417760325),(1579,1711436584052170821),(1580,106389641527147772022104089),(1581,7379454319985005109257),(1582,12282405028),(1583,99136086609449551411879961),(1584,163281033789460),(1585,1071984270167023782),(1586,579425762190514891342952587414),(1587,129204898652212),(1588,563009333223923732),(1589,1531274456545533977),(1590,125906363785389),(1591,2765620473709805176167508968796449710997127313),(1592,1337624618223345684),(1593,12101519016052501323801),(1594,118209782243481),(1595,257520848017045989605989679112),(1596,8560320698775009263749),(1597,3394583733124747935764),(1598,475423382946137693177195593753),(1599,99136086640987943144570948),(1600,1040441476293132328),(1601,8855464037675323433001),(1602,1071983720075149383),(1603,1261083214357930004),(1604,29319587432472643843104788),(1605,2531609),(1606,2924873),(1607,1040455766186188839),(1608,154487558414356),(1609,1387155418031349785),(1610,633896029395843134206034288785),(1611,229251731456020),(1612,154484940767252),(1613,1445673074249875464),(1614,3481929),(1615,7379400237759766667285),(1616,2924841),(1617,7379454324941129851014),(1618,1062977070778040389),(1619,136353871994952),(1620,10330505466592283009046),(1621,99517748912261),(1622,1040435979809603759),(1623,5192923326925279062997258722361504),(1624,9224227823600260079773),(1625,12147826821),(1626,1153060609606951141),(1627,8560329705971109666951),(1628,68916889100670197430460564),(1629,8560320698771720708229),(1630,187475122028636),(1631,15235195044),(1632,99136086640974748669059080),(1633,8449626707038779580580),(1634,99135754491495030840434705),(1635,1040432131183132807),(1636,67102393539577835217404049),(1637,62871559003799854343397511),(1638,1031423832416747653),(1639,1076464776828567727),(1640,100617462079638),(1641,70729023460509475828678806),(1642,626473528607483721824894992534),(1643,13614165544744260255752),(1644,1080943079768596521),(1645,8191178623676855869590),(1646,72846082459336082153635976),(1647,8855301943827497287845),(1648,6494006103054195196039),(1649,1126024163603161235),(1650,39556125372013746332841178459685377573892024115208),(1651,954848893111279751),(1652,855784546460950663),(1653,1153060609606426797),(1654,1117023564639813798),(1655,1071984270167023814),(1656,8855301925678172479529),(1657,1135007172125007933),(1658,1135033560404074557),(1659,9298059818841827450941),(1660,1130533264211607716),(1661,500950148459321648334447408832095006826521),(1662,9298185943824139460677),(1663,125355601207437),(1664,1878060425221546020),(1665,12544200348022021005337),(1666,99136086640987943144554504),(1667,446492340707052825574048094995086957682713),(1668,29319587432472643843104793),(1669,446485693999057480070389805960482951233561),(1670,1265562078530797588),(1671,27808430103891370167140360),(1672,29319587378409656903999496),(1673,1117015317564457119),(1674,3394583733124747919368),(1675,77380587561800835177758882),(1676,9445872501804106162344),(1677,136353871896660),(1678,125356876406952),(1679,8633945523490613641361),(1680,123314603042287727034376258),(1681,1117018059497611305),(1682,139104060407987),(1683,42041703709569996394174902972007481489),(1684,10330320812410021150725),(1685,1069614349934332331267163815968),(1686,11806425149670160670752),(1687,1657386792460812336),(1688,1333122667527872547),(1689,812120101569144593535388164121),(1690,23112760229457316982875490256116513680002155487241),(1691,3023129),(1692,7932901679850289528979),(1693,1116998822943662096),(1694,869296994879152144),(1695,579424854278534463818244046993),(1696,62871559003799854209179781),(1697,186931808477204),(1698,71946574852927107120253032021079826440),(1699,1117010915759415428),(1700,869294794445389840),(1701,1117010917370273943),(1702,53199119357155448965939336),(1703,869295345343127702),(1704,968380035039117471),(1705,968380035039142047),(1706,1117010918041362462),(1707,1333122667058061320),(1708,1878056576125411405),(1709,1531277205727518788),(1710,435807185773826451725500874887),(1711,1585320401255964704),(1712,140754467790941),(1713,7933000777735600668702),(1714,10330559504839942021139),(1715,194069977014292),(1716,3579091739247865233428),(1717,633901773379505429681166090260),(1718,13577880060690558484528),(1719,626466576583179770894126129297),(1720,107606942758592346866753603),(1721,8412683671047913635904),(1722,12987016787981905797152),(1723,10330361346456337719303),(1724,7932964743439010234398),(1725,1711436584052072507),(1726,12987070831176964505632),(1727,13134644787616005365837),(1728,564567156767271527890820505745),(1729,10330559509787811454981),(1730,5030552625516973393545700236738705),(1731,633901773084789919000751833247),(1732,1531274456545304595),(1733,1116998822607462495),(1734,89464347903035205851840537),(1735,65304004531043492653962202546790531076),(1736,9445872497403442266260),(1737,8781695141208057897161),(1738,990910129817288852),(1739,131654728310941381071700067406979268288593133807826672279842045956),(1740,1078515534323231793739366952197974165820154952153494729380382271127556),(1741,99135754491495030974652441),(1742,1441220604597854240),(1743,1703885830509216145508482672541700),(1744,108312969494662),(1745,10330505466592283009044),(1746,4612100385331193577503),(1747,1585320401322639391),(1748,8634103167071704154212),(1749,990910129816895557),(1750,27040902536520921145841920936957273349279398821892),(1751,10367538570177045364744),(1752,257506036793989633953746812936),(1753,990910129816248341),(1754,65893578449967793822720146),(1755,8117535783463230546077),(1756,27040902536523746120451000279201366784287172665352),(1757,7932955736241568268447),(1758,11806208967541325561887),(1759,1603340298196131908),(1760,70730572978000619885625506),(1761,8892371093253319286929),(1762,579421832443704368047410167940),(1763,1837530228068040750),(1764,32039854985043497991028742),(1765,1393940870750352041390638252023289298980954137),(1766,1589788262325731336),(1767,263407354616372454727709237848291930013268755242598404),(1768,122105418783587037975224354),(1769,29231426687487645499666667369234748288310870032416),(1770,8892375605650314944687),(1771,119861130412236),(1772,1153027619761291439),(1773,1153027619761291423),(1774,257520848090832965900827885576),(1775,115465919294313882123223086),(1776,110628555808888731564752942),(1777,614081131044552415654418989201),(1778,5030569958794066004983773515718801),(1779,5030569958794066004983773381402654),(1780,17728055716666416049046509193601254104473557721245281467744281),(1781,46524318575695491746761247664333963268),(1782,185595272223929401640351682874494532157162051929899033),(1783,563000535318749216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687977,get4 s2687977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c62068b850585 0xf4c58683e7052e 0x454091873b184a 0x1ec6a28d151162) (w 0xa5e6f78c1b0ffa 0x10341e983e717d1 0x14546ac8819081e 0x15dc3108a55052e)) (q (w 0x2a444cb8a431bd2 0x17c42f58a99145a 0x27d42fa8ded0bda 0x28ac6d6429794ca) (w 0x10e421a87c70fde 0x2043108c7710e6 0x36b6406881a97d3 0x36b46e9cdd3081d))) (q (q (w 0xa5c0408be90a1e 0x17c42f685f51bda 0x28b454889970712 0x37bc4fa837b14ca) (w 0x14dc6cd8a42852f 0x1b6c38984df09ca 0x1fec3aa888f0da6 0xd1419a840511ca)) (q (w 0x2a6454889970666 0x50c0e4440587a6 0x3b406081f9145e 0x14dc11a8d13015a) (w 0x1ec52188e51bd2 0x33941bf806b0102 0x101420683e912ae 0x2e5449987370d4a)))) (q (q (q (w 0xf4c4108ab91596 0x21a4433886b07aa 0xa5c30d8bff10e6 0x27d4424876f1bde) (w 0x2dc54c8a650c1e 0x7e65068a7f0e66 0x125214bc5b91a35 0x28bc29684451966)) (q (w 0x196c36e82ab12e2 0x1c7c2a485470cae 0x17d44ab81750ae6 0x2392202c4630bd6) (w 0xccc1a287170a6e 0x344c26681d28db7 0x29c6378235092a 0x1ec0a188e50a6e))) (q (q (w 0xaac15d8a2f00d6 0xdfc1d78295054e 0xf7c1f4895702ea 0x18d449986db081a) (w 0x1dbc39b83d50d4a 0x20843f78ab90e76 0x101430d887310d2 0x1ccc30789f506f6)) (q (w 0x2a242318661141a 0x29fc3338a43052e 0x2dc54c8a6503f2 0x1016410840883f3) (w 0x2c3441c83e30786 0x24cc22d85bf090e 0x265c2a08d810ae6 0x1b6e2d68a2d1522))))) (q (q (q (q (w 0x2b8c2ac810f1971 0x34cc4998831046a 0x1b6c52a85bb086a 0xd1419a833d11ca) (w 0x29fc3338a0d0562 0x1b6e2d68a430102 0x116c52a85410ae5 0x4bc41c84871a66)) (q (w 0x29fc33386110db6 0x17c42f58a430102 0x1b6e2fa89570bda 0x2a22389cb990c41) (w 0x176c2e7897108d2 0x1214087842f1b2a 0x206c5b18b95030e 0x35bc49983c30812))) (q (q (w 0x1c4c2878b0d07c6 0x265c2a0857308b6 0x29fc3338a2d1522 0x239419e83350102) (w 0xf443fc4849868a 0x103420783e307ce 0xb0c0278dce87a3 0x2d8c5d78185030e)) (q (w 0x10e449983d11036 0x239441e84851ade 0x1464287883910e6 0x15cc5f4812f08b6) (w 0x165c2a785411092 0x17d44ab81750db6 0x5f42f585f10bda 0x2a444cb83890c1e)))) (q (q (q (w 0x7e454e8a0d145a 0x290c0408a7f0cce 0x102236dca6513ea 0xf8c2e483c31bc2) (w 0x1fcc586888b10b6 0xa5416043c38fee 0x2ddc3f783af1093 0x104242828f1072)) (q (w 0x36dc1ce842f04ca 0x16cc4998d6f028e 0x2e6c25a85050786 0x265c158857308b6) (w 0x199c54e8a2d1522 0xcd42d6837b14fe 0x28341a288e5067a 0xc7a447c5410a9e))) (q (q (w 0x79420481b50762 0x2d8c1f487d71036 0x5d40c289570f7a 0x6d6548899702aa) (w 0x10bc3e3861d1b29 0xec630f8ddd10e6 0x18341ce849d185d 0x24cc6b781471b6e)) (q (w 0x14141e185990b66 0x153c44783b1096a 0x28b454889970c1e 0xdec53f8667153a) (w 0x6d41a288e50b5a 0x290c0408335067a 0x4420dac389141a 0x1f1c44b81871b06)))))) (q (q (q (q (q (w 0xf0c43e86388787 0x10d46ee85051106 0x6d452a85b70b5e 0x199c5168a91132e) (w 0xdec521808114fe 0xb0c0278110836b 0x2ebc0c2818704de 0x17241e8881b16c6)) (q (w 0x199c3f9883d10b6 0xfa45e6426f8102 0x24cc6b78957101a 0x265c2a7826f0b66) (w 0x199c54e8a2d1522 0x18fa137c08114fe 0xf8c1ee82690606 0x203440d840d081e))) (q (q (w 0x16bc21a87f3101e 0x23941378a550b76 0x187c25a85190a0a 0x6d4097887310fa) (w 0x199c5168a910712 0xdec521808114fe 0x139c05e41b5941a 0x1443bc8d990f46)) (q (w 0x199c63b87130872 0x61c07c87d91042 0x186c43987c7030a 0xf8c6ef426f8102) (w 0xf763fb8b0d1116 0x33fc0e881930b3d 0x1eda0c9c5df073a 0x28b44cb83e9112e)))) (q (q (q (w 0x3e44fa837b0cce 0x2043e38185030e 0x10240d8859e89cf 0x61c410811b09ce) (w 0x29520d8c0810f8e 0x6c44998193182e 0x9bc282850f07ba 0xd1419a833d021e)) (q (w 0x4bc5718acb030e 0x21cc43488670f8e 0xdec36d81b50c36 0x2a444cb82b113ea) (w 0x283405b8a65145a 0x29fc33381f9153a 0xbca097ca430102 0xda41ae8c6f07f6))) (q (q (w 0x266429b82351b0a 0x1405241939526 0x36c06c83e70602 0x206c3d3840d081e) (w 0xe740278776800b 0x61c6c1810f0222 0x36e5b18baf030a 0x239403d8345000a)) (q (w 0x24cc3cd837f0326 0x18442db85bb0fe6 0xdec5168a91132e 0x5d42f685f10bd6) (w 0x17d44ab857714aa 0x5d41bf8192800b 0x3ec25c81bc8327 0x60431087b70ffa))))) (q (q (q (q (w 0x2b8c3e387d510d2 0x24cc08f855710ae 0x1bc03d88e50326 0x28b4548899700ee) (w 0x27d423a8a9914ca 0xd1406c41b192ae 0x24cc026819311ca 0x360c6c4811f0f6e)) (q (w 0x1eb45718185030e 0x188443988690f8e 0x27d45328a2d132e 0x344449941b592ae) (w 0x23943fe81930876 0x11d454c8a2d1522 0x1f14026818484df 0xb1418087ed01aa))) (q (q (w 0xf8c1f38265063e 0x1034207839d184a 0x1e9c08781150246 0xe244068d151036) (w 0x178426b44b9868a 0x28bc36084450166 0x196c36e82ab12e2 0x118c2b9871f0cae)) (q (w 0x2e4425c86611512 0x2a444cb893306fe 0x29540ba837b145a 0x61a25cca9d0aee) (w 0x47c1e884e7974a 0x145460d883d0972 0x6d4281826f068a 0x15dc52a80050362)))) (q (q (q (w 0x17c42f685f512ae 0x28b454889970bd6 0x164fa8a9914ca 0x35946cb84e90ea9) (w 0x1f643e3882107d2 0xcd44338acb10e6 0x265c1998de7067a 0x6c64998a2d1522)) (q (w 0xd740dacb1f0e9d 0x344c69a86c104df 0x64c5c8823505ea 0xf8c1f38957063e) (w 0x103420783df07d2 0xe2443988210362 0x2a4c54889971332 0x14dc03b857714aa))) (q (q (w 0x2a74499807b11ca 0x20843ec8d9687a3 0x1dc6b28755117a 0x12e61f4833d066a) (w 0x1ef4274cacb0ea9 0xccc6f383e90972 0x23945168a91132e 0x2bf43aa44b980f6)) (q (w 0xda4137461d881a 0x8d46898d350d82 0xfa44ab81931722 0x2394549899907be) (w 0x12e430e426f80f6 0xf4430f84df09c2 0x9bc03d88e50a6e 0x15dc52a85bb1266))))))) (q (q (q (q (q (q (w 0xf7225cca9d0b5a 0x2b2c2068335067a 0x187c43988671042 0x24cc13784b90ffa) (w 0x16b42d785b70b76 0x2a645168a91132e 0x15dc52a8475153a 0x174c4b844b980f6)) (q (w 0x13641e886db8bc2 0x255a1e8c933153a 0x3d405e82351b2e 0x2a441998335067a) (w 0x28b461287a511ca 0x344c0c94777932e 0xfa413789570bc2 0xf4467f8777081a))) (q (q (w 0x45408f8933073a 0x1f1c3ec8d69021e 0x12e430d88731042 0x1bc03d88e50a6e) (w 0xdec54e806b00ee 0x7e41588a99000a 0x15dc52a80b7141a 0x29fc532812f13ea)) (q (w 0x6c43e38d828327 0x6c61a288e510e6 0x1f646c18d651b2d 0x1d5445e88210f8e) (w 0x13846f2895707d2 0x14dc0d8861f09be 0xd1419a833d11ca 0x28b454889970666)))) (q (q (q (w 0x9a415d41b19266 0x5541d7831f052a 0x6141ef83e307ce 0x1f1c3f7840d081e) (w 0x1c240da426f9042 0x37941b4835d1a2e 0x187447283e912ae 0x187c28184df0a1a)) (q (w 0x24cc0d8826f10e6 0x26641c485ad0b76 0x2a745498a91132e 0xc7e2bb8a5506f6) (w 0x61c08f81b104dd 0xc7c30d88730f8e 0xdec54889970712 0xf720d8c57714aa))) (q (q (w 0xcd419e87fd017e 0x13406a431f868a 0x360c20781110602 0x1f1440e8185030e) (w 0xaec3f687750f56 0xebc3fd829504d2 0x126c1ef83e307ce 0x4460ba895681ab)) (q (w 0x206c20683e901aa 0x21cc30f87fd01b6 0x16dc2dd831f04de 0x2a444cb83890b5e) (w 0x2f206ac37b145a 0x35dc6c78d970f46 0x239429b8de512ae 0xccc1a28335067a))))) (q (q (q (q (w 0x362408f893304de 0x1f6457181871b06 0x21cc43488210f8e 0x64c0d880d50c36) (w 0xdec002857714aa 0x2a444cb838913ea 0x2a640fc8a7f145a 0x11d45068a65016e)) (q (w 0x1f1c0c24005825e 0x1f0c64e848881ab 0x4be234865e81b7 0x120c9cca10581) (w 0x99442441b19b16 0x352c1d541f98756 0x1f0c3ba82c1052a 0x31740878265030e))) (q (q (w 0x27d4137c37b1642 0x29fc52186670102 0x12c44b8430194ca 0x2a7414b8806863f) (w 0x1041cf43d18ebe 0x1c5c2678459007e 0x118c24a842f07a2 0x15dc5448a550cf2)) (q (w 0x239429b837100d6 0x295225cca9900f6 0x1cdc319857707a2 0xa5c30d88691572) (w 0x154a1e8c75f153a 0x2b8c55c87370c66 0xa5e14b861b10d2 0x21ac28185ad0c31)))) (q (q (q (w 0x1b0c5b187170ea2 0xf4147818706ce 0x2a745908c5d021e 0x9bc33083d1052e) (w 0x27d42bb8a550972 0x299454c8a7f0562 0x6c41808005016e 0x16ec08f8d68800b)) (q (w 0x148c2968970816f 0x9be05380f08363 0x1653286f30009 0x17d414bcdcb1745) (w 0x1c142f384d68603 0xfc00980a90d4a 0x10ac63486570286 0x15cc38f85490a8e))) (q (q (w 0x43c05782ab05e6 0x334459083ab07f6 0x1f040ba8dc31552 0x28cc52285b90602) (w 0x19dc39485790eae 0x25cc5f382b10c1e 0x284451f8975147a 0xc021e8c37b0102)) (q (w 0x2045088a3d12e6 0xc2c0878d6a8973 0x31745c18399051e 0x14b62fa84e186f6) (w 0x1f0425c8a450eae 0x12e604089fb0562 0x52c11a80ab17b5 0xbcc00a800d06d2)))))) (q (q (q (q (q (w 0x2c841d583fb055e 0x12e40ba8aa919a2 0x5f41e885791466 0x25d44fd8be70562) (w 0xf461bd8081147e 0x2aa46688b771b81 0x28fc1e889750ada 0x316a25cc0810562)) (q (w 0xda42dd80eb0156 0x7f408782f31ad2 0x334459083fb03e2 0x28cc25c81751552) (w 0xac41e885eb0af2 0x28fc4ba8be700d6 0x1cb43a541fd8102 0x12e6358873687a3))) (q (q (w 0x20400281fd13c5 0x29143ab84e083fb 0x27ec4a285f50602 0x28cc5088a3d12e6) (w 0x217a2f3c2b10af2 0x1d5c1558cf706fe 0xb0433087291476 0x102462e8b8304ca)) (q (w 0x1f0c5b187751036 0xf7c0878295030e 0x5d45548b210756 0x27ec4f185e706f6) (w 0x18ce2bc883e8bcf 0x18445e1810f1a1d 0x32741608d3304ca 0xa540c287c30eea)))) (q (q (q (w 0xdec55483a702aa 0x2062379c4350cce 0x43c1cc470997a6 0x2f841478c5c8eef) (w 0x1e8c2fa89108f47 0x10d468886f316ee 0x2192319c2b10c66 0x1bce0bb816f1706)) (q (w 0x33445908bf90801 0x15e437987a79552 0xf72406c2b10f57 0x186c19a833d0b5e) (w 0x36fc6ab82c318e6 0x2b2c3ba8c9d10d6 0x1ef43e18b63156a 0x55414a81850f7e))) (q (q (w 0x14141bd8aa9074e 0x199c21a8ddd0a1e 0x31745c1828e901f 0x203c424cb77107f) (w 0x18cc40686eb0562 0x1d5c1808a808c67 0x203650f898314f2 0x29da441c4e70819)) (q (w 0x292c40687290cee 0x18ce319894d0af2 0xb04406c26518b9 0x43c0c387c30eea) (w 0x292c333888b9642 0x223e1bd83ab052a 0x2bf60c388350581 0x222e1d582951115))))) (q (q (q (q (w 0x2e663338b1f86f6 0x15242b94ba382ea 0x29dc15580af10b2 0x5d41d58ba31706) (w 0x1212319c37b0c66 0x20a4435845d172a 0x35dc6c18d8f1742 0x1b4c19987949747)) (q (w 0x2b2c40d8755081a 0x19dc5d187bd16c6 0x377428785050a06 0x360c61247958bea) (w 0x27b25d1cd771aca 0xc044fb87958f2a 0x15e44f28c5507d2 0x27bc4ef8963127e))) (q (q (w 0x179c31989eb0cce 0x1212180c00503fa 0x1acc39f4bdb885e 0x219a39fc26907a6) (w 0x17b46af81990b3e 0x143c3fc8b0d0f96 0x31dc39f81150a0a 0x344433385b91a1e)) (q (w 0x20e42db83c28333 0x1cfe3338d3318ee 0x1f2e6a288570aa5 0x21f435282690c7d) (w 0x16bc1e18751161a 0x225c6f542698b5a 0x45409188730f8e 0x9a61348d0f0c36)))) (q (q (q (w 0x37bc0cc83350f95 0x1d5c4fb81998b72 0x199c4f789df12c6 0x66633381988f97) (w 0x199c6ee85f10e7d 0xb6c45e83dc8e7f 0x184428282690786 0x1b0c17983110e7e)) (q (w 0x1d343a8871d0e5a 0x1bac2d685af0b6e 0x370c4f642698cce 0x29c0e985e10026) (w 0x2e444f880451132 0x38c2a943c3846a 0xf0c3db80e3830a 0x4540918519119a))) (q (q (w 0x9a46878c77021e 0xdfc3e5819913ee 0x279462a8d111236 0x199c18081d50af2) (w 0x27c44b289df13de 0x179c31989eb12c6 0x2f0a180c00503fa 0x1f0c0a18775114a)) (q (w 0x5bc14a818510e2 0x2aa41d3815502ee 0x17d45ff463386f6 0x24745bb87a28e7f) (w 0x5d444548719a22 0x344448e863310e2 0x15e41bd89fd17e6 0xc0450189dd0cce)))))))) (q (q (q (q (q (q (q (w 0x140fe85e70562 0x1eac0ba888e8603 0x1e9a3d5c2b10af2 0xf722b6c2b10ada) (w 0x357c26f83350a1e 0x21ac3aa840d0c3e 0x1ef45b18acb1036 0xbcc08782f5030e)) (q (w 0x29e44c18a1f1642 0xf7c1fd8b9914f6 0x5d45548b4d19a2 0x1eac2f586eb0ada) (w 0x343c2d681ce8adb 0x2d74179810f016a 0xfec0f881fb1642 0x21c4303860907fa))) (q (q (w 0x199c688891d0c66 0x280c4b48a0917e6 0x179c15887ab0ada 0x7ee00c8da083e3) (w 0x1e522b6c01308ad 0x17ac14b89f707d2 0x199c4f789df12c6 0xf0c3db80d4852f)) (q (w 0x43c08a812310e6 0x27dc1348d0f0c36 0x146446687cb0332 0xa5c49f837f1bba) (w 0x279462a8d111236 0x277c4f786670af2 0x27744b189f112ca 0xc042f581f113d6)))) (q (q (q (w 0x3560fe80050bce 0x6662e083d516fd 0x20f20f8cc010811 0x306a0fec5f10bda) (w 0x219a134c5f10bda 0x203415e429789d2 0xa54206881b175e 0x5d455483ab07be)) (q (w 0xaf61bd83470cca 0x207c5b18aeb1741 0x187420686d51036 0xaf43e085f507d2) (w 0xd1c2bc8a330d56 0x28f450889e30cca 0x28e44fd8a4112e6 0x28ca15ec2b10102))) (q (q (w 0x19a464143018af2 0xb0c41a81848787 0xe9c554829502aa 0xa541d545e786f6) (w 0xf7c37986339be2 0x27941a3837b0bce 0xc041e1857914a6 0x2d8c60883aa8de7)) (q (w 0x10346f8881b052a 0xdec2f3c5e707be 0x29044f183470cca 0x2ad46b847959472) (w 0x20e44188d4515c6 0x5d458f47ab9a66 0x1f061e189f312aa 0xdec0ba8d2b0c65))))) (q (q (q (q (w 0x287c4f5894d1a8a 0x1f041a385170f56 0x2ddc40746338786 0x10d468889310f46) (w 0x7541588a7d13e6 0x145c59147a38bea 0x17d41f487a3068e 0xaf437987950c66)) (q (w 0x61a319c00501aa 0x34cc41c87c70eee 0x145c1bd857913fa 0x282c4fd89dd0cce) (w 0x1415e86331406 0x10bc6ee40d581aa 0x18ce28b8ddc857b 0x2ebc5ca855d19f5))) (q (q (w 0x3772379c81b103a 0x16e430d4777886a 0x1ca433b8a3a8f2b 0x1e8e00280d50eca) (w 0x1ca433b85791499 0x2c643df47c18eca 0x2c8408787cb830e 0x20d60408435101f)) (q (w 0xd6e1b3835b05e5 0x35242fa85191bb9 0xd6c607841f127e 0x27c44b2891b1a3a) (w 0x1ca433082b1106a 0x1d9404084351a22 0x1ca433b87c114ee 0x9741cb47c18eca)))) (q (q (q (w 0x1f043d1483584c2 0x15ca3d1c00501aa 0x1214391815508b6 0x1efc4188399030a) (w 0x10d46878bd3021e 0x186c2fa8d628f83 0x16e439b88af15d6 0x21c65198a45187e)) (q (w 0x222e0c38aa30c3d 0x251c447c10f0bea 0x196a44bcd531642 0x11bc67085730e3e) (w 0x2a9c055886502e6 0x29444bc837f15b2 0x225c4f248a58492 0x225e52985170102))) (q (q (w 0x1f0440785b913ed 0x223c590480f886a 0x27ac6b9894d0a2e 0x204201880f14fa) (w 0x225c407c8710786 0x143ad857910e2 0x278a447c7a301aa 0x15e45198d630a5a)) (q (w 0x2c7e2fa80b68a5b 0x15e4158852d10e1 0x142bc88968a5b 0x15cc3918398912f) (w 0x6140c38155021e 0x188422d88730f8e 0x1f0453e85170e26 0xac44078d190b5a)))))) (q (q (q (q (q (w 0x198429688970102 0x35444785790e52 0x201a3e0c7a3000a 0x294c54d84350b72) (w 0x1440dc800a900f 0x61c5b68bb701f2 0x1f1c55c86a7030a 0x21cc434897714ae)) (q (w 0x2e6c21184350872 0x201c28b8ddd0c3e 0x2e3ad84030712 0x61c0878b2113d5) (w 0x145c30f88730f8e 0xf0c00580f994fa 0x1d6c2bc88710102 0x10d4319400b8bd6))) (q (q (w 0x1d2a07cc0f9100e 0xe641cf871d09a6 0x21cc3e38187021e 0x3e468c85ad0c36) (w 0x14b43308081112e 0x17ac00585790e52 0xac406a87a30f82 0x2e5c30b400b800a)) (q (w 0x3e661b848881ab 0x43c62e82651701 0x5d41d58b21052a 0x25044ee81b986f6) (w 0x16e40408217045e 0x134e1178757141e 0x1562296c5b917a5 0x2f4c2d68d27021e)))) (q (q (q (w 0x20c4571852d141e 0x134c50585170912 0x2042bc89fd17e6 0x280c4fd88cf0cce) (w 0x8bc10582b1168e 0x52400f44d3845a 0x85c6b14633828e 0x251c6a989e48f47)) (q (w 0x2ae45fb47c1842e 0x341c4ac88311aa6 0xf0c3e085b91536 0x1d6c10b85790f46) (w 0x1400584d30eca 0x293439388a48f83 0x251c46a8d3f082a 0x27ca403c83514a2))) (q (q (w 0x34cc28b89551aa6 0x85c21a8bd31062 0x203c6b9894c901f 0xf0c3e0880710e3) (w 0x8b42bc822f0f46 0x1d94158820b042e 0x201e002800b09a6 0x342c21a852d1061)) (q (w 0x248c4988929126a 0x145c3538bb6911f 0x21c45298a4b14ae 0x223c3e088070bd6) (w 0x1d6c2bc87a30786 0x1415884d30eca 0x2c10b822f0446 0x16e468c8a0e89a7))))) (q (q (q (q (w 0x280c15881b90b5a 0x25044fe808113ba 0x15e410b822f13f6 0x251462388d28373) (w 0x23523d1c975147e 0x25e45288947188e 0x230c1b8841e8f83 0x227c1b888e0900f)) (q (w 0x82c4038835083e 0x203a403c22d042e 0x253465789590b72 0x82c10b82b112a6) (w 0x107c68e8d3c901f 0x201c41a880f1aa6 0x1ca433087a30f82 0x8b426985790372))) (q (q (w 0xac4005820b042e 0x11946e2400b800a 0x2df420741b988be 0x134e09c863288cb) (w 0x196c32b832b0559 0x18ce5b18bcc855b 0x18ba3d1cae50aa9 0x17d430e462f8d42)) (q (w 0x32ac1cc47c187d2 0x142c1800a900f 0x203e05681d28017 0x21c61ae80c501e1) (w 0x30420a3c1470731 0xf7c4588aa90f8e 0xf542e081990e76 0x51c4924199845e)))) (q (q (q (w 0x5f41bd85950332 0x28d404089ff0c1e 0x51e00589e70016 0x140a3887514cd) (w 0x19dc52e41478016 0x2c00281470333 0x1fbc5158db8828f 0xfa469587ab0f8e)) (q (w 0x145c1a386f3081a 0x204333814714c6 0x28644bd8389146a 0x2c4ff822f14b6) (w 0x18846bf87fc828f 0x214c571887910d2 0x35a42f885ed0aae 0x1bac2dc8b21021e))) (q (q (w 0x1ca42c58771148e 0x8bc52f8a190c1e 0x51c4f38a6708ea 0x1ec0028a5b13fe) (w 0x19f452e46f38016 0x140a386f30f57 0x12e46e946f38016 0x215c57988211156)) (q (w 0x35a42f885ed0aae 0x16e46f78b21021e 0x1bcc15c858b148e 0x8bc52f8a1912f6) (w 0x296c4ff814713ce 0x12e60058a67000a 0x16e4590810f1a29 0x12e43be89e7045e))))))) (q (q (q (q (q (q (w 0x2c0a389ff14ce 0x18c47c44b9800a 0x1e9c5bb80fd074e 0x30407546f386f6) (w 0x2e9c11a88f90efb 0x35a46128268911f 0x24940a585bb01ee 0x33fc08786f3111e)) (q (w 0x31741cc86ab060a 0x19941a3883f1706 0x162c3ab8a4714c6 0x25ec158817d0e52) (w 0x8bc52d8a5f1432 0x279c1bd814713fe 0x1dc03584b9000a 0x2c03d88d700de))) (q (q (w 0x143d581468d57 0xd1c2f341478016 0x1aac3ab8a630cca 0x296c25c81470e52) (w 0x279c1bd89ff045e 0x120a3c0050016 0x51c3b281990e52 0x24920ccc00b000a)) (q (w 0x165428b8b371576 0x308225cc60f146a 0x16e45908737021e 0x5f425c858b148e) (w 0x34fc42744b98d4e 0x85c116894911ae 0x12e44be8a610416 0x296c0cc8a630562)))) (q (q (q (w 0x666002800b028e 0x15842fa84e1148d 0x2c8468c820b1292 0x299c3ad8caf1b0e) (w 0x25f453082b10332 0x160058005028e 0x2ac20a3c4f10dcd 0x20bc22e41998b72)) (q (w 0x2c00289e68973 0x1204271861e800b 0xce46de400b8a0a 0x1586267845689c3) (w 0x179e079803101e1 0x187a355c341081d 0xf3c39c46f38be6 0x13d42b884708f57))) (q (q (w 0x146430f44f580ca 0x10041d44571845a 0x223e1bd872d19a2 0x156a44bc6bb0e91) (w 0x156e31c887b167a 0xe4a452c059196d 0x17d445343938f26 0xcac32a82ae914f)) (q (w 0x1d7c5f8494180ce 0x4a42dd8d6892a7 0x2ac605783aa9457 0x2aee37e88510c41) (w 0x10fa591c4351675 0x1d3a21fc1e9104a 0xc1c3a748258d92 0x2d361b28414966f))))) (q (q (q (q (w 0x2db635f82850c91 0x19625c0c6770e51 0x218a5cbc657015e 0x18b4324486387fa) (w 0x2e8634187289733 0x2f3609d808f0321 0x2fa6338862d0c8d 0xcb46674bf38d4a)) (q (w 0x2fe609a884a97ef 0x2aa2600c2ab1711 0x2e82608c37b19d2 0x10d46814c218eae) (w 0x18e03182ae985f 0x30de338862d172d 0x107a61fc6710e51 0x105262ac2491a3e))) (q (q (w 0x330262dc23f1a3e 0xc2c6694c6f80fa 0x31743a687510e5a 0x31741f883ba9907) (w 0x32be1298a269957 0x2fe265bc4350aa9 0x1d042074bf98286 0x18b4392474187a6)) (q (w 0x334e1e789e0999f 0x602672c2231a21 0x88c2dd8ce99a1a 0x4740c04cfb823e) (w 0x47c2dd85549a07 0x342e10d8c129a0f 0x34463ae85390c55 0x346e1ea85c516fd)))) (q (q (q (w 0xe3a3cdc79b0145 0xc2c1454d278252 0x34f62ef874e9a6b 0x2dd269fc793071d) (w 0x1e4c43e4b758846 0x1c5a6a4c3911a8b 0x22c439d4d4b8a6a 0x35ae10e861a9ac7)) (q (w 0x21f26b7c3450819 0x9b46a4487d9042 0x109463f4d4996ea 0x5cc2b94d718846) (w 0x35de35d86489ae7 0x15626bfc4550c95 0x2fb26c0c423024a 0x1b0422b4d85991a))) (q (q (w 0x1f40c24d878d76 0xf7c05c82069b17 0x363e23585728173 0x186a6cbcad90829) (w 0x1a9469e4d99842e 0x36de10a84089b5b 0x1b3a1e8c6bb07a1 0x18b43254db9861a)) (q (w 0x3716231865c9b7f 0x1bf26e5cb951035 0xf3c1c64dcf868e 0x115401f839e9ba7) (w 0x9fc2bc864b1792 0x2fe05f87549793 0x14d46efc0ad01e9 0x37962f5861e9bc3)))))) (q (q (q (q (q (w 0xb4a6f3c2290811 0x34d43234de98546 0xa841694d358c96 0x2c1658283ae9bd7) (w 0x18aa6f6c5871431 0x1d745854def8a06 0x37d615083aa9be7 0x21d26fbc4a10c19)) (q (w 0x37b45164df98cee 0x37ee3f082989bdb 0x4326fec3090515 0x152e2a58dff834a) (w 0xb4a700c1a7077d 0xeaa701c681012e 0x30457d4e058ade 0xc943734afb88de))) (q (q (w 0x2c061a98b009c0f 0x16ec5f1821117e9 0x38262dc8abe97eb 0x2c2a705c0410515) (w 0x18b45734e0d8eae 0x2e3e1178b8e9c1f 0x1e1a708c75f0ea1 0x2282709c1190256)) (q (w 0x24240098019003a 0x340e1068d029c2b 0x385e01e80330599 0x187a5b0c3db16c1) (w 0x15ca70cc5190436 0x336066846909fa 0x24413c836105a1 0x383e33a8e0e9c37)))) (q (q (q (w 0x374a70ec7190e95 0x161c4bd4dd384b2 0x29626180a49c3f 0x34c2261c16912f5) (w 0x38861a3840d170a 0x388e2e083d517fd 0x2e0c1cc80fd1029 0x38961bd8aa91822)) (q (w 0x25ea50bce17142d 0x5bc4bd4e1782ee 0x285e50b8e17102a 0x2054713c13f1999) (w 0x38a61bd816702be 0x34c43308c63130d 0x854206881b175e 0x264c1a38e2911d6))) (q (q (w 0x15fc4bd4d319842 0x1426188ea9c57 0x256c6988e2b12fe 0xc844b38937142e) (w 0x33445fb83fd064e 0x130e1ef837b07ea 0xe6407e8e171029 0x338a50bcb8306f6)) (q (w 0xbcc40a862f0772 0x95c13b829f0542 0x25fa671c37b131a 0x107c6418629163e) (w 0x754106888f0eb6 0xeac6718dc1060a 0x4d44898397142e 0x4e44bb813311d6))))) (q (q (q (q (w 0x130c1cc8b83102a 0x223e1bd8257131a 0x25cc4c983471585 0x144bf858f16ca) (w 0x24da58fc25b0442 0x1d6c1fb874b111e 0x244c4758b1f12ce 0xabc40a81350266)) (q (w 0x3704185895b021e 0xe6450b83ab19c6 0x263426183971706 0x261a447c37b04ae) (w 0xeac4478b1f8556 0x261a447c37b142e 0x2e9c40a8c331802 0x2e9e447837b1706))) (q (q (w 0x162c66781010295 0x2ebc56f8973130e 0x96c475840d1036 0x2c7c1d54c83868e) (w 0x320c0998e29102a 0x259c5d38913041e 0xfec1f883b9126e 0x9fc4c982f312b6)) (q (w 0xe5c4478c21050a 0xf7c2618b830732 0x83e1bd898d04ae 0x3892261c00512fd) (w 0x145c389420f841e 0x2c7e58f8814911f 0x43c040886f1aad 0x1a2c710899290df)))) (q (q (q (w 0x21be330886f12e6 0xeec40a830919c1 0x23141fd813505e6 0x88411589371226) (w 0x263412b820b042a 0xb24437895a902b 0x21be13f8ce28593 0x220e03d83451105)) (q (w 0x2e0c1d58135163d 0x231650b837b0732 0x25fc57585c11b4d 0x264c2048763103e) (w 0x23144898c8307aa 0xbcc1fd83b9126e 0x5f44c68257050a 0xf7c40a82c90e52))) (q (q (w 0x21bc4ad820f1336 0xe645c183970756 0x285c5548cd106f6 0x103443e863a918b) (w 0x260c1a386a70cca 0x264c3b184c290fb 0xb2439488c510fa 0xf7c107899b102a)) (q (w 0xe5c1d5886f12b6 0x33441bd83991706 0x134a164ca171552 0x261c4bb85c10556) (w 0x2bac45687950e6e 0x17d431d887b10f2 0x25fc3538665042e 0x256c3b287671326))))))))) (q (q (q (q (q (q (q (q (w 0xe645c183ab10de 0xa144c183f7126e 0xb244b383f105e6 0x285c66882571552) (w 0x266c1bd8397131a 0x16e44bb44c3841e 0x25ec2bf857912fe 0x18ec43c88ad0e6e)) (q (w 0x259c1f882f3050a 0x334412b8aa90592 0xdec1cb898d142e 0x1ca4330820f1336) (w 0x19dc4c344d38986 0x134c35389930c77 0xfc417982851306 0xdec1cb8cd104ae))) (q (q (w 0x130c394820f1336 0x259c4c68a171552 0x387c475420f8592 0x3632107c20f04af) (w 0x284a12dc25904b6 0x5dc58742c98292 0x83e10789968987 0x964269c4350c79)) (q (w 0x9f401982d284b3 0x21be1538c62902b 0x21f62fa82111ad1 0x1ec0c348c58b76) (w 0x24de0438afa9227 0x364a4c3c4ff0dcd 0xc943dd498d8c5a 0x285e26784549427)))) (q (q (q (w 0x365a57dc5190c41 0x83c4b14b0f847a 0x196427b8470841f 0x59c045819092c7) (w 0x2e9e36986f6963f 0x318e1078dd312bd 0xe9a641c4c90c8d 0xc343664ce38702)) (q (w 0x16dc6ba4d3189aa 0x25cc12c89829aaf 0x257c649825684b3 0x17643a64257841e) (w 0x35d625a85c89307 0x318a6c6c3811961 0x16e439d88b10f26 0x257c3ab899b079e))) (q (q (w 0x25ec2bf897f041e 0x368a631c68d0e52 0x23ac4b98125045e 0x15fc2c3858312fe) (w 0x1f14107895f12f6 0x318e631895b1016 0x318c649858711d5 0x318e107895f12f6)) (q (w 0x25ec631857912ed 0x324e346872898c7 0x1d943944d978eca 0x18ec63189671b83) (w 0x318e695840c8c77 0x2d626e9c57912f5 0x1a9c3d54e178b72 0x1a2434882589c3f))))) (q (q (q (q (w 0x9666e989770cc2 0x16dc2fa87b504d1 0x145c62c81810c3e 0x23ac4b9822f024a) (w 0x15fc2c3858312fe 0x262c4b58009000e 0x264c4bd820f12be 0x1f146e989770c76)) (q (w 0x23aa003c80b15d6 0x25fc2dc858718d6 0x1ca43ad87671336 0x374c4bb897b04b2) (w 0x202443c820f12be 0x1c4b3880b167a 0x25cc334825a800f 0x25ec2c3858311d6))) (q (q (w 0x20243ba863b1326 0x25da003c00712b6 0x1e0038dd304ae 0x1222004c04108a9) (w 0x1c4cb420f80d6 0x95e6f688f6800f 0x95a12cc4d51b71 0x1d7c593425b9b02)) (q (w 0x18ee639825689ab 0x1382348c173126d 0x199c69944e18432 0x1ae634c86b88f6b) (w 0x32ba3e0c21d0f81 0x8ac44148eb8ec2 0x23de1118d089107 0x2da49bc6891791)))) (q (q (q (w 0x127429e40b78446 0x3c0a9453d8a7e 0x170c6ac414d829a 0x12de2e184b682a7) (w 0x14fe4dd809b11c9 0x256e4dd808d145d 0x126a4afc27718b9 0xa324b3c5af0b6e)) (q (w 0x7ea08dc0070236 0x2e7c47d41fb803a 0x35e44ee428d97ce 0x25ce69881d292d7) (w 0x9cc1c849778ea2 0x10fe003843e92f7 0x1d324bfc2390359 0x21d24c5c72b0ba6))) (q (q (w 0x19dc50249938d1a 0x1c924cbc7570e52 0x133c3a8462f8c5e 0x2c9e26680089337) (w 0x18f61c88d450c79 0x1d425cfca7b1b51 0xa7c1694bc98d86 0x34044344c738116)) (q (w 0x6aa657c6a717fa 0x82610382090466 0x2442684c57b14c9 0x2302113c8c3044e) (w 0x89e11382110436 0x147451f8d1f11a5 0x1cd42ab4d338a2e 0x14c42eb862a9a8b)))))) (q (q (q (q (q (w 0x35661e9873a8a63 0x1d52355c22b0d55 0x9041004197832e 0x22c441084069af3) (w 0x14cc29480129b03 0x187c25a861a9b53 0x65600381949b73 0x1de20f4c00703d1)) (q (w 0x1c3c34779800e 0x30960038c248f0f 0x1fe23c1c0070f05 0x1c3fd47f9800e) (w 0x1fd600387f48ff7 0xb823f8c0070fe1 0x1c3db42e1800e 0xf7600383dc8f6f))) (q (q (w 0x3742586c0071619 0x1c1a84dd1800e 0x2e8e0038ba286a3 0x384a6cfc0071b3d) (w 0x14145864007800e 0x36de1f48db69ba7 0x24326f6c3cf0e75 0x163447f4d099a12)) (q (w 0x342668485791c27 0x3886523858711f9 0x3896098813b145d 0x1e1a714c83b10b9) (w 0x45c0f281e7009a 0x79a08bc1270366 0x66c026c1e5009a 0x45c6ba8119000e)))) (q (q (q (w 0x126c3f987cd10b6 0x186c30f8db909be 0x2bac40b87d70d36 0x19cc4c64117903e) (w 0x66e3c187f8824f 0x6ce3fe83411619 0x211a1a0cd091c41 0x2b1c70247cd843a)) (q (w 0x26ac150867f0cba 0x293461b8a4b04da 0x301a3ebc57913ca 0x26b433f88750b16) (w 0x291c61b8a5b04da 0x187c3eb8a6714ba 0x211c204881f15d6 0xfa43aa86d3043a))) (q (q (w 0xfa43e647d78bea 0x1ac2428a328f9b 0x1974169845b08c6 0x18d4150867f172a) (w 0x7c44d5881b0c6e 0x1f34132826d0812 0x27945268c371496 0xfa43aa86d30af2)) (q (w 0x216e10e85f50fae 0x116c03584851469 0x2e5432e82d30b16 0x18dc31a82a10cfe) (w 0x10240f889ad1036 0x296c423826504da 0x279c52e8a47186e 0x1b4c10e87d710b6))))) (q (q (q (q (w 0x18d62fa83e90eaa 0x1c443b780371b0d 0xdbc33d871505a2 0x15c428b88e51532) (w 0x365468485771486 0x140c532860f0542 0x192435f8c648faf 0x2a640aa866f0cb2)) (q (w 0x34240408517030a 0x29fc093862d1486 0x16b43eb89bb04da 0x2d8c575861b0c3e) (w 0x994204881b103e 0x27d452a85410f9a 0x18d45328a891526 0x1b4c10e8403021e))) (q (q (w 0x18d62fa83e90eaa 0x2fea3e6cac70755 0x18d61f4821d0c6a 0x240a3ebc12517f5) (w 0x216e61b8a390b26 0x216c48285931475 0x1bc428b86ed0c72 0x45c16d82dd07ba)) (q (w 0x36e42dc855109be 0x2bac2f7861b0c3e 0x2fec40c881f156a 0x1d5434d86d30812) (w 0x17d431a87d704ae 0x211a16dc3e9043a 0x11f2376c9bb04da 0x19ec22d8a990a2e)))) (q (q (q (w 0xeac3908ac70cbe 0x11f64fa86ed0542 0x18b415086750cb1 0x45c16e83dc8ddb) (w 0x36e42dc84df0a2e 0x2bac2f7861b0c3e 0x2fec4238267103e 0x29fc37689bb0812)) (q (w 0x5a45968a4308fa 0x299454489f5121a 0x18d43eb825705b6 0x1d5434d86d3043a) (w 0x26b208bc5f507d2 0x1c4216dca5b04da 0x101445e42dd8dd2 0x45e10e83e9022e))) (q (q (w 0xe4202c1ad03a1 0x1c4223ec00f007a 0x1e5a31ac30b060a 0xc5a374c08303d2) (w 0x1e0c61287f90f92 0x1bc628b8196862f 0x228a3cbc5170df9 0x29bc00e80130032)) (q (w 0x216e3c3849a8f93 0x26362f085d31c29 0x74a596c2490835 0x266a0f5c1d103d6) (w 0x1cac2f2499b899a 0xb3a603c74b0ea2 0x248a632c2d5006a 0x361e0928d75823a))))))) (q (q (q (q (q (q (w 0xb1a702c30d03a5 0x314431c42c784be 0x1c8c0b483a898a3 0x38b6143864e9c57) (w 0x38be151846f0cb5 0xeb41d4829b17bd 0x349e1e68d2697bf 0x35aa42dc43110b5)) (q (w 0x9b40cc4d6b8b72 0x321614a8c849c63 0xb9c33f883f13e1 0x38ce2088729187e) (w 0x2a5a71ac0050f91 0x28fc4db874b1c62 0x19dc33e867f151e 0x1a8c61b8b97173e))) (q (q (w 0x12b425484a30d3e 0x298271bc6a10d3a 0x38dc71cca6f0afe 0x2041368a209c6f) (w 0x2a3c4db8d330d4e 0x2e7c33086770cfe 0x38543e48a3f152e 0x162c3a58c3f0e52)) (q (w 0x38dc528858d0b12 0xbc44c886a30666 0x1a7425684a90946 0x288671989d50822) (w 0x11c2528c2950cbd 0x9b41624e3380b6 0x196403386569c6f 0x35ca71dc6a10d3e)))) (q (q (q (w 0x28845494d7388de 0x38f60b483aa9443 0x156e2e286a70ab5 0x1a8e34e86a30e95) (w 0x60a510ca211509 0x1abc5864e3f824a 0x1a8e3ad86a28d5f 0x18e1d380630751)) (q (w 0xa541368c67074d 0x29ba633c2c3058a 0x1bfc699841904a6 0xbc44c883330d4e) (w 0xbc63f7889b1442 0x319c17886a3152d 0x2a3c3308a210666 0x128c2568671173e))) (q (q (w 0xbb417383770952 0x19fc4db80810cee 0x27c43938a3f150a 0x11c42bf8a6e85e3) (w 0xbc432b8e3b172e 0x2a1435084a90d3e 0x2e5c2c78a6e85e3 0x1a8434f82f10cfa)) (q (w 0xfc22a42f1950a 0x38541788a929323 0x161c25684a90946 0x128c25484ad1bae) (w 0x382c32342f19526 0xa844f844a38c92 0x1a8434f867f0cb2 0x14e438644ad9526))))) (q (q (q (q (w 0x19dc5cb8a6f0ec6 0x2a4c256837306ea 0x1a74176869f05ce 0x11c2173c2f10d42) (w 0x1032176c57f0b1e 0xe9a178c3e9042a 0x5940c8437386f6 0xf041e587fa895b)) (q (w 0xb9e1738a848d3b 0x288611780811be1 0x1cda633c22f0819 0x5a41d64d338b6a) (w 0x39065a185729c77 0x2041624e4382ea 0x391e05380ec9c8b 0x103a724c06708e5))) (q (q (w 0x16e46274e4b8716 0x195c1768a6e9c9b 0x12a45428b970556 0x2a12176c69f0d42) (w 0x1a7c35082ed0cb2 0x9941ca42ed93e2 0x1a7e2c38a608953 0x19fc4db86310009)) (q (w 0x24ba350c90905da 0xf6c470841f0492 0x275413689e1144a 0xb9c34f89090d42) (w 0x1a9c33f89b70cc2 0x2a5c1768677151e 0x2a1417687270d46 0x19c454242e79c72)))) (q (q (q (w 0xbb417386a194f6 0x1a8e0928b7885cf 0x238631c8c8d0901 0xbb44db867f1509) (w 0x2a3c33b8a84925f 0x19f454249b785da 0x207463149f185da 0x2752530c7750fde)) (q (w 0xb14318826d000a 0x198428b822f14c2 0x1a841a38a3f0102 0xb9c504892f05da) (w 0x2422173c9b713e2 0x103a173c2e70d3e 0x2fbc39b42ed89ce 0xb9e1738e388d3f))) (q (q (w 0x1a862078b850589 0x34aa1ffc3ff17f9 0x18423949099042 0xbe0178d9e925f) (w 0x154a0cdc2f90335 0x374217cc4350b6a 0x1e0429049b78f06 0xe0c0b580e68a43)) (q (w 0x12ec31040e78a8a 0x1ffa2a2c50f0912 0xd3c03c80710ef2 0x27566c487b68f03) (w 0x13744f8c6d50df9 0x28fe04084889413 0x2c34530c3c90e71 0x29ee2db862094df)))))) (q (q (q (q (q (w 0x1fe225ac4b50dfd 0x1d42542c3e707c6 0x74a547c7610bb2 0x14345864a978076) (w 0x32363c98d2698c7 0x2a4a6cfc12b1849 0x4d442c42e785ce 0x17646c84a938286)) (q (w 0x21742e34d918eba 0x12642e3483b9076 0x1ace35987389c73 0xb0416283130531) (w 0x317401e814a9c9f 0xb12729cb211ca3 0x1d8468c4e5580f6 0x396637b8a8c9caf))) (q (q (w 0x396e11b824d1295 0x7fa72ec3470585 0x9c41ca4e5f833e 0xf4c35942718796) (w 0x37ee6fd87f48d67 0x196a66ac2e719a9 0x97c1794e618556 0xea41d583f107ea)) (q (w 0x1f7c7274e6385ce 0x136c27286f69ccb 0x99c1e5839489b7 0x399e36b875489cb) (w 0x1fd2734c0c100d1 0x306a735c33f066e 0x24a2736c5c30b6a 0xe32737ca690bb2)))) (q (q (q (w 0xf943fa4e718792 0x125c71c43e187c2 0x1f8e3f182989c73 0x39ce4ac85d91221) (w 0x12d641d84c10969 0x12d26fec0391bf9 0xe9a25aca090b36 0x6ea2cdc26104be)) (q (w 0x19bc3234e758146 0x39e6364828a9cef 0x275c73bc62d1ced 0x2b4e4e789d115a6) (w 0x2b62179c2e705e5 0xb9c5df4ad985ce 0x234617388d0977f 0x2ea23c4c2e70f11))) (q (q (w 0xb9c64a4ba985ce 0x227e173889e992b 0xeea5f8c2e717e1 0xb9c62343bb85ce) (w 0x4e1738012988f 0x345a513c2e7144d 0xb9c68f4d1785ce 0x6617380189a3f)) (q (w 0x15b200ec2e70039 0xb9c1ad456d85ce 0x254e173895286b7 0x316a0dcc2e70371) (w 0xb9c4754c5b85ce 0x32ae1738caa91d7 0x2c0262ac2e718a9 0xb9c0da4b0185ce))))) (q (q (q (q (w 0x36a61738da8836b 0x7ea587c2e7161d 0xb9c5ef41fb85ce 0xb1e17382c697bf) (w 0x22d2173c76917e1 0xd1c37f4e7b8026 0x39fe18d8dfa9cfb 0x3a06009801d1131)) (q (w 0xa9c1ae86df0661 0x7400c889c8663 0x13742404e838026 0x90c4884e8589c6) (w 0x39ea72dce5b124e 0x192273dc01d0032 0x3a1e343827b0d7e 0x107c20c83f11601))) (q (q (w 0x26fc09288f29d13 0x23a4092893c9d17 0x10e05380429d1b 0x1fe26dfc6751b7d) (w 0x2732747c3c10796 0xe6a748c901024a 0x275a749c26104ba 0x23c274ac90b024a)) (q (w 0x3a5e60c88e70252 0x3a664e781251205 0x118629284611565 0x2ace119823b1181) (w 0x2acc48882451185 0x3a6e353863e9567 0xeaa74ec27f1b7d 0xbca576c25f15da)))) (q (q (q (w 0xbca74fc35706c6 0x74c0e680ab033e 0x3a8e1f28b0c9d43 0xbca752c27f18b9) (w 0x1052753c3fd07f6 0x6400f4ea986be 0x2282755c013003a 0x3ab647381350286)) (q (w 0x3abe6fa83831169 0x3a02758c3831be9 0xfc41794e818032 0x3ad61bd8df49d67) (w 0x1a046fa872115cd 0x3ae615083a69d6f 0xb5275dc25d18b9 0x90c7444e9f9d3e))) (q (q (w 0xfd47594ebd8ec2 0x10de21b885a9d67 0x216e0b581711145 0x3afe08a81230f0d) (w 0x1bb2760c3fd1669 0x3a7a761ce0f0f76 0x3adc6fa84910702 0x18aa74fc68f0542)) (q (w 0xbca75bc75d0a4e 0x1be261ecea7187a 0x37d44c44ec58dae 0x87c4674ec784c2) (w 0xbf617e82749d93 0x3a22765c35b0835 0x5ac5174ecd848e 0x258c32d4ecf82e2)))))))) (q (q (q (q (q (q (q (w 0x1962768c67f12c7 0x47c4864ed38f76 0x214437e4ed59266 0x249c08f89009daf) (w 0x324e3b18c929db3 0xb524c1c7591305 0xbcc1b18e9f1c66 0x2b9c19687bb09ee)) (q (w 0x1c841d6867f158e 0x1ca274fc3ab0702 0x9ec5f24edb8cfe 0x3b7e36f86589dbb) (w 0x25c2770c5cd12e1 0x2bea771c5290a66 0x18144b84afb8462 0x305c28b8af69dcb))) (q (q (w 0x3b9e0458a2e95ef 0x290a6aec0871ab9 0x1b241794ee997fa 0x37a63408de89dd7) (w 0x1cea776c2490829 0x285c3244bef97de 0x3bc609e839e9ddf 0x2bde2dd822915ed)) (q (w 0x305a779c8211135 0xfc50b4ae595ca 0x37a250bc64b0c92 0x9dc179408d811a) (w 0x37a61cc839f06fa 0x31ea6aec3611ab9 0x124c3c44c7b8b72 0x1ab635686ae8f13)))) (q (q (q (w 0x1be2357cef30819 0x61277ac6ff09be 0x36c0c246338c66 0x3bde22a8ba881b7) (w 0x3a2277ccc9d090d 0x175c7704efb849a 0x1af4221864e8baf 0x3b1619d8ec49dc3)) (q (w 0x215a77ec2a11d3d 0xa847684d3f9a7e 0x2f7e7538bde9da3 0x2c3277fcc330851) (w 0x16d45864f018daa 0x3aa45ef4f038b86 0x13e44b84bdf87ee 0x2fce2178bf29d53))) (q (q (w 0x3c16116851d0c41 0x338a5efc23717bd 0xf82783cb010822 0xd2c1764f09984a) (w 0xeba785c22b00fa 0x139c2044f0d87fa 0x3c3e606885689cf 0x72a788c6890e51)) (q (w 0x97c1674f138342 0x124416a4f1584ba 0x106278bc2a115ce 0xcb41d64e5b9cb6) (w 0x3c6615086ed1d86 0x2bbc118834b0819 0x25c278dc51d0462 0xbca2eac5cb0baa))))) (q (q (q (q (w 0xebc39083811dbe 0x3acc20b4edf9d4e 0x3c7e1b686c31e3b 0x187a41dc5111075) (w 0x345a790c6f710a2 0x2b9430b4f238642 0x3e621780f89e4b 0x29da793c5191989)) (q (w 0x244a794c6770d06 0x304c5518f2b845a 0x311c4a64c13845a 0x2e2246dc98511b6) (w 0x39aa796c45b052a 0x3cbe72782c50fc2 0x2045f3897511d5 0x36be6d7818297cf))) (q (q (w 0x257221bc423086d 0x3cce42b8f318f26 0x18e1d38c2d00c5 0xbca79ac6e305e5) (w 0x2fd44994f378192 0x3cee36b8b0c9e73 0x39e63238e790c95 0x3cf653f86631531)) (q (w 0x3cfe22482890c95 0x110c0fd85230e2d 0x1924323872b06b6 0x2cfc58082d483f7) (w 0xf4438c81fa8a47 0x36fa0fdc6bb196a 0x185a59fc4490502 0xc944374dbf90d2)))) (q (q (q (w 0x3b4e769865a9e83 0x3aca0fdc68503f5 0x2b647654f4392be 0x3d161fb859a9d97) (w 0xd6a645cc8b0729 0x110c5ce43d187a2 0x1b7425782f2973b 0x1cac3968b970dbe)) (q (w 0x3d1e36086c30e32 0x18727a4c6c305e5 0x2d44b84f4b8db2 0x3d360e681d30342) (w 0x19226c6cd8d05e5 0x1d3a7a7c4a3060a 0xbca7a8c72b0ba6 0x3d4e38c872d1baa))) (q (q (w 0x191c324899b0011 0x1aec3ab8cb50e32 0x3a9c1034cb58d06 0x2e663378b989eab) (w 0xdd27abc52501d9 0x3d6607a80ed0646 0x36c27adcea711a1 0x3c027aec07b0456)) (q (w 0x20642034f018dae 0x3baa4b7c96f1ebf 0x3a9c6c64eeb8e5a 0x1d226c6c74f0d92) (w 0x24fa3a4c6c70bc2 0x2044454f618f82 0x8bc06e4f63845e 0x1d3477587509ecb)))))) (q (q (q (q (q (w 0x3d9e3528e7c9dd7 0xbcc7b4c6cb0ea1 0x3db61538f0c9ed7 0xbb27b7c4551cf1) (w 0x2f92176c0810442 0xcec7474f71850e 0x30166028d049ee7 0x135a7bac5d91dd5)) (q (w 0x110c2f0852f015a 0x8c457c4f778d8e 0x3dee1108b389ef3 0x6b25e2c13b1789) (w 0x169c2a645a58b4a 0xe045ee83bf0216 0x169e1bd8e26877f 0x1182713c6851dc1))) (q (q (w 0x108c21f44618136 0x2b4e3998ad2887f 0xb9a576c26115d9 0x3a4c6f44ee1849a) (w 0x342e2fa8d0a9bd3 0x2f02749c6771e8d 0x1a0478b44238846 0x1ab634c86ac9783)) (q (w 0x32ba78bc75f1e3d 0x34bc25a4caf8cc6 0x34be11a8d5c896b 0x30026aec1310f21) (w 0x176468c4f1f9866 0x3df63348a869e8f 0x1d343a8872d1e91 0x1cb476e82f29e93)))) (q (q (q (w 0x61a6c6cd8d0e32 0xeba7bfc22b00fa 0x17fc7724f818e3a 0x3a9c6648c3c9dcb) (w 0x2c1614a8b049993 0x80a7c1c2210301 0x8bc4734f858342 0x8ac3194f878452)) (q (w 0x1ac24a463380f6 0x301660282c49f13 0x23ea7abc0c71ead 0x14a43154c9f993e) (w 0x3e3636b861c9f17 0x6d2470c43511c1 0xcec3fd4f8f8d9a 0x131422a4f918686))) (q (q (w 0x1c841d4448b8916 0x3e567568b209f27 0x3b0a7cbc7190e99 0x199c4e74f99865a) (w 0x2c944ae4f9b933e 0x2a147c687f89f3b 0x3e367b983c10796 0x1fc43ef80490531)) (q (w 0x1261e083cb0636 0x2c3214cc72b0e99 0x116c5ed4f9f866a 0x3b5e76b861e97b7) (w 0x6027d0cf9d0f7d 0x3e9630f8fa39546 0x3e9e10583f70831 0x23a410d8a27117d))))) (q (q (q (q (w 0x3e9e476820b1f4e 0x222a7d4c5df0ea1 0x29fa7d5c0810a2e 0xd6468b4fad9f3a) (w 0x1e1c69043598836 0x98412f83aa9f5f 0x3ece15382f29f63 0x3dce2048f730819)) (q (w 0x3ec47ad4fb5950a 0x29c0a281d29eb7 0x7cc6d480ec9f6f 0x31c1034da98342) (w 0x3ca7ddc6051f73 0x31c1038fbd89de 0x1064791841e9f7f 0xa847638e9e9e47))) (q (q (w 0x3b440328ae69d3f 0xc2c1494ec78cfe 0x1d32768c2cf18ca 0x3be43e14e939d26) (w 0x3be67bf807d0a36 0x2a127e0c75b1db5 0xf341c74fc38686 0x10b42148ae69f8b)) (q (w 0x3a9c13c8dea9f8f 0x3f260b8816b1f8e 0x36a27cccf990dd9 0x103a6d4c0a70472) (w 0x1fe27e1c4091f86 0x2bb21e3c3c707ae 0xb647474aed9e8a 0x1e0c16ccfb51f86)))) (q (q (q (w 0x3ed61c083ae9e8b 0x103a3c8c1370f21 0xbde1e5839505ee 0x34427e1c6e30cbd) (w 0x92c6884fcb8482 0x3f361a282c49a23 0x12bc00c801d084d 0x15927e7c4510896)) (q (w 0x4c2b6801d0856 0x3d22257c4af0032 0xeb22b6c25f054e 0x2a146334fd180ca) (w 0x39963bc8e649fa7 0x396e30787611cb5 0x28e2725ce4b0589 0xf0e1e18a410cca))) (q (q (w 0x1d5c2ef8e931f51 0x10241f18dd09d27 0x1fbc7254fd5881e 0x1ebc0964e4b9042) (w 0x3a82096c25703d2 0xd1c57c41e9846a 0xd2c46447af8a2e 0x57c7584af9868e)) (q (w 0x197c27f80689d43 0x2ddc4fc4eb188da 0x3f5e06080ec93f3 0x371a773c0951dcd) (w 0x3acc4684dc78ff6 0x1cb43618eca9fb3 0x177c11b874d0ea2 0x3f6e1b684169d97))))))) (q (q (q (q (q (w 0x3f76472807d1485 0x61a2b0c00f0ac1 0xf3408e8c8b9916 0x3f862ef874c9fbf) (w 0x121a466c5191199 0x1cac44b4bb39766 0x2fa436e855f1f9e 0x27627f1c6bb186e)) (q (w 0x7427d6cfad1cae 0x9b47ef4db59b6a 0x1e9405e4fe58442 0x1e967be8a3a817b) (w 0x3df673c849d08a9 0x126a7f3c061040d 0x24127f4c50f0a0a 0x18827f5c92b0446))) (q (q (w 0x10327f6c50f0b7e 0x1fc7e64fef866a 0x3fbe1f38fee9f9b 0xe9a1aec35d05e5) (w 0x38a42e44ff18556 0x3fce04281909c53 0x1dfa694c0771a51 0x18b434a407780ee)) (q (w 0x1a94132864d0c9e 0x331437f82c5085e 0x1a5623a834900fe 0x1dfe34c869b1cb1) (w 0x121c24080290881 0x4840898786998b 0x3d0c3af8fda9cb3 0x132426286469fb7)))) (q (q (q (w 0x3f127fbc53b1feb 0xfc46714fc5823a 0x5c41d74ce38a46 0x3fee0a488a09ff3) (w 0x13aa72ac3491ca9 0x12343c144eb87e2 0xaac7fc411b8236 0xbbc1758f48891b)) (q (w 0xdce150837285df 0x3fe63ab875f1419 0xb12198c33103d1 0xd1c6828e7d0c6e) (w 0x157464e87750a2e 0x8a411888c08c6f 0x3ff61e68bb09183 0x2ed42408c8f0f2d))) (q (q (w 0x145c3f388311126 0x3c6e1f48f1a991f 0x1dd440f8b0515bd 0x2c161a387c30f8a) (w 0x178a7ffc4350a59 0x72426386270b46 0x1dfa800c0f503a6 0x7c23bfca8d0a2e)) (q (w 0x16e46345003879e 0x199c21a863c98d3 0x15a45a1463d84da 0x1f1c72581869687) (w 0x401e2c38a90a00b 0x402652f857f1521 0x400a677c6dd19dd 0x2112801c21507d2))))) (q (q (q (w 0x1f02805c16f02ee 0x3a9c5038951068e 0x3a9414289b51cc6 0x30845548a8d18ba) (w 0xdec34d898f1522 0xa2462e500d94da 0x33ea806d00d2016 0x2f84527892d086a)) (q (w 0xdec0aa900b0592 0x33ee6fa8a828593 0x29e400289b50592 0x297c536837b201a) (w 0x43c63442c9920e 0x2a442bc8b21149e 0x29b41648a950d32 0x160c52f42c994be))) (q (q (w 0xb261648a3d1522 0x3eac54a8c211519 0x5d44a882171c12 0x402e54889b50d32) (w 0x2b8c70685ad0aa9 0x2a543df8a8d08ee 0x38240c38fab1116 0x18f453c80810d32)) (w 0x11de4e989b5024a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227352682521),(3,15089819494550180372486),(4,954875284611965093),(5,871608923411475773052359835680),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,207994783005536658841307095046),(33,59243416400319521383055493),(36,32038932580277570557501449),(38,86441664369572614550798343),(49,77379738826909367544463528),(59,10330415394599735599109),(70,1040442026183917703),(82,9887945740058838016004),(87,1121523314164293729),(91,436900846605934617),(92,8191075032088661450767),(94,14610172612438741082118),(95,4058720597062372016160),(102,571993285661066193087746924678),(106,257520848090887012944982867976),(109,257515709381282286892631638024),(110,279803768023161506162335227924),(111,180875367579668),(112,1445708812874547232),(113,27808430103891370167156744),(115,959367336615452819),(124,59543433953165718772588552),(132,100067639189659),(136,1117010917370028062),(139,436884902009806879),(141,8215069157966257656968425051930630),(147,1071983720276877513),(150,25388475337673277540712452),(151,8781690634858913194150),(163,131957436063918),(166,954862087519273109),(169,1878069770868924493),(174,1044961022799618212),(201,13171443665532405186568),(202,2150128559605231334346751075393563),(203,34156213156235533949059120),(204,37783101282034714451451940),(205,517249969057446105599272303691146228449284),(216,1117025213370474697),(217,1248986025796747394734326425294449235749904430),(218,9335115471767049961634),(220,65894390187793823386845316),(239,136903493419072),(240,3350807),(241,136901278507060),(244,66497340275412816878534801),(245,8228238736214193242252),(247,30527332484806378459922440),(248,4612172442925433061408),(252,732915818180976558674492596232),(253,77380587593330981982445730),(254,14942340134597927993410),(260,4503234731298638596562915014361230),(263,12101681162682389569604),(275,711654512695975969),(299,548888),(300,138554573168781),(301,186922681524277),(308,14610298741271156064322),(311,62870636594536924620898437),(312,11363649248705133256724),(314,10773348923201055662084),(325,810742502202318980),(326,900803498021822473),(327,1026915284316102788),(328,1026919682362613892),(329,1026919682631049348),(331,194071185047614),(332,140754468700379),(342,70126220951332925597876358),(343,1035923583082487942),(346,36890498926227297430136111252773191822),(350,487779811128841541318787465224),(355,1040433780048076967),(356,1008906933992882283),(357,1040437078246555688),(364,122113314206249757130006560),(365,1026938374059368485),(366,596758434119235748101247860910),(368,1806001728584532012),(371,8892344059559316570272),(374,180758892994059742028555821076),(375,1153060609002799291),(376,1441187618107940889),(377,102266259734690),(379,96725429056282854917668884),(380,12544348975607361216585),(382,10773348932546904498180),(384,1121514518137700424),(395,1753254225954763819422961832527388271059811970501207703556),(399,136354073264205),(408,4888632709275874734664434605785233),(416,16710795288),(424,277330607695589446404865884176),(428,633901772789642017668414570641),(429,1085473625552068770),(430,8892168410377017901201),(441,1040435979809628329),(447,968373436358566035),(451,837769598330101906),(457,1950091627557322772),(472,299484210213223333887750577621363996172296),(474,1711436585461260333),(477,105015844151461),(479,75566202618122521378513079),(481,1080989268317118505),(483,14905446626656480772125),(488,77380587593330981445443746),(494,519970067997303138912428745599190470869036),(496,14610298723676822274079),(511,279803768724151286813908172808),(514,544759510605636768728309973132),(528,80273342496835),(529,262473514794756239832910438404),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(539,262470492295739760873408970758),(542,1026930671908069381),(543,30225949719762040749342724),(544,11953940565911115702276),(547,8560320698775009566884),(553,12950091770787864870978),(554,954875284611965060),(555,1026932878649892996),(556,1026937276964839556),(558,179225630400518),(560,8523328117690751852689),(562,1715907196182986784),(568,963883583378350214),(569,1035941177416278150),(571,338951148490869632118468643649584223223833),(573,4868332964281059952614886513688712),(574,66498963696980992978034821),(581,954878033323925636),(582,8523251546600273862791),(589,15053020595190753755202),(591,923326993851793540),(593,71335183677961894102401192),(594,932334193106534532),(596,1387199398966370324),(597,986377388634980484),(598,7932820615056929751176),(599,564567156877952006079993413780),(602,61147003104702867452716371966354128924),(603,1711436583582441549),(604,224305607139334),(609,968374537145360519),(613,100066162122847),(617,13134550210373489336356),(618,1139543210634780829),(621,13577312604388730724423),(624,1441187618040832017),(626,11363487112520941248532),(627,19647332235236435579535368),(628,227056533880894),(629,1126006022265561242),(634,122608969900183),(656,2271892347914856037619194541916176),(657,8560158547195238596744),(662,1878069770600489028),(664,77380144799411770892746909),(670,1080987069898621072),(671,1117003217700716560),(674,871608923411475771952847912968),(677,8080475631340185878675),(678,981902380739747986),(685,309519165813126859626725482516),(686,3481969),(688,1067478469435760787),(691,89464237222577360865640473),(694,77380587593332082769060007),(696,12986944728737324933137),(717,12752183459),(719,1860038329325281306),(722,1004404982089474194),(723,1031424932129742981),(746,1139547060267884750),(747,1117016417478754461),(755,7674638256168252850309),(759,12986944727088862855199),(782,4058707070319363227680),(791,1126026365982359730),(793,19647332181198187853430801),(794,8892402627796626940069),(795,8620303887436636415292257262182408),(797,1477236208014221353),(798,3726625148993387438100),(809,113260906021007),(840,8523364128893101547655),(842,33618195383758859511485768336414239308130097111057),(846,15089914069593136472110),(847,4612172462718655832137),(848,257511175429753319072771342344),(849,1878047777884643353),(853,11806208974138261053457),(854,309519165997544756919495245870),(855,1661864000788758560),(857,1711436584656052269),(858,13429734148748914294828),(859,13429788193594314162220),(860,307042076661112988414421516332),(870,1080994217999302828),(871,1135039063399170220),(872,1126024165952250003),(877,1139547059999326365),(882,131957436235982),(883,131957436039342),(884,178283314408939000453610389508),(886,1071983720276615337),(888,279807698175895012606894129200),(889,12986944721041146249247),(900,176477790969924),(905,257520848017045989606123896840),(920,138555311210682),(927,4612122918172804513823),(928,114859759342597481028755488),(930,1387155418031357977),(932,9445872513899338244253),(954,3481897),(955,2109620691987628867296612329979912),(956,1769950938648330244),(957,279803768797938284000541147144),(958,53198639737299335484866695),(959,13577884560991651110985),(960,152458630924802334858062705820768063848457),(961,1823994134176776196),(962,3318039),(963,1842008532686258180),(964,5213203265182361028333447765467305),(965,16711598233),(966,11806479192864883712025),(967,62870046267194771252543621),(968,8117526747124434444435),(969,3547445),(970,12987070831177568526368),(971,111225344864159682557190192),(972,3318025),(973,14315015698960621871108),(975,3318029),(976,3350797),(977,1589821251701473300),(978,1080990367828746281),(979,68915856092016416312770710),(980,3481873),(981,1711436585125814325),(982,3547409),(983,279803768797938281253037219872),(984,1585320401255530525),(985,16711852214),(986,99135643833552435346219033),(987,2435105338364073656324),(988,140754468831411),(989,131957435981998),(992,495449289687171103),(994,3514649),(995,3547417),(996,1008926177124515936),(997,3136252754899148898312),(998,8781695141205171814550),(999,72845455256526777146785932),(1001,3514653),(1002,3547421),(1003,25692072022796618007052313),(1004,3547423),(1005,3252517),(1008,3252519),(1009,224853215207430),(1010,11806208974137992675345),(1012,8117553768722198667412),(1013,16711598164),(1015,3547433),(1016,1769972931565568044),(1017,14352044320389790793794),(1018,1783483730447679532),(1019,14499618272979467206722),(1020,1819512527466643500),(1021,1842030525603495980),(1022,2271892346101135253292025345753104),(1026,68725181423645),(1027,12148162693),(1030,12282404901),(1031,8117490718327281189009),(1032,1026918033095172228),(1034,8560104494653659848837),(1040,3547457),(1041,3252549),(1042,1139548160047939757),(1043,3252551),(1045,3252585),(1046,3318087),(1049,3023177),(1050,1482915),(1051,89464237222577360865640456),(1053,168798831488399070400004514319924462108700),(1054,14942340130748496445506),(1055,1026921332502528168),(1056,3318097),(1057,3318109),(1058,80273342496875),(1059,2398355985748044578848),(1060,68915856128046313715859614),(1061,756685010740740136),(1063,869295345208918175),(1064,3023201),(1066,8191196642473344655502),(1068,1026900988382969956),(1069,8264965591174996852832),(1071,900800198816596040),(1073,824256600089026713),(1074,954843394345042004),(1079,8781695141208258961583),(1080,72845455265533977341075596),(1082,139104932995304),(1083,3449189),(1084,3481957),(1086,3579082728196695891988),(1087,1080944183911415920),(1089,2398355975300804935697),(1091,2271899778577775274351287710793772),(1093,29319919473846178935898120),(1094,963859390498128004),(1095,279805884528888644087987830792),(1099,9445872513900143747292),(1100,100065357119620),(1102,126453636186244),(1103,9445818439363231744159),(1104,684627416702812184),(1105,1008886589873487968),(1106,1044962122310688903),(1107,563003283292282909),(1108,1711436585461653596),(1113,25692182563632427506515976),(1114,810728206269186100),(1120,702640713217089569),(1122,436895895179730964),(1123,657604719426961424),(1126,819734303528853577),(1128,1040435979809554582),(1133,9445759892563914113040),(1136,32644834507272616281710662),(1141,9335065917328345809041),(1147,3579051200253008257049),(1148,117657543164036),(1156,794791661212977910239558238240),(1161,10330361346455935025169),(1162,4169450589554852831249),(1167,55313964661118766353457176),(1175,1035941177416278159),(1179,626472923960300147250765930665),(1184,131404995559591),(1185,711649014467035166),(1193,9335137974922383736992),(1197,9150490364358582894632),(1198,1387164214124421140),(1199,100617462063273),(1201,70126220951341722898841734),(1203,123314344747336099095494722),(1205,968379483134885918),(1206,107598382910851808959569961),(1207,30527775301255134706008105),(1208,136354073264332),(1209,72544293960510360868069524),(1211,633901773527669423096294776980),(1213,1387164214124249093),(1215,68010120971497080356036754),(1217,1139548161390157981),(1219,131957435777167),(1221,140754468692125),(1222,9335047910074916995096),(1224,954875284611965077),(1225,139104932995241),(1227,1139547611097202752),(1229,140754468577477),(1235,7268841412844082880644),(1243,2150098845719447346883892655210500),(1250,176475643224084),(1258,6896247071900905226262980759437316),(1264,4612194980714644938793),(1272,13577312602188096856112),(1276,8855301951524279926928),(1284,13577312602189103489072),(1289,131957435982001),(1291,70126147164364328548991125),(1293,810733703222796349),(1294,10957874945921974403120),(1296,2109610781212689651809977171755033),(1298,279807093712985176152765308945),(1299,9445602261083559821457),(1301,3579091735397427052573),(1303,136349240836228),(1311,99135754491495030840434713),(1320,1071983720075411495),(1328,1711436585125765173),(1335,517249969098023311461261407400700556984364),(1341,12986944723789992796192),(1346,1819512527936544812),(1351,1139540463197888669),(1353,8412530535465772695652),(1355,8117454689530262225029),(1359,626473226892776360596723966005),(1360,2892073),(1361,2892057),(1362,29319919527889374464344072),(1363,99517413433477),(1364,104465887043734),(1365,99517144998021),(1366,6383316631413488566420),(1367,279804977834523939713378205728),(1368,75264155563089663045582945),(1369,725163654659670032),(1370,3416421),(1371,1387155418501259289),(1372,3416445),(1373,279807698175895011507852148768),(1374,11806416158963915948064),(1375,4612172460519766851616),(1376,923346236043640980),(1377,279796513545776008663348224020),(1378,131401304367238),(1379,1071984270166614182),(1380,8523404684932469547160),(1381,3383679),(1382,37783101313563760603562032),(1383,1387141674135953433),(1384,89464347903039054343880729),(1385,9334935305787561246772),(1386,1157564209166024768),(1387,1157562001754161216),(1388,869299742987010207),(1389,227799103071321209012989624332),(1390,176475173322772),(1391,89464679944432381115809817),(1392,3449141),(1393,3416405),(1394,1589826199973699657),(1395,8560329705973257527465),(1396,8560329705974398525606),(1397,3514721),(1398,963876435411624088),(1399,1445708813008764960),(1400,2629941),(1401,3449173),(1402,382843355278901268),(1403,34155881083312061513474077),(1404,756683909819277361),(1405,12986944727637813633041),(1406,257503921063124843910433767432),(1407,57429843203460139597349006),(1408,869296994543542434),(1409,124258908332187),(1410,46692845473654631164557690965508489241),(1411,61151627840759837453125275979012767776),(1412,8560329678483520290951),(1413,1153060609002873052),(1414,262470492037476332793191841836),(1415,7121235940555177058457),(1416,12147990675),(1417,14295670931),(1418,7822122132367738052740),(1419,7933005284632488460420),(1420,229253879201812),(1421,900799097895395409),(1422,104465886789779),(1423,6752269527285920596103),(1424,12282405012),(1425,250093207781356229803358027796),(1426,3416373),(1427,995412079304810661),(1428,1153060604975915181),(1429,2793781),(1430,9445602264932790018193),(1431,1253448),(1432,3837377677627759034388),(1433,8781695141206178586793),(1434,855784546259771542),(1435,1139548159443607725),(1436,279804976653788186213557207060),(1437,29319845709414273399390228),(1438,3514709),(1439,1040457421494231173),(1440,140754468700269),(1441,118211661455526),(1442,9335052421375286984858),(1443,864776896871931929),(1444,1040442026653720711),(1445,9224371956933029240979),(1446,869299193298288785),(1447,1153027619291373721),(1448,99136086640974748803276808),(1449,562996686692261908),(1450,3121461),(1451,209460992057364),(1452,563000534983155732),(1453,138555176951932),(1454,981897982156210240),(1455,4612100382582011887636),(1456,1711436584387518493),(1457,3449113),(1458,136905372786913),(1459,15348200035464847687728),(1460,62870636653085369849487502),(1461,140754468700339),(1462,8892375604550803300525),(1463,1387164214594281513),(1464,1715930838636208164),(1465,106114617499808),(1466,13134550210372281212969),(1467,105565935476894),(1468,229252201357332),(1469,186930197864468),(1470,3121473),(1471,4612100385331395133472),(1472,140754200436967),(1473,12282404997),(1474,2629929),(1475,756683907134595081),(1476,1121523316177813670),(1477,1017933926738911410),(1478,1139534965237235890),(1479,711652310518341665),(1480,1139531116677685405),(1481,1441205211434975263),(1482,3449161),(1483,9187550532977523703905),(1484,1085497268072390820),(1485,257520848090832965900962103304),(1486,9335097462319832735945),(1487,1026940575633997924),(1488,140754200436965),(1489,983009019136208714960300400665),(1490,2629913),(1491,13577880060690827116624),(1492,76171182117838041390874820),(1493,76171182140357687318487176),(1494,963857191877664901),(1495,3449129),(1496,30527775292244086824968224),(1497,257515709381291294091886379016),(1498,89464348029142593159110694),(1499,4612172460519766851664),(1500,229256563753020),(1501,194072191664188),(1502,4612122918174146920480),(1503,623994323909329235074650570885),(1504,8523413686082799534249),(1505,100617461989524),(1506,8117288054694513614981),(1507,1531279404348022804),(1508,1153060609002799277),(1509,29319845686869884097691656),(1510,5903665252851260727429),(1511,99136086627470547662479430),(1512,8191210140077483212833),(1513,229254349103172),(1514,89464680070542517336350758),(1515,1445673074249875476),(1516,1117010917370028164),(1517,12101960436988187844616),(1518,1126024165750956215),(1519,58337423065934243514523798),(1520,100617461932165),(1521,1531277205324603421),(1522,9335097462319832473764),(1523,626465669335322666810002841609),(1524,1121526065091354820),(1525,563000536661000252),(1526,13134536684180303421481),(1527,4612140932572992053308),(1528,9445818439364641046688),(1529,1121523316177084485),(1530,3579091735397427044381),(1531,131403921899695),(1532,6678478045741919027240),(1533,2398355985748044546068),(1534,12987016787981905764384),(1535,4612122919274463854624),(1536,9187519006128649724039),(1537,3514697),(1538,2292169806059954773563903186337800),(1539,77380587570810235804811420),(1540,139104932921537),(1541,1153045212618424477),(1542,1950076232515354632),(1543,1153027619291390109),(1544,104465887043719),(1545,34155733495824480477544465),(1546,19647332181193240051105812),(1547,1531279404817883209),(1548,810733700538114069),(1549,14610298737421724516418),(1550,3121493),(1551,574473397570256365454703108116),(1552,139104932995301),(1553,2109568691251538281200733216997384),(1554,1787965337157812228),(1555,227806659853984634505198206984),(1556,169335864131637),(1557,963886881912848481),(1558,140750441799847),(1559,102762421323924269040902169),(1560,66496749943567612698148892),(1561,109413689344135),(1562,99135643779503741924089881),(1563,1121527164602982497),(1564,75566055071195379098968221),(1565,1116993325049766022),(1566,4503148070659668846165739286274198),(1567,140754200355045),(1568,117658348167263),(1569,37782916774054981492047897),(1570,229254349103124),(1571,1153027618351866001),(1572,8117409653534122811532),(1573,8412616116498780954676),(1574,563000535318700052),(1575,4612100396326712680473),(1576,32644834507266018540814344),(1577,8117346605888185802900),(1578,9445602262732827238545),(1579,1711436584052170821),(1580,106389641527147772022104089),(1581,7121298998646541639825),(1582,12282405028),(1583,99136086609449551411879961),(1584,163281033789460),(1585,17614238560735380151424580822902341649),(1586,1044931881915957381),(1587,11806353092076257017881),(1588,563009333559468052),(1589,1531274456545533977),(1590,125906363785389),(1591,99136086640974748669124625),(1592,1337624618223345684),(1593,8560113501852780404871),(1594,118209782243481),(1595,257520848017045989605989679112),(1596,8560320698775009263749),(1597,37782510914131023553019924),(1598,475423382946137693177195593753),(1599,99136086640987943144570948),(1600,1040441476293132328),(1601,8560320698774741164228),(1602,1071983720074371111),(1603,1261083214357930004),(1604,29319587432472643843104788),(1605,18135842811238431282331656),(1606,1950105372258115613),(1607,4638869459754387611310812734440098664469102633),(1608,154487558414356),(1609,136905372737705),(1610,77378373736313918143570065),(1611,229251731456020),(1612,154484940767252),(1613,1445673074249875464),(1614,3481929),(1615,7379400274594278998037),(1616,2924841),(1617,7379454324941129851014),(1618,1062977070778040389),(1619,136353871994952),(1620,10330505466592283009046),(1621,869299743725363377),(1622,1040435979809603759),(1623,309519165702428384634584989728),(1624,9224227823600260079773),(1625,12147826821),(1626,9335174030110769184968),(1627,12544240884268099248148),(1628,68916889100670197430460564),(1629,8560320698771720708229),(1630,187475122028636),(1631,15235195044),(1632,99136086640974748669059080),(1633,8449626707038779580580),(1634,6653432566578965862614287772098630),(1635,1040432131183132807),(1636,4503148070054836992469201363058833),(1637,62871559003799854343397511),(1638,1031423832416747653),(1639,1126026915805282482),(1640,100617462079638),(1641,4612194980714980483113),(1642,76473819180408546650243222),(1643,13614165544744260255752),(1644,1080943079768596521),(1645,8191178623676855869590),(1646,72846082459336082153635976),(1647,8855301943827497287845),(1648,6494006103054195196039),(1649,8560158545545971155080),(1650,3579051193653321211912),(1651,954848893111279751),(1652,27808430103891370167156756),(1653,1153060609606426797),(1654,1117023564639813798),(1655,8892375605650516467910),(1656,8855301925678172479529),(1657,1135007172125007933),(1658,1135033560404074557),(1659,9298059818841827450941),(1660,1130533264211607716),(1661,824256599686299755),(1662,9298185943824139460677),(1663,125355601207437),(1664,1878060425221546020),(1665,10330415389101976133654),(1666,99136086640987943144554504),(1667,12544222866020157857817),(1668,1744920),(1669,1585329197751197713),(1670,1265562078530797588),(1671,27808430103891370167140360),(1672,76473450434700800018325649),(1673,1117015317564457119),(1674,3394583733124747919368),(1675,9445872497403173912738),(1676,9445872501804106162344),(1677,4612068860134003310621),(1678,125356876406952),(1679,869296994543485073),(1680,123314603042287727034376258),(1681,1117018059497611305),(1682,139104060407987),(1683,1387155418836803613),(1684,10330361346456203501573),(1685,1069614349934332331267163815968),(1686,11806425149670160670752),(1687,6383334645262242160775),(1688,131957302001805),(1689,1711436585126027349),(1690,70126147164355531113824388),(1691,3023129),(1692,7932901679850289528979),(1693,1116998822943662096),(1694,1139548160517644445),(1695,187470759501844),(1696,62871559003799854209179781),(1697,186931808477204),(1698,12544348980005004877844),(1699,1117010915759415428),(1700,3837377667731147792404),(1701,77380144848956864352092305),(1702,53199119357155448965939336),(1703,869295345343127702),(1704,968380035039117471),(1705,968380035039142047),(1706,1117010918041362462),(1707,12987016787981436035104),(1708,1711436584052072493),(1709,1531277205727518788),(1710,8117288055794293743763),(1711,1585320401255964704),(1712,140754467790941),(1713,237502900961340),(1714,10330559504839942021139),(1715,194069977014292),(1716,3579091739247865233428),(1717,106390084249006641368277023),(1718,13577880060690558484528),(1719,11806208975237504303121),(1720,12101573076292473528387),(1721,8523395679382683246727),(1722,7822122094977765023765),(1723,9335137996365948010660),(1724,68010268423848631332905102),(1725,1711436584052072507),(1726,12987070831176964505632),(1727,574473397570472581674774593668),(1728,1715907196317302832),(1729,10330559509787811454981),(1730,12138412504199987634217),(1731,954848886466486293),(1732,1531274456545304595),(1733,10330505461644010897425),(1734,42041541452769047333196274784535830685),(1735,8191322758109539254407),(1736,76473450434678256271859860),(1737,8781695141208057897161),(1738,990910129817288852),(1739,136905372475561),(1740,12986944728738600050713),(1741,99135754491495030974652441),(1742,1441220604597854240),(1743,119989023840511190087385094),(1744,108312969494662),(1745,10330505466592283009044),(1746,4612100385331193577503),(1747,1585320401322639391),(1748,557121078272726585324201902213),(1749,990910129816895557),(1750,1139548158973681773),(1751,257506036793989630105254789128),(1752,257506036793989633953746812936),(1753,990910129816248341),(1754,4462669912998029629435390536597644),(1755,1441187618913247257),(1756,1585320401457225760),(1757,7932955736241568268447),(1758,11806208967541325561887),(1759,1873550777609060432),(1760,136905372795073),(1761,8892371093253319286929),(1762,8781695141207319584934),(1763,33854018603818425759678508),(1764,32039854985043497991028742),(1765,2695489),(1766,1589788262325731336),(1767,111225344864159681416273961),(1768,14905446628855839596585),(1769,17614238560735380151456110419145769004),(1770,8892375605650314944687),(1771,119861130412236),(1772,1153027619761291439),(1773,1153027619761291423),(1774,257520848090832965900827885576),(1775,62871706577752443885592712),(1776,72845344589573134576918664),(1777,614081131044552415654418989201),(1778,1585389670891126816),(1779,11806353092076257116189),(1780,99517480640660),(1781,8560329682331811217544),(1782,1711436584052072501),(1783,9445746397716004733009),(1784,257511175503540295367743766536),(1785,1139543212245655772),(1786,1040432131183288470),(1787,1008928925903593630),(1788,139104932995303),(1789,3910970977696532979718),(1790,98967322140813),(1791,66196437058138960729112723),(1792,9224227823600260079763),(1793,8523301078498788278405),(1794,8744747577974843482260),(1795,131957436039345),(1796,4612172460519766794272),(1797,887308094182588581),(1798,1139547611097506012),(1799,1040457421293019305),(1800,1139543212715376833),(1801,136903560699928),(1802,981897982155882520),(1803,4612122914324513988628),(1804,12986944728737324982289),(1805,8560068465856640852101),(1806,140754468831459),(1807,14020088508101866037301),(1808,136903425425432),(1809,4612122919272651685917),(1810,1116979029519540358),(1811,1085493418036633764),(1812,2515281262251981731506388558430236),(1813,968389931113570457),(1814,8707908163811694452869),(1815,8560329705974398263431),(1816,309519165702428380786294431785),(1817,963883583378350217),(1818,564568365803740094410720092185),(1819,89464348029142593159110664),(1820,12839492374438441771036),(1821,968378385771577497),(1822,968374537145335961),(1823,10330559516384411435016),(1824,8191322751510859006102),(1825,8191322751510859006111),(1826,89464347903039054343864345),(1827,62870046285209169761992837),(1828,1035941177416278183),(1829,8782540869556344792471200375939080),(1830,4612122914324849532953),(1831,89471357805394803795492870),(1832,64079820763143628618113170),(1833,7822243745500931227794),(1834,89464680084040120937947153),(1835,76472970819353782246613160),(1836,15089733919008555704326),(1837,9335065917328814489628),(1838,89464680084053315413131272),(1839,57430876234641815261855886),(1840,8560329705973257527431),(1841,869295345343234198),(1842,6003850754157854623380473691291652),(1843,1720437186371239983),(1844,59847953106111429574983815),(1845,14610330271413866733609),(1846,119688268305299409180672066),(1847,9335079443514820132892),(1848,1387177408666705956),(1849,8302030215556687446044),(1850,386605299501656585157741767432309592686596),(1851,1085497268072390852),(1852,626467786025566774630070681732),(1853,981897982156111924),(1854,111225344855152482161532969),(1855,3910993502291739598854),(1856,119860593524918),(1857,126458468614348),(1858,12101532538946816909380),(1859,1085493419445690537),(1860,9445602261084029599904),(1861,819754098429173781),(1862,6641539518845151330325),(1863,14905446628856040955950),(1864,8264952076524132671509),(1865,76473745654668520741642337),(1866,8855247886883912065045),(1867,810733705034899477),(1868,8412526029114077519893),(1869,107599010140684363212816420),(1870,1040457421158785193),(1871,9187518997881305768086),(1872,1040432130579177619),(1873,17614096554156082120668585983861948447),(1874,125906363785385),(1875,860288145685758111),(1876,1117012568047149199),(1877,981897982155915292),(1878,6678405983748827086872),(1879,571983613147682113632968146996),(1880,69823804943402543954854023),(1881,869299743725289634),(1882,1040432131384615062),(1883,76473450434700800018735264),(1884,1040435979809603753),(1885,12282405027),(1886,76472859994753809337565343),(1887,15089819494548301324294),(1888,824254950418931862),(1889,8855477612800871088297),(1890,13577312604388730609711),(1891,616563963369094323335022846103),(1892,7084198277837396090905),(1893,633901773564495342406030581917),(1894,77378373722800370482389145),(1895,1116993323573371012),(1896,71637415128336662732808358),(1897,8855482117502895767718),(1898,1116978479696093205),(1899,279807698175895012607363776544),(1900,8264843990133075779605),(1901,140754200354985),(1902,9335097462319832473769),(1903,4888635188480499354405059534512278),(1904,8892344059559316570269),(1905,1117016417277452433),(1906,1117016417612955807),(1907,1116985626589282441),(1908,106394622611929981703127072),(1909,9445872502353861918882),(1910,869299193499590801),(1911,574473397570472579475550011524),(1912,99516809453721),(1913,3023169),(1914,13577312604388730724400),(1915,5111761501465225093730987721425028),(1916,279805883643345844957060694033),(1917,77379554359464781218594973),(1918,75264155630643656852258966),(1919,7342628397935618048132),(1920,279808000481105357465559973932),(1921,2535563671855448907461402672087084),(1922,12987016787981905371153),(1923,77680605177708426292412578),(1924,2150098845719631791801134055735300),(1925,34154847921514998585786385),(1926,6752310067929776644246),(1927,1535745066797269000),(1928,140754200338601),(1929,66499000473372251483439244),(1930,127555161366691),(1931,76473450488728050145239202),(1932,8855477612800871047318),(1933,4169401061503622438929),(1934,9445602261084499443874),(1935,9187519006127643050119),(1936,279807698323500492044639010848),(1937,9445872497404247556256),(1938,30528956037008634526957641),(1939,99135754568056224505733137),(1940,136905372803172),(1941,10330613552982870097937),(1942,1121523316176773159),(1943,6003873049170144345216839091027974),(1944,1950114167545733140),(1945,1535783001827647508),(1946,8818584112559025389730),(1947,6862963503626974257287),(1948,74959156637158852818018335),(1949,2292187139941215097370564656316460),(1950,1117024664284897353),(1951,8560320698774204096645),(1952,8560329707621518287023),(1953,7121303500598176719010),(1954,53171412006145085557749886066492489732),(1955,77380587534781986460991645),(1956,9445872508950931685538),(1957,28412671639275495575904288),(1958,614084758006465190030046634132),(1959,71335183677961894102442152),(1960,139104060399773),(1961,626473528865958842727098843298),(1962,549700692145365843807275499662),(1963,62569327476838052316414088),(1964,4868293345967529398097962876371080),(1965,1040432130780553366),(1966,257511174986999933356833144849),(1967,1873533183275270192),(1968,6715326472051050946608),(1969,240188780329932567419241570324),(1970,279803768023161519357078741012),(1971,111229919670200760267186217),(1972,1153060607593390253),(1973,77380587498742194661343394),(1974,8523220018653901873302),(1975,42041541452770861791971978035911262340),(1976,9335097462319832473733),(1977,1000352269977598010409617891360),(1978,77380587539285585618550941),(1979,9335083938325132976273),(1980,29319919473864323226796049),(1981,2292162368747832821461460438949908),(1982,42041541452770861791985488834793373828),(1983,10330505479785952739345),(1984,1130507972356915350),(1985,10330469431197724491796),(1986,67103463518288104782012566),(1987,702645111263600673),(1988,8560226109437932765193),(1989,77379554490089513927573649),(1990,1000289707808124493122297569312),(1991,626470203840285498540880658594),(1992,15089945617330784911409),(1993,124807321936022),(1994,6752323566082126479384),(1995,140754468757724),(1996,8855477612801408032937),(1997,8412526037910505988148),(1998,1878056573507805204),(1999,17614096554156082120668583234478899241),(2000,1265567024185417748),(2001,1589788262325731348),(2002,29319919473846178935914516),(2003,77378373722791020270460952),(2004,1153060608667197597),(2005,279803768797938268057018507284),(2006,69291141344005640307020583086078631956),(2007,2292174757820739162940198124306436),(2008,12282257558),(2009,8523233532201361793186),(2010,855786745819873430),(2011,8117526747124300128389),(2012,67103020796430335752716433),(2013,68009715161141307633746065),(2014,67405252188283597323616392),(2015,512564606734553706001419346056),(2016,1139547610426122409),(2017,8523413689382341042342),(2018,1387144422915022873),(2019,574474000446768720772995268740),(2020,4706091014078297540169694620868744),(2021,76473450434700800018342033),(2022,89464347903048400192700433),(2023,1031444175731146949),(2024,896320791733649543),(2025,1000352269719303060980098236441),(2026,122113314174702019414401056),(2027,62870046294216368882516103),(2028,8523265057398753345686),(2029,76473450290564168848580770),(2030,1117002668414541833),(2031,19647000085756718019190792),(2032,1153060609606721693),(2033,633901773859769369270167445601),(2034,30527775260712291088408584),(2035,67102725648525156399890567),(2036,123314344747334449559576642),(2037,1035913686403522593),(2038,12986944719391476154397),(2039,1441187618040913952),(2040,1040435979809603719),(2041,5903647236803349586055),(2042,1044961022799651021),(2043,594281345004146902877802709192),(2044,141304224686144),(2045,64381978300462753186365464),(2046,30527775260716140184469533),(2047,15385147562959034818633),(2048,5111692159895517676365050385891464),(2049,4612172442924828844057),(2050,8782540869556344792471200375971848),(2051,14429659243),(2052,1843307),(2053,2553727998476806579068016526637708103953621012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687977 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc1d4838118b5 0x8bc4a888df140e 0x402c23b8217045a 0x18f453c8a91131e) (w 0x11de4e989b5024a 0x402e5718d431c19 0x2c1454a87bf151a 0x281c1178e4d030e)) (q (w 0x5d42b987231a9e 0x11dc2f585f512a2 0x293c092863d14f2 0x274c4da80810af2) (w 0x19fc57344779522 0x33ee67d87211506 0x33ea806c2a11505 0x145c7d2500f82ea))) (q (q (w 0x382454a8993151a 0x5542bc8a4f024a 0x254410b85f519f6 0x274c34c8477201e) (w 0x2f3c53c44779522 0x2a0c4358e0f172a 0x264c54685170c3e 0x15e45278e09152a)) (q (w 0x40347214cfb8d32 0x3e962f585f512a2 0x24b4503817517bd 0x85c111822f12a2) (w 0x33ee4c78fa519f6 0x17ac2dc8517176d 0x1d942b98a95151a 0x353c62387230eb6)))) (q (q (q (w 0x254446f8a0702ea 0x1a6410b822d045e 0x383454a4fa5931e 0x2a342ab85ad0b72) (w 0x1f0c5718c9d18be 0x29e47d281870f7e 0x15e452781250c7a 0x11dc67d89b50102)) (q (w 0x31a223bca9113a6 0x1efa634c1250d32 0x18f40c38a792016 0x28f44c989b50102) (w 0x33ee4e98a4f024a 0x26d47608ec31505 0x21ac53c8b9518be 0x2abe5468bfd155e))) (q (q (w 0x23826c6c6891b19 0x3632470c6990cc6 0x3744da4d8d9d82 0x24b44708a791b1a) (w 0x145c55785ad0b76 0x31a454a8cfb151a 0x5d42bc8a4f024a 0x274c4c785f512a2)) (q (w 0x2a3206ec45b147a 0x26d470680810ef6 0x3e642b783ac8ef7 0x23864c98a830542) (w 0x2a3452787571fc5 0x2e540c38c5f024a 0x21cc4358a830f8e 0x1dec04085ad0c36))))) (q (q (q (q (w 0x116c4e988e1136a 0x38242bc8a4e8ef7 0x1a643bd8a9511c3 0x238634c88e08ef7) (w 0x1dfa496c57919f5 0x145c331861f10a2 0x238454a892d151a 0x28f406e877b14f2)) (q (w 0x13e427685e681bb 0x19c72488451a3e 0xeb41c18381015e 0x281c0ba83f71a9e) (w 0x8b4117895111be 0x11dc06e820b042e 0x19e548898f147a 0x19a06ec1250301))) (q (q (w 0x29b41648a910b06 0x297c80389072012 0xf6c5ff42c993de 0x1d8c54d44778b82) (w 0x19a43cb45e794ea 0x12f625e86b48ef7 0x11c23bfc2310c3d 0xeac36e856f1866)) (q (w 0x18fa422c6590cb6 0x3bcc37d48518cca 0x55c0ac878691bf 0xbfc0dd48e18936) (w 0x2cac5e341bb872a 0x24b66258558920f 0x254611582151185 0x172e3b085cb0531)))) (q (q (q (w 0xddc4c7cc2d074d 0xa14759841707a2 0x23ac62e837b0ec2 0x15d452a43779d76) (w 0x29924dac57f07a3 0x26d64da8a470b12 0xb12503c57f14a9 0x9b404088370626)) (q (w 0x394c0b78e62947b 0x6a24afc37b12be 0x5bc1d4810d07e2 0x2a220d4c3830a92) (w 0x297e6fa8a4f8afe 0x1c74536c6290e99 0x1d847448a5f14f3 0x1d845368e8894bf))) (q (q (w 0x290c21a8cc094db 0x327453f88e51532 0x129404b817f0f86 0xb34330806b12e2) (w 0x1b24365830b1da2 0xe9431487511e92 0x2c0420b83f51d66 0x15fc2e58a6d0e5a)) (q (w 0x3064744820b11d6 0x5dc0aa87611df6 0x3af43b08efb0352 0xb520d4ca5f0b96) (w 0x6a21d2cc65013a 0x1d8477d895f029a 0x15fc4cc89b50a9e 0x29720a6c57f121a)))))) (q (q (q (q (q (w 0x5360a68a651f82 0x30b420c8a79074d 0x345a0d4c76107ea 0x1d8420b84190c52) (w 0x1b2452d41a98352 0x272a4afc7511f3a 0x1d444af86c91cae 0x2b8c6a189ad0ec2)) (q (w 0x6a475981870f7e 0x23fc4d6858f17ce 0x6a64da897d029a 0x43c0928b211395) (w 0x192418484a292bf 0x257c0d48a6494bf 0x396a0d4c9b511fe 0x84c10f894907ee))) (q (q (w 0x23fc0d488eb11ae 0x39cc79141a992fa 0x1ccc1058213043e 0x6b2109c3f70ec2) (w 0xc3407fc1cf01fe 0x9347ba8f4912e6 0x257e3b085d9151e 0x1d843a886c91f59)) (q (w 0x3e744ec49739d66 0x1b241858a7f18ba 0x2764132839094db 0x10d453f83770c9a) (w 0x1d2c38c857d1486 0x16b4687842f14da 0x61c3df8b2512e6 0x84c2bf895f1daa)))) (q (q (q (w 0x5344da85cb0ec2 0x3acc1f883f70352 0x3452109c07b07ea 0x16b42ec8933043e) (w 0x345a2e5c12500f6 0x1d3420b871d131e 0x105a4afc2130ec2 0x27641bb883f1652)) (q (w 0x26d43b0895f0b96 0x15fc4728213029a 0x49431e42138352 0x2664475821286ef) (w 0x5344dd81a90afe 0x290a0a6c1a90afe 0x172e33382138afa 0x6a42bf814d1219))) (q (q (w 0x197c12f8fb2829b 0x160453241a98c5a 0x5360a687618b22 0x257e2c388eb93ea) (w 0x25ce2f886d50ea9 0x48c0c380290aa9 0x21a457188730f8e 0xcf41e986a0936b)) (q (w 0x3b3c1d746a1845e 0x2c042004a6d86f6 0xeb41d583210702 0x2a3e3b9875094f3) (w 0x2abe31686710cad 0x1ff2594c72d1c01 0x4325f3c3390676 0x31a62a4838302de))))) (q (q (q (q (w 0xd0234ac51b0d29 0x1d945f84cc182fa 0x33ee1e6811697e3 0x27821c9c3931161) (w 0x19c43254d1587b6 0x234419687cc9a87 0x45a6c6c2e3054e 0xe041ad4e01879e)) (q (w 0x394e28c8b9a9c1b 0x5e272bc3cf080d 0x32ac20f4e5b81fa 0x1f92739c24d0832) (w 0x43c5904e898456 0x37aa75ec1871d77 0xd8c7534deb8cfe 0xdc5d54ec198ca))) (q (q (w 0x127426282dc9757 0x31cc04a8fc685bb 0x31ce75082a105a6 0x28fa761cf431551) (w 0x312c4e3899f1f36 0x98c32d4ecf9392 0x1a0c69a4ed184be 0x98c12f865e9a6b)) (q (w 0x6c63a88989de7 0x25f463ac0170022 0x3d0e1a3884a9df7 0x2e62476cefb11d9) (w 0x5c4b14b998d76 0x17ea4b1c26304be 0x974324445388a6 0x4646cf45fb84c6)))) (q (q (q (w 0x3bee2878b0c9b3f 0x111a0d5c1ab0401 0x806131825d0d0a 0x572223c4ed08e5) (w 0x1eda0aec26304ba 0x2bac6f24fa580a6 0x1abe35787969bcb 0xd1c62f8dcb0819)) (q (w 0x7f45424dcb845e 0x3d0e7a186ae9f5b 0x5c00d80111139 0x116c6e5884a9f67) (w 0x6c32c865f0cfe 0x98c12f80170022 0x19fc7a14dcb91da 0x5c008801b0cc2))) (q (q (w 0x3b427a1c8ed045e 0x372c3698f430f76 0x266417486eb1f66 0x22646dd89389b97) (w 0x44130801b07d2 0x23e41ef825f002e 0x372c00b801b0022 0x116c62f884a84c3)) (q (w 0x262432c8ef30cfe 0x2b2c5ca87550da6 0x85c30f886710d6 0x98c12f8c751142) (w 0x250c2fa83df0a2e 0x9844b4859b07ee 0x5c00888991332 0x197a130c97d0036))))))) (q (q (q (q (q (q (w 0x3ffc6df459b974e 0x185a49cc5170b72 0x19f476947a38f46 0xba4131825f1312) (w 0x4400d86eb145e 0x9861308975002e 0x36c2174cb2512f5 0x25f25d3c22f068e)) (q (w 0x98613089810afe 0x115426884c501e9 0x36fe24e86e698eb 0xeba489c22b1225) (w 0x28ba6e5c17507ee 0x6c008801704c2 0x9860ba8cc8802f 0x28ba779c57f145d))) (q (q (w 0x3ece70a8f438b0e 0x12ac77987c9045e 0x3bce00b849f094a 0x19fc42c87b51095) (w 0x22743698b97155e 0x21ac5658b950eaa 0x219428b861f10ce 0x17d42c1857910be)) (q (w 0x3bcc00b8429085a 0x3f1a557c94307d2 0x401e44e8fe38cfe 0x2abc804c57f0f91) (w 0x5c24f84a50956 0x401e00b9006955f 0x2b440c281151f49 0x2047d5866918be)))) (q (q (q (w 0x401c42583471b06 0x21ac3e387ef172a 0x219428b861f10e6 0x160c2bc87c910be) (w 0x5d42b9857f0bd6 0x12ac2108aaf03aa 0x10ac24f84a50852 0x195a210cef3002e)) (q (w 0x1d54369889d0cfe 0x2abe00b8429085a 0x3ecc51784211131 0x5c25584a5093e) (w 0x45409187828843 0x3e963388a2e9de7 0x196c32b832b0dcd 0x49459088b49f67))) (q (q (w 0x401e087857910ca 0xc14398875b082d 0x20fc3928d1d072e 0x31c441b500b86f6) (w 0x204803900b116a 0x212c517867d10be 0x10ac14a88990542 0x127c255842116ba)) (q (w 0x21647a188a107be 0x10a42528fb31f4a 0x401e375842d002e 0x145c2fa81251115) (w 0x10743e488650416 0x250c393857f0af2 0x217c1d6808102ea 0x12ac2108b5d0cfa))))) (q (q (q (q (w 0x381c7d983df093e 0x10b421490070cbe 0x212c3758017094a 0x10765178f431142) (w 0x5c20e8fe3145d 0x15fc71a441d9132 0x22d4517867f1096 0x10a47d98fa5083a)) (q (w 0x3d0c45086eb085a 0x5c25584a5093e 0x20471f441d913a 0x30dc3da88588f93) (w 0x2abc44e86d31096 0x21ac5658b950eaa 0x219428b861f10ce 0x85c2c1857910be))) (q (q (w 0x5d445089430bea 0x231a20ec41d02d2 0x2f7c4258c1318b6 0xe0409280b71d56) (w 0xfdc6a98d4f116a 0x17ac30688a110ca 0x10742b985870af2 0x2d7421584290c1e)) (q (w 0x127c25584a50842 0x12ac2529009002e 0x28bc44c8017093e 0x198c21a855a883b) (w 0x12ac20e8dd68ab7 0x212e00b849f094a 0x217e7028c530c99 0x2f1c31f838b0e71)))) (q (q (q (w 0x10d45718ab51572 0x22d61828cc29143 0x197c32b82a10d2d 0x6140178186918f) (w 0x26647538a6c805f 0x29b66418ba89287 0x341426d804b1b91 0x16dc2d78517179e)) (q (w 0x4fc47c4aaf886a 0x59c47c4b5d8266 0x2c94693415f82be 0x314e0448fd697bf) (w 0x88439e8b7d1a59 0x13dc388473d87aa 0x1f9611887e49907 0x1882584c0871611))) (q (q (w 0x33ba661c50f0b7a 0x8847ef4d2788d2 0x3d427980ea9b93 0x2e826ebc24909e7) (w 0x1af43234e058eca 0x211a71fc6831c6b 0x3843f24847879e 0xe0417940e18a32)) (q (w 0xccc20f47e59cc6 0x1fbc0c382c50416 0x13c0c24eab8f8e 0x17440094f4380e2) (w 0x2b6420a4fa58bba 0x3f408181c89fbf 0x168e2d181ac9fc7 0x188430d84dd0a3d)))))) (q (q (q (q (q (w 0x147e1198d5c89bb 0x115401d803f03a5 0x35763a787190c9a 0x350a41dc5071075) (w 0x181c7e74d438c5a 0x20425f843ea00f 0x7042aa8d8900de 0x1f4c59e8d29030e)) (q (w 0xa2a21fc11f0f8a 0x8646b744bf955a 0x2c346e88dbc8fa7 0x17bc2878505107a) (w 0x21cc6bd87410c42 0x1f143e38ab9103e 0x1ad2694c5b90f7e 0x306c17c87371ab2))) (q (q (w 0x16e428785170a0a 0xbe655c8ae3110a 0x20843a083e10819 0x374417c862110e6) (w 0xbe62dc8ab91af6 0x21a431085ef1fd1 0x5643c1878705f2 0x2e8c6b28d831952)) (q (w 0xbe62dc822f1a52 0x271c3a0c5831395 0x3fbc0fe87f89a53 0x6e422f80128ff3) (w 0x187c5518ca88373 0xf541f48b7e88bf 0x35be36a8f029ab3 0x39ea672c08119c9)))) (q (q (q (w 0x9244654d7b8ba6 0x39ee2c388f09b7b 0x55406d4fe9845e 0x36343dd87cca013) (w 0x17d405f500b8ade 0x3ae40ba83df127a 0x197439086d31bea 0x26fc150900b15ce)) (q (w 0x3f044e08fe90cfe 0x145c4e589d113b6 0x2b4a806cd2913ae 0x16ec6838c2f085e) (w 0x276c4c9900c95a7 0x276c7878ad2a01b 0x40344cf8d290102 0x5f474b86eb0446))) (q (q (w 0xffc4eb4ad39232 0x5f474b85bb15a6 0x40344cf8d290102 0x272a569c9190446) (w 0x15e44e44f0f8af2 0x272c73d89cb15a6 0x39ee60b89ce95a7 0x39ec807cf0f1391)) (q (w 0x21a43698ae3186e 0x267c33486211576 0x34a44eb8517201a 0x40465718c169cf7) (w 0xd1c4e58fe91cf5 0x39ee806899f13ae 0x2b442a88f43005d 0x2041178a3f030e))))) (q (q (q (q (w 0x145c33489c311e2 0x1fbc3e3899f068e 0x161c44a8b951136 0x2b4c0d789cb1b9e) (w 0x267c69485170cd2 0x1cc22e402fa01a 0x145c3348bcf1a0a 0x3fa67f489caa027)) (q (w 0x20844368abd0c3d 0x404a55ec839193a 0x16dc62587f71052 0x11d44e989c30b5e) (w 0x3fa455e900f139e 0xbc36986d5186e 0xd1c69485171cf6 0xbe806899f13ae))) (q (q (w 0xa5431c8ca10585 0x1c5432e86a50666 0x35ea31cc6770e1a 0x1b7436f8f490bc2) (w 0x37e4017470d92c2 0x140c767402f93b6 0x2f4c22d88310c72 0x3e5c35285ad18a2)) (q (w 0x3e6c6258b971c3a 0x32d438689c9139e 0x2b4c23a8e930cee 0x1d6c2c388f10102) (w 0x272c4ed802f1382 0x18e6806899f1a52 0x16b4087824912ed 0x24545e9892d1196)))) (q (q (q (w 0x1c3657189d708ea 0x1a943a885ad17a5 0x3b3c62588310e1a 0x2b4c23a85791392) (w 0x27043ad858711e2 0x267c4e589db005e 0x18e44eb8517201a 0x27043ad8c3f1a52)) (q (w 0xbe4e889db005e 0x273431cc57f1395 0x171439e402f805e 0x1c5660e8c2e8e1b) (w 0x37ba39ec8331cf9 0x133c5d547f78b5a 0x24b614086490c96 0x2fa4571842f0aa5))) (q (q (w 0x185c4e786a510d2 0xbc2dc8939176e 0x185a49cc9d10a2e 0x105a4e1c5b91776) (w 0x24e44e449db9c1a 0x2af66cb89d89273 0x2762569cd2913b1 0x303c48c4bab9e1e)) (q (w 0x23c41c08ce506b6 0x272c49e85871aa2 0x267c3b289610bea 0x26fc7028c4b157a) (w 0x11d45d589c913b2 0x14646de8bf09777 0x20467280d51232 0xbc2dc899f12c2)))))))) (q (q (q (q (q (q (q (w 0x38146258abd1f36 0x2eac4e489d9137e 0x23c206acbbb08ea 0x34a44ec80d503c6) (w 0xad410340d593b2 0x2bc72484a709f2 0x5d439183ad0ae6 0x17d449e8d5107ee)) (q (w 0x275c2bc89390bd6 0x11d44ec89bf01aa 0x273206acad31396 0x3564ec80d50afe) (w 0x2c0c39285a90e61 0x35606a89ca856b 0x185a4cfc3f11f69 0xe140864abd8a1a))) (q (q (w 0x2b4e35e8e76821b 0x3e8c3104b039f9e 0x2eee0ba85729757 0x307603c80711849) (w 0x312e0ba82370405 0x1c6c3a787010e99 0x1d52628c71f1b26 0x187a650c5f507d2)) (q (w 0x15ca694c5f5042e 0x196a6bdc7230746 0x118c31686730656 0x37da372c6e50dce) (w 0x2d344684d93893a 0x111405984d6969b 0x2cb61b88b2c888b 0x3f5a693c66f1a4d)))) (q (q (q (w 0x12c22e4dbd810a 0x9826f7c4810912 0x141430b4261846a 0x5bc1d546178be2) (w 0x69c69c4df78706 0x34e62fa8d98834f 0x3c4a61cc5d11871 0x386c76f4d998ba2)) (q (w 0x362a706c2a10cf6 0x3040784d8b845a 0x31266248d1e9c37 0x365270ec57913b1) (w 0x1414379445188a2 0x21a45718be28de7 0x39ee19686e69c93 0x3a4e31686751db9))) (q (q (w 0x134601d84d108a9 0xe9a767cae3178d 0x20545e14edd8e3a 0x205613e82a10cfe) (w 0x3f44328177148d 0x317413e8eb51bd2 0x314a1b9c3730642 0xfcc72f48658a5e)) (q (w 0x29425e1c2351a3e 0xd1c6e782c30da6 0x23fc08e892494a3 0x8a47114c539396) (w 0x397e0ba8df49c47 0x3c260ab81591e11 0x3c3e0ab81591849 0xeba789c4671cc1))))) (q (q (q (q (w 0xa9c4378f9b865a 0x3ed60808b209f47 0xee459080fd1551 0xdec3168fb50e4a) (w 0xa9c63682f29f6b 0xeaa7f4cfb50036 0x40367f4837b01fa 0xbca807c2850739)) (q (w 0x1964806900f17ee 0x18b400d8fb51fd2 0x285c666401b86f6 0x26527dac2891e7e) (w 0x3fa612e80171732 0x30cc32d500d933a 0x23e41bd862d0556 0xdec3168fb50036))) (q (q (w 0x265410089629867 0x38d400c4201802e 0xee439285431f9e 0x19542388065075e) (w 0x37545b682f306f6 0x1b7461982010c5a 0x192c63c84268773 0x195414488f88cab)) (q (w 0x6c1dc865b0556 0xee661982010c5a 0xaac21482890ca9 0x6c31686590cae) (w 0x21fa4b1cc330402 0x19541448e359096 0x1947d187ba9f6b 0x18b47da82ab0cb6)))) (q (q (q (w 0x30cc100801b06f6 0x3cfc47c4c3392c6 0x258c61983b91e26 0x28ba1dcc01b0c5a) (w 0x195c4b1c7010e52 0xa246d084290c8e 0x18b400d86551f6a 0x1c0439489988cab)) (q (w 0x5c4ca85fb0cb2 0x97e316865504be 0xe722fdc46f1cc1 0x1956213803f1b42) (w 0xa2420e896310fd 0x3b4432a864b0c8e 0x17ec00d837b0cae 0xe7232ac62d0772))) (q (q (w 0xdec2148289142e 0x18b42fd825f0036 0x6e1dc865508c6 0x4412e815d1afd) (w 0x97c32a84630036 0x6e31683b90bf6 0x2e320aec0171329 0x2e14722425f8a8e)) (q (w 0x290c4ab834705e2 0xee6506890d1376 0xdec6fb88071dfd 0x6c328866f02ba) (w 0x258e3388a648cab 0x35e232ac6550036 0x61a5c2c1a10bfe 0x107443f4b05960a)))))) (q (q (q (q (q (w 0x21fe27d8e7a883b 0xaac2b9865f075e 0x5246664b8d82ee 0x107409c8b209867) (w 0x18b42a08b8d1866 0x195400d866f06f6 0x6a41538f9a883b 0x19bc0ae837b05e6)) (q (w 0x29920d4c6550036 0x107600d8671083a 0x2e3639884a70dcd 0x298a619c5db0e9d) (w 0x3aca666c9ad1cba 0x59c6634d7f98da 0xdec6bf8ff09cbb 0x398600d866f02ba))) (q (q (w 0x19bc0ae8d7f1551 0x201c71a4ed18036 0x2c847308ed101fa 0x398600d866f06f6) (w 0x31a2768c177198d 0x38d279fc549056a 0x19bc1bd85a71cba 0x18b479f45a78036)) (q (w 0x4cc2d34f3f86f6 0x7e61bd81f88b4f 0x3e6e09a81431c69 0x258a2d3c5a71641) (w 0xee24b1c01b1e7e 0xa1471a82ab1286 0x19cc33082650512 0x19d42d3866f1532)))) (q (q (q (w 0xa16730801b0ce2 0xee61bd8963073a 0x258e17882151935 0x3b435284d10c99) (w 0x92c02b805d0df2 0x197c5398f9b0da6 0x140c28b82651266 0x39143c688e5052a)) (q (w 0x207c34a8ad114a2 0x1f143ba8c9d0aba 0x18b40aa81830f86 0x26ec0408a99068e) (w 0x101a02ec10f1486 0x1b4c1ef86f91a8a 0x2b4414a865f075e 0x2b8c3ba855d103e))) (q (q (w 0xdec3df87c30f8a 0x101e0878a99068e 0x127407884551169 0x250c37381470156) (w 0x3e6c15580c10cbe 0x255c4998f6d0286 0x82c10a822111ca 0x17420381871efe)) (q (w 0x243404083b9021e 0x290c5068a9d0b4e 0xdec3168a551376 0x19c433786730cc2) (w 0x107432a801b0cea 0x12746ae405d9cc2 0x250c2ec86e70d92 0x854117895714e6))))) (q (q (q (q (w 0xdec1d7832d0416 0x101e0408b048773 0xa1415583b90cbd 0x24cc1bf81431f36) (w 0x101c10a822112ae 0x19541bd862d021e 0x2a6452186751376 0x29947308a0d0cde)) (q (w 0x19c42d3890d00ba 0xee600d8673083a 0xe7439285490509 0xee480781a90e5a) (w 0x174532837b0c5a 0x255a02ec01b0ce2 0x1740aa817512c6 0xd1c4868a650102))) (q (q (w 0x290c54c8a0d0b4e 0x19c433786731376 0x6e730801b0cea 0xa341618cd919e1) (w 0x6a644484bc80bb 0x3fea142c3810775 0x1284305439d8272 0x2c9c5cc43b9893a)) (q (w 0x3fca20ec6bb1cee 0x1a14324416182c2 0x2654131825d0d76 0x16c46e94017802e) (w 0x98e6dc861b0c3e 0x3d22d3c19f0409 0x5a40af460b9892 0x69e1c281a682bf)))) (q (q (q (w 0xe7232ac3f51669 0x9145e2439d8282 0x1a561208fba8d0b 0x3f6a3c6c5d91a21) (w 0xfcc5944835906a 0x22263378cee87e7 0x3daa2a1c5431871 0x1d7c0fd49438bc2)) (q (w 0x258e3af8f4883f7 0x312a4cac75f1d95 0x1a6c6e34a5187ee 0x2b4611a8cc88d37) (w 0xb72582c769113d 0x4470642dd899e 0x2c9e1248c488023 0x18ca594c3451eb9))) (q (q (w 0x3ec453c4633868a 0xb7e16f8be694f3 0x6ca070c23101c1 0x199c31b41b385be) (w 0x18de0928b1885bf 0x33a59ac665191d 0x2f1607a80ed0646 0x3c4c2148105074d)) (q (w 0x383c78c82a11f32 0x2ee2082c15d0c5a 0x38d25dcc3cf0aa2 0x2b4a5f3c383167e) (w 0xe0c2a544438886 0x30e62178f888a97 0x38d2624c5270a01 0x9fc7774c4b8026))))))) (q (q (q (q (q (q (w 0x296a647c62d1d3a 0x143c53d4c9b8afe 0x61c76c8a4894f7 0xd2446c85790492) (w 0x160c51b808115be 0x82c3f787c71202 0x19cc224864a9993 0x18b43398ae899b3)) (q (w 0x33be09f839e95d3 0x73a432c0ad10c9 0x344656c8cf18156 0x35e26a2cc1d0fe9) (w 0x293c52e4d5d833a 0x371e74382f29af3 0x371a6e9c177075d 0x3e126e3c7210702))) (q (q (w 0x3f2475c4e0d8466 0x5ee0078bad02f6 0x38da730c125178d 0x1cf43da4e378cce) (w 0x3b2e2bf8a668e7b 0x3eca638cc711c6d 0x2f5c1784ed988e2 0x5540ba8959042a)) (q (w 0x6842e685aa92b3 0xa845e088448b57 0x2f048058e32908b 0x2b9c580852309ee) (w 0xa843908381158e 0x12740068ef689ef 0x2c063168fb3055a 0x127425385e30399)))) (q (q (q (w 0x3c661a28df09ddf 0x3aa79fc5ad0d09 0x17c1b480ab00b2 0xeac4318ea7055e) (w 0x218e390862d1f26 0x3d46d088a505b9 0x3d3c3248cdb0a3e 0x133c26683b9098a)) (q (w 0x218c69a84d108aa 0x21e426942dd979a 0x29d47658a9c8773 0x4fc0998efe899f) (w 0x8ec0b0486386f6 0x299c2c38a9c82c3 0x3d761bd83aa914b 0x1efa7b5c58714cd))) (q (q (w 0x3e260c38f859d9e 0x3ed62da85c30a41 0x12e27ddc14d13cd 0xa8467144b99d7e) (w 0x2a960408aa499c7 0x1ce270ece1d1391 0x36061e283e31b02 0xf826bec22f1af9)) (q (w 0x16e470e43e19746 0x2e245ed8d429c3b 0xb0c722829504ca 0x2f6e0408b95175e) (w 0x2d4a1aec36906b9 0xbc48c8a1b1d2e 0xba48cc0d51382 0x286e31c89cd1c3a))))) (q (q (q (q (w 0x1aca5a9caa11ca9 0x11961e9833d08ca 0x1b4c6e78bdb1129 0x19a41a38517186e) (w 0x154c3fd81a88d67 0x1b4c3aa83e7182e 0x19dc5718acb172e 0x21a443383c507a6)) (q (w 0x1e547048bff13ae 0x273411789d31272 0x272406a89c10c72 0x2fcc4e741a9805e) (w 0x2ae460b85530e6e 0x15e44e48a1b15c6 0x328c32443d3805e 0x3aba49cc6bf1d0e))) (q (q (w 0x1a941878ca3006a 0x3d449c89cf0d3e 0x98411a83690156 0x146433b88cb0bf6) (w 0x31646be89d70a06 0x26fc0ba83d310d2 0x3544e089611232 0x24f42f5802f1392)) (q (w 0x15e450d81a90bea 0x27344e388f11396 0xf4c43441a98c72 0x18e44e6822f0f2a) (w 0x15e44e480d51382 0x2ac45dd402f805e 0x17d449e89bf02ea 0x18e44e6802f0bd6)))) (q (q (q (w 0x6a44e5871f0e42 0x27440f188f1138e 0x35613c8e02805f 0x1f3a017c741005d) (w 0xdc71641a98156 0x6140ac8ebe83c7 0x126c60d8c1d030e 0x17bc53d86f31aca)) (q (w 0x14dc66543d3842e 0xbc4ec463986e2 0x1d0627c892e805f 0x315a3e7cb0b1a31) (w 0x16ec52b48cb8976 0x18243038b9e91e3 0x24be75389ea9233 0x296a3f4c5d10fd1))) (q (q (w 0x32c248cc0ad1232 0xbcc42c872f070a 0x31c06280c1173e 0x29c05680ab130a) (w 0x21640b889ea9273 0x24e41028207033a 0x24bc48c80a7046a 0xc3a102c9850156)) (q (w 0x1b0426b485984ca 0x2b642d344d78a6a 0x29248ccd1f06ca 0xae18181b70056) (w 0x2961508f99074d 0x16e40dbce490c41 0x24be2c18a628607 0x24e61cc81331c69)))))) (q (q (q (q (q (w 0x160c5768bf114c5 0x29044ba8bf0927b 0x26a249ecb2f127a 0x28dc6cb8ba1000a) (w 0x37024b0c8fb0eca 0x27cc4f189758d16 0x24bc520493d927a 0x51409b8e34925f)) (q (w 0x26fe0928e16930b 0x23fa381c7031e9d 0x28d24e0c8fb0b06 0x17d46b449c78afe) (w 0x272e2bc8a349393 0x27364e588051465 0x2e843df8f9d1471 0x92451b88d31e56))) (q (q (w 0x4944e68921049a 0x26a43b289cb1466 0x37249ec93d1b2e 0x28ea4e5c1251f42) (w 0x24f649e8a451bf2 0x31ea4e6c58313cd 0x25d449e49cf824a 0x1ca249ecb2f1382)) (q (w 0x15fc4b0468b8d16 0x24f4017868b146a 0x1a2e4978b2f0eca 0x306a2d5c5ff0b55) (w 0x13f40ff45ff8bde 0x5bc71a492f8406 0x1a2c54c493d82ee 0x18e4ed806292c3)))) (q (q (q (w 0x25d60178c191ae9 0x270602c80570759 0x58c7ad83670829 0x20d43e7436787ee) (w 0x15846da47cf8ebe 0x1c6c2d483bd0aca 0xe0c6ff43bd83a2 0x16a6452890e8ac3)) (q (w 0x248a41ac28319dd 0xfba452c5b90b82 0x1b9a1f7c7f11026 0x112c36748138eca) (w 0x19c43168d430c92 0xe4e1c987aa8897 0xe445a28de51015 0x1d1c74087250212))) (q (q (w 0x42601786c70e86 0x2da2225c28b0895 0xb8c0a386e709fe 0x34b421f881e93a3) (w 0x395c5be87aa887f 0x275e35989a093a7 0x3a04175838704bd 0x341568ac90f76)) (q (w 0x279c3168f6f001e 0x1b9c17184a284bf 0x18b412f849d0d8e 0xab63388c0884bf) (w 0x2cea1c3cd6717f9 0x1d1e2d68747194a 0x1c9408483851e69 0x99414088990a92))))) (q (q (q (q (w 0x25945f48d430e86 0xab44ee8e8b045e 0x27cc28b89e511e6 0x1d5c12f8e2f1d26) (w 0x183c5cb8587187e 0x1ecc4f386710c5a 0x67c7b0410993c6 0xb4c16b82c70666)) (q (w 0x11544c881d1006e 0x134474986c70c8a 0x8d4265888a858f 0xe947fb806b01e2) (w 0x1b8c192832f05aa 0x246c16381b5053a 0x42421784d111ee 0x145c7498e2f0e8e))) (q (q (w 0x30fc3ab89f304be 0x1b4c30789651d16 0x2794338862d172e 0x23cc15689dd045e) (w 0x278c3d989e70b0e 0x24dc4eb89f28213 0x161c479862d0eae 0xab44ee89e313ce)) (q (w 0x1acc4f941098212 0x424394425f93ba 0x15fc4f341098ce2 0x424163c9e9055b) (w 0x1941034109939a 0x19163c588f28997 0x9fc01787479c9a 0x1d9438089dd0c92)))) (q (q (q (w 0xb1c5cb810913ee 0x9fe61f86710c5a 0x18b474e8789191d 0x161c74547898ce2) (w 0x148c0358e33184e 0x3ecc175829d08b6 0x278c28b85b91026 0x115424e842f13e6)) (q (w 0xb1c5cb8789139a 0x9fc61f892d13ee 0x19c4316810913ca 0x27dc3a389dc926f) (w 0x24b43c4802f058e 0x30fc338862d04fe 0x2f423a3c10913ca 0x24fc4f386210ade))) (q (q (w 0x17ac2fa832f15d6 0x204c7d98e7b115e 0x1a9424e8737176e 0x1d1c49b8be91752) (w 0x27cc4e689e30a2e 0x27942dc8c3f04fe 0xb1c5cb810913ee 0x103a13fc6710c5a)) (q (w 0x1ecc13f474791be 0x23cc12f89e284ff 0x268416385870b06 0x1c5c373425f84fe) (w 0x115424e84c51026 0x3d3c251804105c6 0x1a9462147898c8e 0x307c4ee82650f12))))))))) (q (q (q (q (q (q (q (q (w 0x27942dc8e8b1c9a 0x161c2c1857911e6 0x4244fb802f13ce 0x19c431682c7172e) (w 0x81c49f478984fe 0x39ec197820b042e 0x15ac2b787bb0e26 0x145c334845b1592)) (q (w 0x1ca43b289f31602 0xb1c5cb860f0212 0x2042bc86710c5a 0x161c479858313c6) (w 0x2b02389c27f1342 0x343c48d810f033e 0x3a04569842f19ca 0x2db4179837d1716))) (q (q (w 0x97c49f86dd0dbe 0x1c4c4ee822f05f2 0x23cc4f189e50102 0x277c2c385830af2) (w 0x4244fb89ef12ca 0x19c431682c7172e 0x279c3c4827f1342 0x97c2dc87ea84bf)) (q (w 0x426163810913ee 0x1fe458685051ec5 0x2ada12fc22f1fde 0x357c12f827f8782) (w 0x207c43984e514f6 0x1efc3e287c7164a 0x2041178125030e 0x3fbc7478fd484bf)))) (q (q (q (w 0x97c5ad8a56858f 0x299a1beca951462 0xbc1be8a450b06 0x21121bec9bd0036) (w 0x243c1be87139b8e 0x403461f87071ed6 0x18b43388dd5172e 0x1c1c78a871286fb)) (q (w 0x18b43388dd51e22 0xaac7e88c008e27 0x211c6d083df0f13 0x99400d802f0706) (w 0x388c2af8c308ff3 0x5ac0818c41128e 0x211a081c16f01fa 0x109c08183a907be))) (q (q (w 0x99470087f91e3e 0x191c3248a5f0082 0x18b45cb87130e02 0xbc1178e4d0ce2) (w 0x8d44a441038036 0x40c61f455f924a 0x25e42bc82008207 0xbc3388e4d0206)) (q (w 0x328c80041038036 0x806316864914be 0x1af413086071c29 0x22fc11a82010d7e) (w 0x17ec47488fb01c2 0x239c47f8e010b06 0x23b438186dd11de 0x2d6408788050a9e))))) (q (q (q (q (w 0xd0401783cf0b72 0x2e5c38981030036 0x8061be86710c5a 0xb7402081f3097d) (w 0x19242518b691292 0x380446b8ab30c8e 0x26b407087010e0a 0x161c5978c3f124a)) (q (w 0x2d6408782010b26 0xd042a785b9100a 0x1c4c381810311da 0x18b43388b970c1e) (w 0x6c017837d079e 0x7ce35989ac8207 0x183c100c771187d 0x243a081c1030806))) (q (q (w 0x3b1c74f42dd9ed6 0x18b45c686d086fb 0x6c22582e505c6 0x1ace36784a28897) (w 0x1b3e54d8e4d14a5 0x19c43168987172d 0x1c0e278853a8da3 0x2e5c38186d101dd)) (q (w 0x1b4630786710c5a 0x1bea367c6cf1215 0xd1c28e89131a6e 0x319c1f089488e0b) (w 0x249441087c7046a 0x1bec1e683cb1136 0x8bc1a38a190e8e 0xf86092870511ae)))) (q (q (q (w 0x1e4c7e28ba30abd 0x15622afca190f8e 0x108c60d855f10ae 0x3d641f085130a16) (w 0x2b2424780130b32 0x8423a84030c1e 0x1c1446b822f1432 0xf863698a47024a)) (q (w 0x125415385250dcd 0x1c1446b83e10cb6 0x26b447f8a47024a 0xa1c01a86a50b06) (w 0x112466c8be91bfa 0x2e745cb86d30c62 0xbc31681030ce2 0x372449243e18036))) (q (q (w 0x3bc078806b046a 0x2cec26086b88847 0x304c28e87050bda 0x37f4182842311ae) (w 0xbcc17a8be504ca 0x136427d84ff10aa 0x5ac7b686e7028e 0x8bc09287c11292)) (q (w 0x23fc5238a19068e 0x1b4c3168631135a 0x6c0178fe90e66 0x38d421785830706) (w 0x2e5c00d83e11cf2 0x18b43388f130206 0xf8459f810487c3 0x402c1be41058ce2)))))) (q (q (q (q (q (w 0x19c431682a11c1e 0x108e4a0900a87c3 0x20742ae8b1b0df5 0x23445c783df081a) (w 0x1b442b48af91eb6 0x1d0c1ba848f999e 0xec3248be50d4a 0x2e5c3698da1006e)) (q (w 0x16542fd8c3f0806 0x6c7b7800f0c1e 0x18b4338810307c2 0xd466f848e8983) (w 0x1a9436487431bfa 0x35ec2608be91a86 0xa9c24e84fb1ede 0x1654211865b1f66))) (q (q (w 0x2e5c369860f187e 0x40c20186710c5a 0x416082801b07c2 0xf84520825f1371) (w 0x160c00d802f1452 0x414531890b14a6 0x3df2082c1090592 0x36345f286e7050e)) (q (w 0x1f044a481631eb6 0xf844d68a63068e 0x6c08285930b0e 0x19c43168b970da6) (w 0x28d2082c1090206 0x23fc53183e103e6 0x4142c6858b0af2 0x4240818c210212)))) (q (q (q (w 0xe0c2a48cce8207 0x19c431685fb1b42 0x128439889ff020b 0x128c020845505ca) (w 0x30fc38086470c92 0x6c3168671172e 0x1c4c0ef8e05196a 0x40c338862d172e)) (q (w 0x27fa0f9c1091c0a 0x38140f9848f8b06 0x36fc5cb41f38206 0x3e2250c6710c5a) (w 0x27f45078ba90b72 0x130650589fb0a2e 0x19a42608f711edd 0x130650589fb1346))) (q (q (w 0x174105826f168d 0xa543e387ef030e 0x1bdc32d84ff1136 0x1a947b787bb0dce) (w 0x130425186b306ea 0x1b4c30784a10e06 0x27f4092862d172e 0x19a400d802f0a2e)) (q (w 0xf844d180811416 0x161c47a858313f6 0x317a02ec67113fe 0x1a9422d86f71066) (w 0xb8c37184a31f66 0x145c4d1866900ba 0x6c2c189fb07c2 0x282c3168b970da6))))) (q (q (q (q (w 0x19c44ff858711ea 0x15e4081810903e6 0x129202ec10313fe 0x12746008bbf0896) (w 0x19c431688130f76 0x40e61f875b02ba 0xcb45c4878908e1 0x162c08182a70dc6)) (q (w 0x8b44e741038af2 0x12440778a4711ae 0x964805847114ce 0x2e243c481550992) (w 0xcbc6c684a30d66 0x3d0415386e3065a 0xbc61f875b05c6 0x18b45cb81030036))) (q (q (w 0x35a452342598ce2 0x3cc11388a512ea 0x104c2088c411dde 0x42c08083a91a9e) (w 0x12941c18725020e 0x165453384490926 0x30fc3ad860f0036 0x18b45cb84ff02fa)) (q (w 0x245451941018ce2 0x41e4d58a5311aa 0x61c5c3828d1901 0x41c2ac88570f8e) (w 0x1b440e8822712ea 0xdc0d686a5060e 0x26446a88649001e 0x35ec0828ef709a2)))) (q (q (q (w 0x10bc5c681010b06 0x1acc5d485e305ca 0x129c27d865b1802 0x204c3dd8147093a) (w 0x183c00d810304b2 0x574338862d172e 0x42461f875b03e6 0x292080c17d00ba)) (q (w 0x41e0ae867109ee 0x145c35285f5176d 0x23ec32488e90b72 0x4146a883411216) (w 0x2ea416e85870b06 0x127435982e5171a 0x2fdc00d81071026 0x1d6c338862d172e))) (q (q (w 0x164c47f4105987e 0x15340078ef70217 0xb945c68725020a 0x204c24e84a70d66) (w 0x41c081801b17ee 0x30fc3ad862d172e 0x3476c41058ce2 0x2ea4185828b093a)) (q (w 0x19c43168be91a86 0x82c6208e08835b 0xe8c1d081910412 0x129c27d84ff0cb6) (w 0xb8c35288130f76 0xfc01b86b30c92 0x2e5c00d844f0082 0x30fc3ad86710c5a))))))) (q (q (q (q (q (q (w 0xfe1c08383020e 0x269c24e8d8d0dcd 0x16540d6803f1dee 0x574307801b0216) (w 0x18b45cb81070206 0x19c461f875b05ba 0x13ec6bd403f820a 0xfc211865b1f66)) (q (w 0x40c08081051c42 0x2e5c0f9805d020e 0xfe08486710c5a 0x129c4c885e303a5) (w 0x296202ec4d1093a 0x1d9c48081018b0e 0x1d9c52c4103987e 0x285c0e94105987e))) (q (q (w 0x155413285ad020f 0x1fbc6648ae30582 0x121414a88391062 0x19a4316845b2016) (w 0x249c7028a71146e 0x100c56b8a49100a 0x30fc3b3801b005e 0x19c42bc84d1085e)) (q (w 0x3c202410b8b06 0x26442f1823705ca 0x129c02e86b31dee 0x13440858fb3093a) (w 0x5f43ad8e050c5a 0x26bc2c18a370102 0x29244028927024a 0x2b5c33881050af2)))) (q (q (q (w 0x6c01781030806 0x3eca02ecc3f0ece 0xc2c24e8fd90ade 0x1745f48d431752) (w 0x57461f875b020a 0x176338862d1c0a 0x1eac3348bdb1155 0x240451b8a75068e)) (q (w 0x15fc4d78a711402 0x1a94017805d0b0e 0x40e00d8be90b06 0x19a40778ef911b1) (w 0x292451b8ff7024a 0x26bc5388a011202 0x3d04437832f0afe 0x1cac2a38bdd05e6))) (q (q (w 0x57431686c70026 0x37f4017805d0b0e 0xa2c01a85830af2 0x350c00d8be90616) (w 0x40c234845b0ce2 0x4943348b288207 0x24045248a3711b2 0x15fc4d78a711402)) (q (w 0x3ecc0a384ff01de 0x196c32b82a719be 0x15e401a85830206 0x9946fe830b0516) (w 0xbc3168be91a86 0x19c42c3805d0036 0x40e227801281df 0x1f9a06fc12501bd))))) (q (q (q (q (w 0x196c14a8adf1632 0x19a406f848508b6 0x28dc1a381250102 0x29c450089011492) (w 0x15fc2c18579135e 0x3bc21786710c5a 0x17400d802f0b0e 0x249206fc109007e)) (q (w 0x26b452388ff0e1a 0x2962077c9ff14c6 0x3b2c53a41058eb2 0x333479684848217) (w 0x20435187e71062 0x7ce53189ad0cd2 0x28d40f9842f0359 0xf3c2c4858f148e))) (q (q (w 0xbc4ff88ff14b2 0x42406f805d0036 0x8020d6c03f0216 0xfc02e81ad0b22) (w 0x164452c41ad8212 0x1cac396897e8403 0x260c00781d103a6 0x24944c884550bb2)) (q (w 0x13440f983cd1336 0x74651a8a47085e 0x82c49285d903a5 0x37f401e8db11b92) (w 0x7446a18e7904ca 0x28d409280810cd2 0xd1c2c4858f148e 0x298c4d688ff14b2)))) (q (q (q (w 0x6b4100810513fe 0xbc338862d01be 0x42401f805d0036 0x4162bc8a5881bf) (w 0x40474841ad8b12 0x1eac4588793072a 0xbc5008a49079e 0x74680188fe8203)) (q (w 0x7444a38e8d0725 0x7464ff802f079e 0x169c00984f91111 0x1cbc1df40138b9a) (w 0x18a431180130bd2 0x3a5c1c940138c5a 0x74a0f9c02f079e 0x2046e442018472))) (q (q (w 0x248c47e89ab1466 0x27fc009820103e6 0x16442bf81d11d4e 0xf417981010b1e) (w 0x1afc12e82651bfa 0x350c69a8e3f0d4a 0x17400d802f17d2 0x42c31686711baa)) (q (w 0x2faa009c1ad1842 0x2d9452c4101879e 0xc146518c7483a3 0x82c0838e0b0082) (w 0x1efc744818711b2 0x13445bc80811032 0x160c4808e91146e 0x16b40e885870bf6)))))) (q (q (q (q (q (w 0xf3c40289270202 0x2d944d78a011492 0x19c40d68013085e 0x18b402e801b005e) (w 0x42406f8c210216 0x3c4c5f34013807e 0x1bb438983e1014a 0x18b433881090026)) (q (w 0x19645098bc08027 0xfe150867f15ce 0x2ddc046816b0859 0x3ae415080d5060a) (w 0x1164230405d8e42 0x1747538379175a 0x1274150815d1e0e 0x1c845fb8eb90dce))) (q (q (w 0x2366f4829280bb 0x2294052c2970c35 0x299c52c8c41044e 0xc247e084131fc6) (w 0x5ac07e808d16ee 0xb545a4809b085a 0x2fdc02e8c65059e 0x164c2c582a10da6)) (q (w 0x160c74f87290b1e 0xfc3908eb907be 0xc84046405d8cfe 0x37ac16a80fd060a) (w 0x119c248817b1f8e 0x1c8475c805d1666 0x164c2c18e9f007e 0xfe150867f02ba)))) (q (q (q (w 0x1c84573856f06f9 0x19fc15083a7075a 0x3a4421a8ce880bb 0x39bc4808a49146e) (w 0x2f5c633409b8b5a 0x3544e4896a81ab 0x1bc206fc155024a 0x23ec47486630bea)) (q (w 0x251a080c9031216 0x40406f89fd0f82 0x6bc0e4820b0136 0x16b42f28039007a) (w 0xedc366874f1bd6 0x10045bb87710122 0xbc1998f0713f2 0x390c49e881518ca))) (q (q (w 0x5742c385790afe 0x1b4c1ef87290542 0x39ec27d84a7093a 0x1c846fa81550e32) (w 0x17419687bb15ce 0x26e33f8013007e 0x28d411786630d5d 0x296c4ff8a6311fe)) (q (w 0x2cc206fc33314b2 0x28d421a8a630cc6 0xe5c087826514b6 0x37c2c483731bd2) (w 0x26c150815d1e0e 0xcb43dd8ae70e42 0x1ca402e83df0da6 0x40633f8013007e))))) (q (q (q (q (w 0xf7c53186a713a5 0x1d64765833300ba 0xbc33f803f0e52 0x4044ff810794b6) (w 0xa840ae8f0701be 0x17436983df0e52 0x26c33f8013007e 0xc2420980f08137)) (q (w 0x3f404680df96ee 0x15c04e8fc702d6 0x26c63282cf05aa 0x51c39482a102ba) (w 0x1c846fa8e7b09fe 0x17419687bb15ce 0x23633f8013007e 0x3f1c4fc80390f1d))) (q (q (w 0x62c0b38ce305aa 0x31cc75081630312 0x2b9c3908df5011a 0x39ec3dd814709fe) (w 0x19fc150815d065a 0x236009803f00ba 0xb5401c80ed13f1 0x6240c58eff19c6)) (q (w 0x5746398ea102c6 0x314c06a409b8542 0x29645c7809d91fe 0xccc02e83df020e) (w 0x3947f189ff007e 0x2c841498deb01d2 0x5e44fc8b7701fa 0x1ca47838155175a)))) (q (q (q (w 0x1740ae82a10cfe 0x87c61140e5807e 0x233c331811d0a36 0x282c4fd8a03123a) (w 0x230404e40e991ea 0xbc074810714b2 0x24401883990392 0x3f2477f806b0066)) (q (w 0x3940b581f503da 0xa840ae83331e0e 0x55422d83df0e52 0x11c427684f90136) (w 0xfc02e80650ade 0xe64149409d8cfe 0x10a40b580fd01be 0x27463282cf074a))) (q (q (w 0x1ca4150815d0136 0x11c427c84ed00ba 0x19401f867f0ade 0x196331888e807f) (w 0x2ccc3e68ac7007d 0x19fc00982a1011a 0xccc10782d6807f 0x3ffc56682651062)) (q (w 0x145c0cc84350b72 0x15e44f189e50cc6 0x19fc4f386a70b06 0x27a44fb801313d6) (w 0x212a046c03f13e6 0x1a7a04dcfb70f22 0x20c4682409d8d4e 0x1e421c812105d2)))))))) (q (q (q (q (q (q (w 0x16e404e40df8cc6 0x2c44555842081cb 0x4060fe82d881d3 0x16dc0808ecf1031) (w 0x8bc21a85171676 0x187c7678868820f 0x8bc28b81070213 0x277c0178e8b020f)) (q (w 0x23cc7e089dd13de 0x2aba0a3c01313d6 0x300c449874f0d4a 0x2cec43d8ab50b5a) (w 0xe64132810f09a6 0x38bc38c8721197e 0x23dc48d814701d2 0x279c2bc89e5086a))) (q (q (w 0x145c3c588f3045e 0x3f044f189dd0cc6 0x19fc4f4808d139a 0x4c4f589ef13be) (w 0xfc156803f13e6 0xd2450e8e54807f 0x3a61368d00811b 0x20dc797805318bd)) (q (w 0x20433287e71062 0x2dc4454414784da 0x3c9c725883882cf 0x30120bcc07f0462) (w 0x15fc4f4417b80fe 0x278c1bb802f000a 0x4c4f5803f1342 0x161c47987b313ca)))) (q (q (q (w 0x6264f3858313ce 0x278a0c5c6650e79 0x22bc39c4199939a 0x331c42541ad967a) (w 0xdec09f813302be 0x7b63d3802e83a3 0x23fa0f9c7671ce5 0x8062c881f58afe)) (q (w 0x2f1a107c57f1359 0x387a0d6c6a7035a 0x87e1e7812516ae 0x26ac66985751359) (w 0x87e64d8cd3043e 0x234c3b3824d144d 0x1f9c72a858f13f6 0x199413683771f3a))) (q (q (w 0x89e092818902ba 0x198c28d8ecf16cd 0x289c19989a91192 0x1d9c126841f0b1e) (w 0x87c0ae82271346 0xfc0c48c9b0d4e 0x89e10081250026 0x89c10f858913f9)) (q (w 0x87e009803f0402 0x28cc46a851b0119 0x9342c78a270b12 0x1994136821f0ece) (w 0x80464d86a702ba 0x23611380130312 0x89c04685891355 0x7cc424408d807e))))) (q (q (q (q (w 0x331c0b88f9b1822 0xbc1bd8b211f36 0xfc0c48013011a 0x9941468afc811b) (w 0x107c62e820b04a6 0xa543d387671956 0xdec72d8aa90756 0x7ce0be8ce7021e)) (q (w 0x394210fcd4f13fd 0xfc0f9821f01fa 0xdec046820102fa 0x6242c780130786) (w 0x171465e8c2e83e7 0x7cc1cc421f8d4e 0x16240c4837b0afe 0x331c0b8884883e7))) (q (q (w 0x3ba113c37b1822 0x15fc52d817d0d4e 0x2340f985890806 0x3be009803f0402) (w 0x214c43c880d0c7d 0x26ac21a85c5185e 0x1a9c33185891352 0x3bc4d889171352)) (q (w 0xfc0c480130b1e 0x292a077c08d0402 0x26a20f9cd15100a 0x7cc4d889ab0ab6) (w 0x163c49041f38b1e 0x24a448b892306ee 0xbc2c4897503e6 0x4c100808d01de)))) (q (q (q (w 0xd1c638408d807e 0x271c040837713fa 0x4942bf8a4681df 0x163c017814d01de) (w 0x4c0fa820f1936 0x3b2c0c48591007e 0x3d1c49240ef811a 0xfc00980ef0afe)) (q (w 0x3be0468ecb0eb2 0x1f1475e82211d91 0x3d414681f90fda 0x339c0a58ca301fa) (w 0x33fc18286290c4e 0x2e0c68c8399107e 0xdec0d7814d18ba 0x26b43ac87290cc2))) (q (q (w 0x163c2c8857f11fe 0x291c1bb8a348297 0x15fc4d681f391fe 0x7cc52d41f59936) (w 0xddc4fd41f3935a 0xba0fcca0313fa 0x4c077814b03ea 0x163c0c48591007e)) (q (w 0x2362c4808d1d96 0x2c4471a8171198d 0x298a077c37b1706 0x2c82046c08d0afe) (w 0xdec72e8939027e 0xfd4656414b9216 0x26e40028a7083eb 0xee4404414b8296)))))) (q (q (q (w 0xddc2c3890a8403 0x294a107c5831482 0x26e453e820f0af2 0x624046814b005e) (w 0x52e5318013007e 0x83e5338cd314b5 0x159437f871b1b59 0x314c217889b0bbe)) (q (w 0x2e9c6028e4b021e 0xb6c0f985170102 0xd1c117820f146a 0x3e7440c41f3805e) (w 0x1dd473f8bd4841f 0x83c20683911012 0xf2c1e082c9068e 0x2e9c037822f1672))) (w 0x3cc4439420f8cca 0x2f5402482c484b3 0x20643f38d2d081a 0x1261a3866504da)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026920227352682521),(3,15089819494550180372486),(4,954875284611965093),(5,871608923411475773052359835680),(8,596756921153905564072180588677),(9,16711999717),(11,139103590490275),(12,119860593524871),(13,127008962437301),(14,119860593524883),(15,702641815212294172),(21,1207024627612819469),(23,1474612),(31,136905305677993),(33,59243416400319521383055493),(36,1030000268751005144916731174944),(38,86441664369572614550798343),(46,9187518990185194250409),(49,633898146381118055256490836130),(50,279804977834523933116106801160),(51,64987142326173496997847065),(59,10330415394599735599109),(70,136905305678049),(77,544757998489136062208370851953),(78,4612194980716792684617),(82,4058720597063177322528),(87,1121523314164293729),(91,436900846605934617),(92,8191075032088661450767),(94,14610172612438741082118),(95,4058720597062372016160),(102,571993285661066193087746924678),(106,240180014953544966570481205268),(109,257515709381282286892631638024),(110,10330559516384881221654),(111,34155881083305463101202437),(112,29319845655362830996938769),(113,27808430103891370167156744),(114,4612194980717128228937),(115,959367336615452819),(116,15385071003414905135145),(119,8855477587511969308829),(124,59543433953165718772588552),(127,544759510605645776477924532364),(128,53171412006154455839760145351451254816),(129,1031444175261311109),(130,136904231788640),(131,153825244167971891649568563313655404503060),(132,250093207855143206098196234260),(133,138555176222816),(134,7748474768760792842387),(136,1117010917370028062),(139,436884902009806879),(141,8215069157966257656968425051930630),(147,1071983720276877513),(150,25388475337673277540712452),(151,8781690634858913194150),(163,69122147955574655314198905801094275097),(165,136905305677936),(166,139103321989303),(169,1878069770868924493),(174,1966243),(175,100615582834820),(176,716156463324733575),(179,37783101313563761207640100),(188,17281931519695260432695030251784413201),(189,2292169806059954773563903186337809),(196,136905305678006),(197,2292179710789637652135441617723417),(201,13171443665532405186568),(202,2150128559605231334346751075393563),(203,34156213156235533949059120),(204,16711598152),(205,517249969057446105599272303691146228449284),(211,968376734893375635),(212,72845455256526777952116878),(213,4503234730088753546258102210412686),(214,37783101282028116576272404),(216,1117025213370474697),(217,152464114477142015958780081212701322723377),(218,9335115471767049961634),(219,29319845709414272392757277),(220,8043748802220925706402),(221,6247685326002871438342724295802900),(232,8523220020301692838001),(239,136903493419072),(240,3350807),(241,8707908163810150654085),(244,66497340275412816878534801),(245,8228238736214193242252),(246,68915856092009268816035892),(247,30527332484806378459922440),(248,4612172442925433061408),(249,2542576267572926505805147205483078442537000985),(250,1040437629077045423),(252,564564738362135336500465049625),(253,9335137994714801250466),(254,14942340134597927993410),(256,11400556267444791484452),(258,8412431456273702166628),(260,4503234731298638596562915014361230),(263,2292162378419423845819231401877524),(265,136354543099976),(271,37783101282028116576018457),(275,69823878662834192311976071),(299,548888),(300,1589826197356093460),(301,186922681524277),(303,2150175604047065617430683714920473),(304,549710363957796167558068674705),(305,479138343962291102634094280808997119688736),(308,14610298741271156064322),(312,11363649248705133256724),(314,10773348923201055662084),(319,11363577191111498047513),(322,860288146155643045),(325,810742502202318980),(326,900803498021822473),(327,1026915284316102788),(328,1026919682362613892),(329,1026919682631049348),(332,140754468700379),(343,1035923583082487942),(346,1135031365005623451),(350,487779811128841541318787465224),(355,122113314174702018944639008),(356,107),(357,1040437078246555688),(364,122113314206249757130006560),(367,1052283189273656539128162230280),(368,1806001728584532012),(371,8892344059559316570272),(372,1878056573507633157),(374,180758892994059742028555821076),(375,1153060609002799291),(376,1441187618107940889),(377,102266259734690),(379,96725429056282854917668884),(380,20771337609743357579739415999789916185),(382,10773348932546904498180),(384,1121514518137700424),(385,37782510914157413711216669),(395,1753254225954763819422961832527388271059811970501207703556),(399,136354073264205),(408,4888632709275874734664434605785233),(416,16710795288),(424,277330607695589446404865884176),(428,633901772789642017668414570641),(429,1085473625552068770),(430,1085469776657268881),(435,72846303896838805724061849),(443,3726625148993387438105),(446,75264155684703896891482281),(447,968373436358566035),(451,34155733486841473699938324),(462,959366236432547864),(472,299484210213223333887750577621363996172296),(474,1711436585461260333),(477,105015844151461),(478,341682879392931493082508766518321676976268),(481,1080989268317118505),(483,14905446626656480772125),(488,136354543099988),(489,7140101458947501073167453675315225),(494,519970067997303138912428745599190470869036),(503,32038895686787773401235486),(505,9334921798841399500947),(511,279803768724151286813908172808),(515,30409701043905567223545636138074185748),(526,76473450461726246140805320),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(539,262470492295739760873408970758),(542,1026930671908069381),(543,18777373909228961172332419005009862681),(544,11953940565911115702276),(545,1085494519158907081),(546,71334740861516989435453573),(547,1035942826683719814),(552,8449599695888791535749),(553,262472306053458110236139733022),(554,954875284611965060),(555,1026932878649892996),(558,179225630400518),(559,240188780329932554224498057238),(562,4612140917726900461600),(569,1035941177416278150),(571,4612122919271846379549),(573,4868332964281059952614886513688712),(574,66498963696980992978034821),(581,954878033323925636),(582,8523251546600273862791),(583,136902688112704),(589,15053020595190753755202),(591,923326993851793540),(594,932334193106534532),(596,1387199398966370324),(597,986377388634980484),(598,7932820615056929751176),(599,564567156877952006079993413780),(602,61147003104702867452716371966354128924),(603,1711436583582441549),(604,25692551678678227757473798),(606,13429734148748914237484),(607,445709195115306919975552450692),(609,968374537145360519),(613,67102725648525156399825031),(615,16912449632),(616,116561655931021),(617,13134550210373489336356),(618,1139543210634780829),(619,76473450412173454421926028),(621,13577312604388730724423),(622,7140240110045289796707033200984080),(624,1441187618040832017),(626,11363487112520941248532),(627,19647332235236435579535368),(628,227056533880894),(629,1126006022265561242),(633,7637744768020833730696),(634,122608969900183),(655,990879339733262483),(656,2271892347914856037619194541916176),(657,8560158547195238596744),(662,1878069770600489028),(664,77380144799411770892746909),(670,1080987069898621072),(671,1117003217700716560),(673,9224371956382870790301),(674,871608923411475771952847912968),(677,8080498149338322731155),(686,3481969),(688,66196437080656958865965203),(691,89464237222577360865640473),(694,77380587593332082769060007),(696,12986944728737324933137),(717,7464498730753579028238997021065296),(719,1860038329325281306),(721,995397782834733202),(722,1004404982089474194),(724,16912449560),(725,9224385467181551575197),(741,9150598488680643207209),(746,1139547060267884750),(747,1117016417478754461),(755,9482761497890326970464),(759,12986944727088862855199),(765,8560329705974398378119),(767,65803925462006429012651767039860670495),(773,36557989103176568615828316027817656456),(779,1585320401323024457),(782,4058707070319363227680),(791,1126026365982359730),(793,2398355975300804952081),(794,8892402627796626940069),(795,1878047778421514265),(796,72845197092181738700021895),(797,1477236208014221353),(798,3726625148993387438100),(802,16711598104),(809,113260906021007),(810,869295345141883030),(834,990878239953133701),(837,136902150586440),(840,8523364128893101547655),(842,8301967182756440096913),(845,4132570614954423861292),(846,15089914069593136472110),(848,2535558721303479567159450793091080),(849,1878047777884643353),(853,11806208974138261053457),(854,309519165997544756919495245870),(855,2292184663456931848695686485114912),(858,13429734148748914294828),(859,13429788193594314162220),(860,307042076661112988414421516332),(871,623994323171112632275012427829),(877,1139547059999326365),(882,8855513641600037798089),(883,131957436039342),(884,178283314408939000453610389508),(889,12986944720490987782175),(900,176477790969924),(906,115153910974974218081640473),(927,4612122918172804513823),(928,126457260597391),(930,1387155418031357977),(932,9445872513899338244253),(944,1843353),(954,3481897),(955,2109620691987628867296612329979912),(956,1769950938648330244),(957,111225344864155832655675433),(958,53198639737299335484866695),(959,12986944728737795022865),(960,152458630924802334858062705820768063848457),(961,1823994134176776196),(962,3318039),(963,1842008532686258180),(966,9335137992517186986129),(968,8117526747124434444435),(969,3547445),(970,12987070831177568526368),(971,111225344864159682557190192),(972,3318025),(973,14315015698960621871108),(975,3318029),(976,3350797),(977,29319919527918515213860884),(978,1080990367828746281),(979,68915856092016416312770710),(980,3481873),(982,3547409),(983,279803768797938281253037219872),(984,1585320401255530525),(985,16711852214),(986,99135643833552435346219033),(987,2435105338364073656324),(988,140754468831411),(992,495449289687171103),(994,3514649),(995,3547417),(996,84627943648308485461057558),(997,3136252754899148898312),(998,8781695141205171814550),(999,9335137989766461972661),(1001,11806208975237504294929),(1002,3547421),(1003,25692072022796618007052313),(1004,3547423),(1005,3252517),(1008,3252519),(1009,224853215207430),(1010,7121267466852751392918),(1012,8080633258977015341204),(1013,16711598164),(1015,3547433),(1016,1769972931565568044),(1017,14352044320389790793794),(1018,1783483730447679532),(1019,9445746397711977652305),(1021,1842030525603495980),(1022,2271892346101135253292025345753104),(1026,68725181423645),(1027,12148162693),(1030,12282404901),(1031,8117490718327281189009),(1032,1026918033095172228),(1034,9187518980838741319813),(1040,3547457),(1041,3252549),(1042,1139548160047939757),(1043,3252551),(1045,3252585),(1046,3318087),(1050,99517413400709),(1051,89464237222577360865640456),(1053,20605326109423714648438051064108302364),(1054,14942340130748496445506),(1056,3318097),(1057,3318109),(1058,596757225156504617180370174121),(1061,80273342496881),(1063,869295345208918175),(1064,107598567396306944564469796),(1068,1062946280693661733),(1069,8264965591174996852832),(1071,567044850418962585529831628948),(1073,7342628399584885547157),(1074,61964864567030738534408327),(1080,72845455265533977341075596),(1082,139104932995304),(1083,3449189),(1084,3481957),(1086,3579082728196695891988),(1087,131957436178623),(1089,2398355975300804935697),(1091,2271899778577775274351287710793772),(1092,1085494519158923462),(1093,29319919473846178935898120),(1094,963859390498128004),(1099,9445872513900143747292),(1100,100065357119620),(1102,126453636186244),(1103,9445818439363231744159),(1104,1032479775680835256241130905653),(1105,1008886589873487968),(1106,954848891298914397),(1107,563003283292282909),(1108,1711436585461653596),(1113,25692182563632427506515976),(1114,1031448572636569773),(1120,702640713217089569),(1122,436895895179730964),(1123,5030631864864080937448332884230327),(1125,208915598516293),(1126,819734303528853577),(1133,9445759892563914113040),(1136,2150158270771006118226982751887364),(1141,139104865755329),(1142,1335320),(1144,9298113844446847803421),(1147,3579051200253008257049),(1148,117657543164036),(1155,1391667815899537428),(1156,794791661212977910239558238240),(1161,10330469437794794242065),(1162,4169450589554852831249),(1164,4503172830366779974592985813885070),(1167,55313964661118766353457176),(1175,7637807818416556556438),(1180,8855252404779942461572),(1182,1080982120351064196),(1185,77380587431177754084917405),(1192,711647910324084761),(1193,9335137974922383736992),(1196,5111699589651041382914550118162452),(1197,9150490364358582894632),(1198,1387164214124421140),(1199,1139534415212847257),(1200,131954348261448),(1201,9335137989766461898914),(1203,123314344747336099095494722),(1206,107598382910851808959569961),(1207,30527775301255134706008105),(1208,136354073264332),(1209,1720437186572705854),(1210,954862087518232597),(1211,633901773527669423096294776980),(1213,1387164214124249093),(1218,1080981019094589574),(1221,140754468692125),(1222,9335047910074916995096),(1223,9445602264933259952303),(1224,954875284611965077),(1225,139104932995241),(1226,76473450380641657678979229),(1227,1139547611097202752),(1231,869297544701984918),(1242,13023815693936053395461),(1243,2150098845719447346883892655210500),(1247,4612122914324513988633),(1248,104465886683271),(1249,4612122919273994256444),(1250,176475643224084),(1252,3579082728196763017236),(1253,30528513130475239671799830),(1256,72544367513273636559757457),(1258,6896247071900905226262980759437316),(1264,4612194980714644938793),(1272,13577312602188096856112),(1283,123709488267348),(1284,13577312602189103489072),(1291,70126147164364328548991125),(1296,2109610781212689651809977171755033),(1298,279807093712985176152765308945),(1299,9445602261083559821457),(1301,3579091735397427052573),(1303,136349240836228),(1310,732891939054826197901163962393),(1311,99135754491495030840434713),(1319,15436882135),(1320,67103315957858958371430554),(1328,1711436585125765173),(1334,76171182117838041390915780),(1335,517249969098023311461261407400700556984364),(1340,6752305561031614382230),(1346,1819512527936544812),(1351,76473708756679523212951744),(1353,8412530535465772695652),(1355,8117454689530262225029),(1359,626473226892776360596723966005),(1360,2892073),(1361,2892057),(1362,240188780772654411993527296020),(1363,99517413433477),(1364,104465887043734),(1365,99517144998021),(1366,6383316631413488566420),(1370,3416421),(1372,3416445),(1373,279807698175895011507852148768),(1374,12986944728738600443921),(1375,4612172460519766851616),(1377,279796513545776008663348224020),(1378,131401304367238),(1381,3383679),(1383,1387141674135953433),(1384,549700692145365843257385468049),(1386,1157564209166024768),(1388,869299742987010207),(1389,227799103071321209012989624332),(1390,176475173322772),(1391,89464679944432381115809817),(1392,3449141),(1393,3416405),(1394,1589826199973699657),(1395,8560329705973257527465),(1396,1040457422434017446),(1397,3514721),(1399,1445708813008764960),(1400,2629941),(1401,3449173),(1402,382843355278901268),(1403,34155881083312061513474077),(1405,12986944727637813633041),(1407,57429843203460139597349006),(1409,72846304058987637320040653),(1410,8892344059557907267743),(1411,61151627840759837453125275979012767776),(1412,8560329678483520364679),(1413,1153060609002873052),(1414,262470492037476332793191841836),(1415,7121235940555177058457),(1416,12147990675),(1417,14295670931),(1418,7822122132367738052740),(1419,7933005284632488460420),(1421,900799097895395409),(1422,104465886789779),(1423,6752269527285920596103),(1424,12282405012),(1425,250093207781356229803358027796),(1426,3416373),(1427,544751954487240799467821211788),(1428,31434469571377318393446417),(1429,2793781),(1430,9445818439365110767761),(1431,1253448),(1433,8781695141206178586793),(1434,566268244598924268051997398369379956424745),(1435,1139548159443607725),(1437,29319845709414273399390228),(1438,3514709),(1440,140754468700269),(1441,118211661455526),(1442,9335052421375286984858),(1445,9224371956933029240979),(1446,69822587381741831979188369),(1447,1153027619291373721),(1448,99136086640974748803276808),(1449,106691873013548586677510161),(1450,3121461),(1452,563000534983155732),(1454,963869836328476806),(1455,4612100382582011887636),(1456,1711436584387518493),(1457,3449113),(1458,136905372786913),(1460,62870636653085369849487502),(1461,140754468700339),(1463,1387164214594281513),(1465,106114617499808),(1466,13134550210372281212969),(1467,105565935476894),(1468,229252201357332),(1469,186930197864468),(1471,4612100385331395133472),(1472,140754200436967),(1473,12282404997),(1474,68010157743385838343037070),(1479,711652310518341665),(1480,1139531116677685405),(1481,1441205211434975263),(1482,3449161),(1483,9187550532977523703905),(1484,1139543212379906212),(1485,257520848090832965900962103304),(1488,140754200436965),(1489,983009019136208714960300400665),(1490,2629913),(1493,29319845686869884097708052),(1495,3449129),(1496,30527775292244086824968224),(1497,257515709381291294091886379016),(1498,89464348029142593159110694),(1499,4612172460519766851664),(1500,126035128763687424691183637),(1501,8191322758108935544991),(1502,4612122918174146920480),(1505,477898356109135971996419629198),(1506,515045321926098099812703469702),(1507,1531279404348022804),(1508,1153060609002799277),(1509,29319845686869884097691656),(1510,5903665252851260727429),(1511,99136086627470547662479430),(1513,229254349103172),(1514,89464680070542517336350758),(1516,1117010917370028164),(1519,1878047778220187677),(1520,100617461932165),(1521,1531277205324603421),(1522,9335097462319832473764),(1526,13134536684180303421481),(1527,4612140932572992053308),(1530,3579091735397427044381),(1532,6678478045741919027240),(1533,2398355985748044546068),(1534,12987016787981905764384),(1535,4612122919274463854624),(1537,3514697),(1538,2292169806059954773563903186337800),(1539,77380587570810235804811420),(1541,1153045212618424477),(1542,1950076232515354632),(1543,1153027619291390109),(1545,34155733495824480477544465),(1546,19647332181193240051105812),(1547,1531279404817883209),(1549,14610298737421724516418),(1550,14647043593583743614985),(1552,139104932995301),(1554,1787965337157812228),(1556,169335864131637),(1557,963886881912848481),(1558,140750441799847),(1559,102762421323924269040902169),(1561,1139548160517644493),(1562,99135643779503741924089881),(1564,8560226109437931724809),(1565,1116993325049766022),(1566,4503148070659668846165739286274198),(1568,117658348167263),(1570,229254349103124),(1571,1153027618351866001),(1572,72846562295392469364818062),(1573,8855419053362740609158),(1574,563000535318700052),(1575,4612100396326712680473),(1576,626470506219363903182596628681),(1577,963869286774013973),(1578,9445602262732827238545),(1580,106389641527147772022104089),(1581,7121298998646541639825),(1582,12282405028),(1583,99136086609449551411879961),(1584,163281033789460),(1585,17614238560735380151424580822902341649),(1586,1044931881915957381),(1587,11806353092076257017881),(1588,968374535534575763),(1589,1531274456545533977),(1590,125906363785389),(1591,99136086640974748669124625),(1594,524947030216791854562606645380),(1595,257520848017045989605989679112),(1596,8560320698775009263749),(1598,475423382946137693177195593753),(1599,99136086640987943144570948),(1601,72846488539933675336818864),(1602,1071983720074371111),(1603,1261083214357930004),(1604,29319587432472643843104788),(1605,18135842811238431282331656),(1606,1950105372258115613),(1608,154487558414356),(1609,136905372737705),(1610,77378373736313918143570065),(1611,229251731456020),(1612,154484940767252),(1614,3481929),(1615,7379400274594278998037),(1616,1720435537305149471),(1619,136353871994952),(1620,10330505466592283009046),(1623,309519165702428384634584989728),(1625,12147826821),(1627,12544240884268099248148),(1628,68916889100670197430460564),(1629,8560320698771720708229),(1630,187475122028636),(1632,16711360596),(1633,12987070831176427577376),(1634,6653432566578965862614287772098630),(1635,1040432131183132807),(1640,100617462079638),(1641,4612194980714980483113),(1642,76473819180408546650243222),(1643,13614165544744260255752),(1645,8191178623676855869590),(1646,72846082459336082153635976),(1647,8855301943827497287845),(1648,6494006103054195196039),(1652,27808430103891370167156756),(1653,1153060609606426797),(1654,1117023564639813798),(1656,8117346603139205382289),(1657,1135007172125007933),(1658,1135033560404074557),(1659,9298059818841827450941),(1660,1130533264211607716),(1661,436884901539864605),(1662,9298185943824139460677),(1663,125355601207437),(1665,10330415389101976133654),(1666,99136086640987943144554504),(1667,12544222866020157857817),(1668,1744920),(1669,1585329197751197713),(1670,1265562078530797588),(1671,27808430103891370167140360),(1672,4462608015390717002396293422858385),(1673,1117015317564457119),(1675,9445872497403173912738),(1677,4612068860134003310621),(1678,125356876406952),(1679,869296994543485073),(1680,123314603042287727034376258),(1681,1117018059497611305),(1682,139104060407987),(1683,1085494519158989007),(1684,1585320400517324825),(1685,1069614349934332331267163815968),(1686,11806425149670160670752),(1687,6383334645262242160775),(1688,131957302001805),(1689,1711436585126027349),(1692,1585320401322631193),(1693,1116998822943662096),(1694,1139548160517644445),(1695,187470759501844),(1696,62871559003799854209179781),(1698,2150116177182228783602249391816713),(1699,1117010915759415428),(1700,3837377667731147792404),(1701,77380144848956864352092305),(1702,53199119357155448965939336),(1703,869295345343127702),(1704,968380035039117471),(1705,968380035039142047),(1706,1117010918041362462),(1707,12987016787981436035104),(1708,4612100385329381629981),(1709,1531277205727518788),(1710,557140118928181498678174949518),(1711,1585320401255964704),(1712,140754467790941),(1713,237502900961340),(1714,10330559504839942021139),(1716,3579091739247865233428),(1717,106390084249006641368277023),(1718,13577880060690558484528),(1719,20771479621279251839931340023090495532),(1720,12101573076292473528387),(1721,8523395679382683246727),(1723,9335137996365948010660),(1724,1884385),(1725,8191322751510859112615),(1726,106390084249001693230407705),(1727,8449478085502700003490),(1728,563009331411771440),(1729,10330559509787811454981),(1730,12138412504199987634217),(1731,954848886466486293),(1732,1531274456545304595),(1733,10330613570575056158737),(1735,8191322758109539254407),(1736,76473450434678256271859860),(1737,123160269267102),(1738,990910129817288852),(1739,136905372475561),(1740,66196547657539709675143308),(1741,99135754491495030974652441),(1742,1441220604597854240),(1743,14647097636781151133702),(1745,10330505466592283009044),(1746,4612100385331193577503),(1747,1585320401322639391),(1748,557121078272726585324201902213),(1749,990910129816895557),(1751,257506036793989630105254789128),(1752,257506036793989633953746812936),(1753,990910129816248341),(1755,1441187618913247257),(1756,1585320401457225760),(1757,7932955736241568268447),(1758,62870046294220767264604295),(1760,136905372795073),(1761,8892371093253319286929),(1762,8781695141207319584934),(1765,7932969247040450379935),(1766,1589788262325731336),(1767,111225344864159681416273961),(1768,14905446628855839596585),(1769,7932955736241568268423),(1770,8892375605650314944687),(1771,62569032400989367489888392),(1772,1153027619761291439),(1773,1153027619761291423),(1774,257520848090832965900827885576),(1775,62871706577752443885592712),(1776,72845344589573134576918664),(1777,614081131044552415654418989201),(1779,11806353092076257116189),(1782,1711436584052072501),(1783,99143944953953997900292164),(1784,257511175503540295367743766536),(1785,1139543212245655772),(1786,1040432131183288470),(1787,118209782268051),(1788,139104932995303),(1789,3910970977696532979718),(1792,563003284097769503),(1794,136905372770497),(1795,131957436039345),(1798,67103463518287554891948182),(1800,1139543212715376833),(1801,136903560699928),(1804,12986944728737324982289),(1805,62870636594538024132509831),(1808,136903425425432),(1809,563003286044024861),(1810,1116979029519540358),(1811,1085493418036633764),(1812,2515281262251981731506388558430236),(1813,968389931113570457),(1815,8560329705974398263431),(1816,309519165702428380786294431785),(1818,131951194325124),(1819,89464237222577361335427080),(1820,12839492374438441771036),(1821,968378385771577497),(1822,968374537145335961),(1824,8191322751510859006102),(1825,8191322751510859006111),(1826,89464347903039054343864345),(1827,62870046285209169761992837),(1828,1589824000480419869),(1829,8782540869556344792471200375939080),(1830,4612122914324849532953),(1831,89471357805394803795492870),(1833,257520848090801439051752808456),(1836,15089733919008555704326),(1838,1040432131183157383),(1839,8523364136590958207135),(1840,12544240880419003080729),(1841,869295345343234198),(1842,6003850754157854623380473691291652),(1843,1720437186371239983),(1844,59847953106111429574983815),(1845,14610330271413866733609),(1846,119688268305299409180672066),(1848,1387177408666705956),(1850,386605299501656585157741767432309592686596),(1851,1085497268072390852),(1853,131957436039359),(1854,111225344855152482161532969),(1857,126458468614348),(1858,12101532538946816909380),(1860,11806208974137992618001),(1863,14905446628856040955950),(1864,8264952076524132671509),(1866,8855247886883912065045),(1867,810733705034899477),(1868,8412526029114077519893),(1869,107599010140684363212816420),(1873,17614096554156082120668585983861948447),(1874,125906363785385),(1875,860288145685758111),(1876,1117012568047149199),(1877,8782917242015795312110475034132488),(1878,6678405983748827086872),(1880,69823804943402543954854023),(1881,869299743725289634),(1882,1040432131384615062),(1883,76473450434700800018735264),(1885,12282404885),(1887,15089819494548301324294),(1888,4888635176391241144747968905339013),(1889,7121267470700840763542),(1890,13577312604388730609711),(1894,77378373722800370482389145),(1896,1040449723704950919),(1897,8855482117502895767718),(1898,1116978479696093205),(1899,279807698175895012607363776544),(1901,140754200354985),(1902,138001461469350),(1903,4888635188480499354405059534512278),(1904,8892344059559316570269),(1905,1117016417277452433),(1906,1117016417612955807),(1907,1116985626589282441),(1908,106394622611929981703127072),(1909,9445872502353861918882),(1910,869299193499590801),(1912,99516809453721),(1913,14942245541958624911366),(1914,13577312604388730724400),(1917,17614238560735380225243086713983975468),(1918,75264155630643656852258966),(1919,7342628397935618048132),(1920,279808000481105357465559973932),(1921,2535563671855448907461402672087084),(1922,12987016787981905371153),(1924,2150098845719631791801134525636612),(1925,34154847921514998585786385),(1926,6752310067929776644246),(1927,14647012049144898576388),(1929,8560329705973458854023),(1931,76473450488728050145239202),(1932,257511175503508768520681955336),(1933,4169401061503622438929),(1934,9445602261084499443874),(1936,279807698323500492044639010848),(1937,9445872497404247556256),(1938,30528956037008634526957641),(1940,136905372803172),(1941,10330613552982870097937),(1945,1535783001827647508),(1946,8818584112559025389730),(1947,6862963503626974257287),(1948,74959156637158852818018335),(1949,2292187139941215097370564656316460),(1950,1117024664284897353),(1951,707149263868567645),(1952,8560329707621518287023),(1953,10330505465492771381255),(1954,53171412006145085557749886066492489732),(1956,9445872508950931685538),(1957,28412671639275495575904288),(1958,614084758006465190030046634132),(1960,139104060399773),(1961,626473528865958842727098843298),(1962,549700692145365843807275499662),(1963,62569327476838052316414088),(1965,1040432130780553366),(1966,100617462005910),(1967,1873533183275270192),(1969,240188780329932567419241570324),(1970,279803768023161519357078741012),(1971,111229919670200760267186217),(1972,1153060607593390253),(1974,8523220018653901873302),(1977,1000352269977598010409617891360),(1978,77380587539285585618550941),(1979,9335083938325132976273),(1980,29319919473864323226796049),(1981,2292162368747832821461460438949908),(1983,10330505479785952739345),(1984,1130507972356915350),(1985,10330469431197724491796),(1986,1265567026333163540),(1987,702645111263600673),(1988,30528513220542283947081736),(1989,77379554490089513927573649),(1990,1000289707808124493122297569312),(1991,626470203840285498540880658594),(1992,15089945617330784911409),(1993,124807321936022),(1994,6752323566082126479384),(1995,140754468757724),(1997,1080963426908545158),(1998,1878056573507805204),(1999,17614096554156082120668583234478899241),(2000,1265567024185417748),(2001,70126220964835477874401430),(2002,995412629462950021),(2003,77378373722791020270460952),(2004,1153060608667197597),(2005,279803768797938268057018507284),(2006,262472608284849956900842233900),(2007,2292174757820739162940198124306436),(2008,12282257558),(2009,8855482117502896029894),(2010,20771459326487225480858085001590751248),(2011,8117526747124300128389),(2012,67103020796430335752716433),(2013,139103322161345),(2014,67405252188283597323616392),(2015,512564606734553706001419346056),(2017,8523413689382341042342),(2019,574474000446768720772995268740),(2021,76473450434700800018342033),(2022,89464347903048400192700433),(2023,1031444175731146949),(2025,1000352269719303060980098236441),(2027,62870046294216368882516103),(2028,8523265057398753345686),(2030,1117002668414541833),(2031,7121235940555177066655),(2032,1153060609606721693),(2034,30527775260712291088408584),(2035,67102725648525156399890567),(2037,1035913686403522593),(2038,12986944719391476154397),(2039,1441187618040913952),(2042,1044961022799651021),(2044,141304224686144),(2046,30527775260716140184469533),(2050,8782540869556344792471200375971848),(2051,69219231389185426411004063),(2052,373889326887302675329947213832),(2056,1878056576125411401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687977 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x464137c5791c41 0x9be095826e852f 0x2ec2096cffd0259 0x160c47d42ad868e) (w 0x9a430e42c5886a 0x95c3548a850dae 0xb6c162885085b7 0x4b415683cb1d1e)) (q (w 0x9b412b8783184a 0x4b61378297068e 0x263423486090ae5 0x1c8438f8f6d03d2) (w 0xa5e31e88fa84df 0x26a2156cf9d0091 0x26c44d581070b06 0x20746334107934a))) (q (q (w 0x20472582df1a56 0x19941a3822f0a2e 0x24841bb8928858b 0xb762bc89aa85b7) (w 0x26c42c180e51351 0xd32190c9bd05ba 0x32843cb83ed05f6 0x117436a897309b6)) (q (w 0x30743bc88011052 0x2e542ae8d65179e 0x1e403887c71596 0x219c435886d00fa) (w 0x17d46948ddd10e6 0x85c21a85170cc6 0x8dc20c42fb934a 0x268c3ad834d87ee)))) (q (q (q (w 0x3bc0178125020e 0xbec49d88f7122e 0x145c2bc89ab086a 0x26c419085831352) (w 0x41c2c388ee820f 0x52c0c4803f0026 0x2bbc5c941078592 0x3c9217dc21d0bea)) (q (w 0xa3464a88e70b76 0xb8c17285f51bba 0x10d43ad8fd91f4e 0x2ad4096432191f6) (w 0x12414b812d80e6 0x1e9c2fa802f1bba 0xf0c0ea82c9007e 0x4c4818341086a))) (q (q (w 0x6242c188fb0a2e 0x23d410e81070296 0xf0c0ae83210b0e 0x4c4818341020e) (w 0x161c2c188fb0a2e 0x243a190c1890296 0x240c47d832101ca 0x4c2c185870682)) (q (w 0x39447d43218296 0xd041b9c9030b06 0xa5c0968c0486f3 0x23d41a3821d0092) (w 0x388421a86650592 0x52c2c188fb1a12 0xc840b4890304da 0x4b608380130312))))) (q (q (q (q (w 0x2ad48088d6112d9 0x3e9c2fa861f10d2 0x145c332812d0eb6 0x23ec6848e21086a) (w 0x41c1bc890f0b06 0xc840b489030296 0x3c92096c0130312 0xbc7ca85bb0bea)) (q (w 0x145c6848e21025a 0x5dc481858311f6 0x624009832102d2 0x10d4644412d8296) (w 0x3e1c087839d1c42 0x2c8466388f511ce 0x5d46a980ef0a2e 0xdec48188e911f6))) (q (q (w 0x74459040ef8b06 0x404459a40ef81de 0xa340f4826f0b5a 0xa5c602810f1d2e) (w 0x9b433288f5068e 0x23ec21a8175005e 0x1c74675841684df 0x9bc3ad8d5107ee)) (q (w 0xb8c1a08373121e 0x23a40ba8f5b0b06 0x4b407785871206 0x52c0c4815d0026) (w 0x311c46940ef820e 0x304c46d412d9826 0x754092812d06ee 0x25d462a88d4825b)))) (q (q (q (w 0x2c94575895d0ae2 0x20416087e70fda 0x4b45258a3304da 0x17ac3048fb30e4e) (w 0xeb414a80af1af6 0x35441fb802f0e42 0xb942c183c31aa6 0x2be2bc815d1fb2)) (q (w 0x4b646a8b531a15 0x92439389d1172d 0x1c840f78975192a 0x57468f802f05c6) (w 0x2a84694426f85ca 0x9bc1d58295106e 0x3f64017826d025a 0x85c040851702ba))) (q (q (w 0x3c3c1a480bc825b 0x2f615f81e7009a 0x1fbc3ec819502fe 0x1b5421c84330f8e) (w 0x2fc6ee88730dae 0x17d469482651246 0xa5462e810f1f36 0x3d741cc8cc707be)) (q (w 0xbd4096837b1552 0x145c50a815d1fb2 0x15e42c18a330102 0xf0c5258947042e) (w 0x4b605785790b06 0x359469485ef1f5d 0x202c03787c515d6 0x843a281ef1a92)))))) (q (q (q (q (q (w 0xbc425826d024a 0xeb455483830556 0x17fa0f3c2170752 0x2bac4b98ba31aae) (w 0x200c4058acb0f8a 0x9b409287451a92 0x9be10b837b005e 0x16e462a875b1489)) (q (w 0xb6c6098d6911a6 0x2dc172812506ee 0x145c0408776851b 0xbc1cc8f9b1242) (w 0x5742fa80b7051a 0x9bc66382170786 0x160c1e181e707be 0x3bc096815d1fb2))) (q (q (w 0x6240a582c9020e 0x331c7cd41e78026 0xbc488837b0732 0x145c1bb843511ee) (w 0x2bc2c181e7128a 0xb2408380ef025a 0x79e00981890296 0x24a436b81950179)) (q (w 0x2fc4b9826502fe 0xa5462e810f1526 0x3d741cc8cc707be 0x287c17a837b1552) (w 0x1f1c10b80810bea 0x2b2c43987d90fde 0x28e428b8d2910ce 0x3a647d540bd8b06)))) (q (q (q (w 0x377421e8431017a 0x17d428b8081042e 0x4b40f38a39129a 0x5f4164814b015e) (w 0x4c2c183c301de 0x6240ae8fd9020e 0x1f0c1628186815f 0x1411782df005e)) (q (w 0xba05ec08113fa 0x43c5e3412d800a 0x494156419595c6 0x27ec002822f005e) (w 0xddc09641e78592 0x3bc0a581e704df 0x2bc08380130b06 0x1412f802e83cf))) (q (q (w 0x79c50f8a031472 0x3bc08382c90026 0x28ca0f3c0af0b06 0x15e40f38a4b017a) (w 0x52c0098583015e 0x292a057c0ef020e 0x17d422f40bd8af2 0x25340f3c517042e)) (q (w 0x85c4a2425f9472 0x295a146c3771396 0x28ca14bc3770af2 0x97c146894703ce) (w 0x160c0ba81550af2 0x4c0a5810701de 0x2bc49e8b83005e 0x3a40a340af8312))))) (q (q (q (q (w 0x4c0578a5a81d3 0x1a9c16480e881df 0x3a60a589e10792 0x2041368c990305) (w 0x25dc69883bc820f 0x51e2ef8fe11f52 0x1d6c083810f18a6 0xddc4ff8a4714ce)) (q (w 0x5f40f980ef01d2 0xfc0a58389015e 0x51a083c0130786 0x291c5338c530eb6) (w 0x5f41c4810f13fe 0xccc1058b06828f 0x353c20b84190e3a 0x226c694894907ee))) (q (q (w 0x299c3ad8eab10e6 0x41c0aa814713fe 0x20428b826d0312 0x7cc07780e906ee) (w 0x52c1c480af02fa 0x28d400983c3007e 0xf8c4b740e9815e 0x3a41a040ef8782)) (q (w 0x12479f9010820f 0x58c0af8949043a 0x4a449282450322 0x1fc31e88d7021e) (w 0x27fc1a38c0500d6 0x9b421a88ff0592 0x28d41e1810714b6 0x6240a580af01d2)))) (q (q (q (w 0x5ec46b40498026 0x91c5a78a270666 0x2494094863c820f 0x299c47f875b020e) (w 0x41e1368e31086a 0x5740838e131c41 0x3a40248a350786 0x4c0c4814b015e)) (q (w 0x126057801314b6 0x1d6c092820f13fd 0x19f42c9872911fe 0x4c0a58a5b04da) (w 0x2bc024858b148e 0x1a9c2dc816681d3 0x162c52380e914ce 0x12452d826d0cca))) (q (q (w 0x26b4009814b015e 0xe62024c0af007e 0xdec00288ff03a2 0x2bc024802f135a) (w 0x52c0c4803f0026 0xdec72e89388093 0x3a61108406815f 0x301c3288d930ae5)) (q (w 0x280456a8d530e52 0xc2c2a4892701d2 0xbcc4258f9b18ba 0x3344663810f1202) (w 0x24f41cc80af0756 0x26bc0ae8d1d1706 0x15e42c18a3706f6 0x203474d40e994b2))))))) (q (q (q (q (q (q (w 0x1714617885310f2 0x331c4808f9b124e 0x199449e8399015e 0x29a421a837b135e) (w 0x2924074810b1706 0x29642c18a370af2 0xddc2c38900815f 0x2964074c583146e)) (q (w 0x2bc01789af14d2 0x41e2d181c8815f 0x62405781051491 0x4c024814b007e) (w 0x4747bd403f811a 0x160c51b4049879a 0x3a42bc8a48811b 0xe52057c01314d2))) (q (q (w 0x3a60928e8915e2 0x3f1a057c0af14b1 0x236434881750022 0x1efc6db8f7f1296) (w 0x240474886a31032 0x161c04683891302 0x19dc2bc8df71492 0x264c08583cf0542)) (q (w 0x27a405789af14b2 0x365c5004011807e 0xfc05789af0022 0x196438388448023) (w 0x3f477f408d8542 0xdec3838b331642 0x5bc52c40af9d6a 0x2bc16a8057085a)))) (q (q (q (w 0xa8440a8eb5011a 0x19dc394837b1302 0x3f411388a2820b 0x1d941bd80130732) (w 0xbc08286770e52 0x2e0c01f89e90022 0x4164f48011005e 0x249c52482211a35)) (q (w 0x4cc09a81391202 0x331c1ef8b831146 0x28041bd8aa91642 0x37e43b285e7020a) (w 0x27a4008802f0e52 0x4601f86770dd6 0x2fea082c1f911e9 0x268a0a3c3e9042a))) (q (q (w 0x2d9401f4105820a 0x21dc5f640118022 0x9bc479414b9156 0x4c4f589e70b0e) (w 0x5763d9801113ca 0x268401f87651db5 0x39343f5415f82ba 0x27942dc8c1682cf)) (q (w 0x22ac57989e70af2 0x2c244668b3a82f7 0x19741cc8707021e 0xa8c717846f0e42) (w 0x33cc5558b111132 0x27942dc84350e76 0x1ca411787330af2 0x27740bd8167005e))))) (q (q (q (q (w 0x5744d0864502be 0x19dc008801313d6 0x5760cc89e7007e 0x19dc0ae887513ed) (w 0x2dbc52d415d807e 0x1cec4588793135a 0x2a920afc3cf0b72 0x15140fe41678bea)) (q (w 0x1a841638fef04c6 0xfa0bdc081045e 0x39c40bd41899702 0x2c9464e881f10e6) (w 0x1efc3e187c50f8e 0x3d0c73241998cce 0x7460408667106e 0x19720a5c14b0e75))) (q (q (w 0x77a0f3c6dd08d2 0x77e01f81890eca 0x4c0ef81050259 0xfc0c487650022) (w 0x416158847502fa 0x10a20f9cc2b0021 0x2b9c2fd870718ca 0x4401f8677172e)) (q (w 0x7e60ae8df70312 0x3f1c599870718c9 0x1c846fa84c30ade 0x77c0f98df703f2) (w 0x11d408289a30596 0x1d944b4815d0cee 0x4160be803f0312 0x4140efc48f13f5)))) (q (q (q (w 0x41601f81890eca 0x41447a858713fd 0x41601f81890eca 0x31044a48ae51ad5) (w 0x58e2dc83ab02c6 0xdec1be815f005d 0x4140ae80130e42 0x2d74590415f8022)) (q (w 0xbc1e7814a841f 0x397400885b9041e 0x57415089ad086a 0x57408281630b0e) (w 0x28d42c3815f0022 0x52e009858714b6 0x4b20afc54f03e5 0x8041c641639c9a))) (q (q (w 0xbc1e781f384da 0x247c5f742018cce 0x58c100837b1da2 0x442dc815d0026) (w 0xf7c0ba8aa88403 0x83e39f8b7f1276 0xf541cc8bf9122d 0x8bc1bd8ed1041e)) (q (w 0x57410088ef18fa 0x41401f81890eca 0x232100c0110b72 0xdec40a8ed1085a) (w 0x37dc0c4803f0cee 0x7e2046c15d0542 0x23b4107ce5f0e42 0xbc7008e4d11d2)))))) (q (q (q (q (q (w 0x57400882a1011a 0x58c4814227820a 0x57c11382011362 0x4c00881050296) (w 0x23ec0b189a88403 0x52c0af82270402 0x52e08280110026 0x57e0a583011469)) (q (w 0x1f9c418863b03a1 0x5ea100c26d0f7e 0x1dd46018aeb103a 0x2dd40cc81d10fda) (w 0x8045928ab51ce2 0x9b464581130242 0xf3c040822f0cce 0x1401780bd02f7))) (q (q (w 0x4140a582c90026 0xd040a582dd0022 0x4b205ec15f0296 0x296c47f89ad02f6) (w 0x4140088013017a 0xe6205ec15f0592 0xb5402b8fc70272 0x2344be8a47015e)) (q (w 0xbc1bd88151d6a 0xa8401f81890cee 0x3b047e3405782ba 0x25240b5817100ba) (w 0xfc33b897d1dfa 0x251a02ec15d0542 0x1742bc8979041e 0x4415080571c02)))) (q (q (q (w 0x15e0a5810502ba 0x52c02b8cc10179 0x1414b802e80af 0x161c48780131502) (w 0x6243ab8a4514ce 0x3192002c011007e 0x4947e389590666 0xbc52b84c31bea)) (q (w 0x2342bc8df70e42 0x144de82a103f2 0x26745338587121e 0x1d5c0ae867700ae) (w 0x16082803f0312 0x58c47c88151359 0x291c47f816b02e2 0x440098e231882))) (q (q (w 0x5742c58a67020a 0xfc0c48757000a 0x291c0b188fe80af 0x1767d88efd135a) (w 0x414008801300ae 0x140ae858b14ce 0x15e01f81890eae 0x164c082805d0021)) (q (w 0x6243ab858314ce 0x140ae858b007e 0x50c49240138026 0x35a202ec0fd11f2) (w 0x1740b88c41171e 0x291c2dc8b21021e 0x164c53380570026 0x57400885830b16))))) (q (q (q (q (w 0x41401f81890eae 0x2cbc47f4013800a 0x160c5338a471c9a 0xfc0c487570022) (w 0xbc0028475020a 0x16002858b0026 0x6b2008c4b71619 0x3de2009c125079e)) (q (w 0xed4537403f8696 0x1761e58f0080af 0x23633186a71141 0x36f2057c5a5039d) (w 0x17840e940bd8476 0x7400c8c4a81fb 0x141c26d84808033 0x2fa00ec8931062))) (q (q (w 0x9a460d81058daa 0x57636a86ac8297 0x1aba0afc82118cd 0x620b1c313063a) (w 0x2fa0bdc5d30bc2 0x2040f741898db2 0x6b61e08bfa8333 0x7462e785db0031)) (q (w 0x7e67958aa31e09 0x2a1a100c0051475 0x14482420f800a 0x8ee00289ec844f) (w 0x29da12fc0051409 0x144d9426f800a 0x9241b88dde851b 0xab6403802e852f)))) (q (q (q (w 0x17740568ce10135 0xb1633c8dc4857f 0x111a146c28d1375 0x2ac5b480eb00b6) (w 0x366425742cb8e82 0x29c6ca8451089a 0xba16dc2351f4a 0x2aa4017413d827a)) (q (w 0xb7e3af8bc885bb 0xc06110811d05ed 0xd945b481f71a21 0x144424441f795b2) (w 0x1f540e043139196 0xba190c5c51ac6 0x9dc01742838506 0xd061cd802e84ef))) (q (q (w 0xba1b9caa7005d 0x50401743798732 0xdf61cf802e8283 0xba0a7c389029d) (w 0xe240a841438286 0x4d609a802e82a3 0xba099c133005d 0x4fc01741398272)) (q (w 0x5260a4802e827f 0xba13ec27d005d 0xa24017437b86f6 0xa2e1c4828a8513) (w 0xa4a148c3890521 0x317401742938712 0xe4e590802e871b 0xba1cbcbe1005d)))))))) (q (q (q (q (q (q (q (w 0x30ec01743999966 0xe76668802e8737 0xba1cfcd55005d 0x32e4017437f86fe) (w 0xe8e636802e8743 0xba1d2ccd5005d 0xe2474b43b79b22 0xefe756802e8773)) (q (w 0x3a521e1ceb5005d 0x2c4401743e18712 0x101e752802e880b 0xba208cef1005d) (w 0xe24033441f9d86 0x1086589802e80cf 0xba1c4c389097d 0x3e6c01744239afe))) (q (q (w 0x6e00d802e8853 0xba216cf5d005d 0x3aec017443190c6 0x10e641a802e8867) (w 0x1562017c7cf005d 0x1452640298052 0x1052225ca55087b 0x113e3168fd9116a)) (q (w 0xb0e1618c85090d 0xe52021c13b0085 0x1452e439584ce 0x1186410810088b3) (w 0x1032233cda31485 0x60a05cc0d90172 0x131c4b840d9821e 0x2432247c5a108e3)))) (q (q (q (w 0x14c2249c957028e 0x6c54444a18472 0x10d445944a393ea 0x341454c44a78102) (w 0xbe0a6802f14e6 0x29cc12681950741 0x16b40178a9d0b72 0x3274253893317a6)) (q (w 0xac421a87bf0f86 0xbe53f86670102 0x29cc12680d90741 0x16b42e285b91266) (w 0x3b8404e8a9881b3 0x5f44cc81831daa 0x10cc0bf41838102 0x60c0caca73042e))) (q (q (w 0x29fc04082b101b2 0x5340ca40d9805e 0x20401780d9153a 0x130c1cd841e805f) (w 0x2a2206cc99906f6 0x3acc20a41838786 0xbc06c89ba832b 0xbe25189f514ca)) (q (w 0x36610685c51a1d 0xbc0aa81831375 0x64c269418393ea 0x99433380810327) (w 0xa54517813506fa 0x128c53f8183085a 0xbc0aa8e6306e6 0x2a221cdc9f506f6))))) (q (q (q (q (w 0xdec1cd83a1998e 0xbe4fa802f02aa 0x29cc1cdc5f5016d 0x3b5406c8a9d029a) (w 0x60c040802f1266 0x29fc21a89f502fa 0x2314539402f8946 0x21f206cca9d12be)) (q (w 0x944173414d8b8a 0x22a454c814d14e6 0x17142aa8b3d115e 0x36653f899901b2) (w 0x644132806b0325 0x24cc123813d0822 0x10b414a843501b2 0x29fc333890d02d2))) (q (q (w 0x5361088da681b3 0x2994251843301b1 0xdf206cc9f5005e 0x130c13b8a2f0266) (w 0x398c21c80d91376 0x2994017890d02d2 0x2fd2017c9f506f6 0x11c45b440d98bea)) (q (w 0x2da2067c2e3019e 0x11a42b984ef09fa 0x158405581d3019e 0x15240b4818f013e) (w 0x38940c840cf945e 0x29cc06c8933019e 0x37dc15781d50b02 0x28bc1c18e6305c6)))) (q (q (q (w 0x389479c40cf82d2 0x33c1b2809f0322 0x160453985f51cc6 0x5a4517838308ea) (w 0x27c6fa8a88813f 0x27e0b48a2f0706 0x82c1238a2b1265 0x160453985f5013e)) (q (w 0x17d47248618813f 0x82c067c5bb0a32 0x91c499824f11ca 0x23920c1c25114e6) (w 0x5440c88085019e 0x542a781af0422 0x18645728a7e819f 0x11542d6830d0c9a))) (q (q (w 0x364c1c481cd0392 0x15cc28c821b0b4a 0x63c042805b11ca 0x540ea84750a9e) (w 0x5462c08a730bea 0x1d3c5e386c914fd 0x16b42dc8ae3153a 0x86c70c8d6910d2)) (q (w 0x123c0e741938bea 0x375c03085730b4a 0x34ec05580eb01ea 0x644087819311ca) (w 0x3acc38e872102a2 0x267c5a183ad0756 0x29cc00a816903aa 0x5464cc809f0b02)))))) (q (q (q (q (q (w 0xb944728d3b1a99 0x5441558a888423 0x160453980cf1266 0x5460b4809f0306) (w 0x1c2c4e888c70d25 0x239410880f500c2 0xb340c9827b0612 0x1f9453c8523021e)) (q (w 0x3b3438e87210702 0x195414f8ee7163e 0x33c49981510986 0x540c1858114e6) (w 0x7544cc8475013e 0x41c0e9409f82d2 0x2dcc1d640cf85ca 0xc40678eb30fca))) (q (q (w 0x26640ea8e250322 0x2a22018c00d001e 0x36449940cf9fb2 0x5a42c08a730062) (w 0x104c7c94031813e 0x1b2467c874b0c9a 0x32dc2178a7f050e 0x2a744348ae30aaa)) (q (w 0x82c2fa88a70c32 0x91c49985bb0252 0x29cc12788e50a32 0x27c01880cf04a2) (w 0x15ca018c99902d2 0xc4532409f8c4a 0x17bc7cf403193ea 0x20c4434840d0016)))) (q (q (q (w 0x127a005c21d1032 0x98a067c13b0262 0x116453240d983fa 0x4c63af889e820f) (w 0x16e46268bb90a59 0x60e1218b0482a3 0x29920c9c3db16f1 0x299210dc5770b16)) (q (w 0xcdc1e342438aee 0x94635c86fe849f 0x3baa131c93d05b9 0xc7434d43898ee6) (w 0x12e02587868787 0x203a20fc5190efd 0x9247db44338bba 0x2fa238c5df0873))) (q (q (w 0x129e117848f8a2e 0x399a257c1251efd 0x50c0e944bf87ce 0x2dec32344c1814e) (w 0xc9c32f44c3824a 0x15240b78572864f 0x134e28b883a898f 0x1d4226dc12b12f5)) (q (w 0x145c59d44ed8eba 0x3e2a27bc5bb0452 0x1474145118c0a 0x17f44b8451392e2) (w 0x361c1dc88fc8a47 0x199c717828c8773 0x34c40e7452d8cc2 0x177c69e819f0a63))))) (q (q (q (q (w 0x1e0c163454d8e5a 0x51416d455b80ee 0x5dc1528f0c85b7 0x101e203828c854b) (w 0x157e33c85370c69 0x12a2b0c07f1e31 0x962448481004a 0x12e45288f11269)) (q (w 0x8cc497865315fd 0x15a602887b68913 0x226a1ffc08107fd 0xd1c6e78ed708c2) (w 0x1cc029848488c3 0x162e2f88abc8b13 0x98a16bc2d70519 0x8f425642638846))) (q (q (w 0x8061008a428847 0x27d2017c02f12ad 0x7541cf44ad82d2 0x1614521802f020e) (w 0x161c083857b14aa 0x22c146402f820e 0x16362c381068117 0x163e002857f14d5)) (q (w 0x1fea169c2d30519 0x102420783e3067a 0x18a2c8cfef0d3a 0x258c78b8eb303ea) (w 0x123c54c406385be 0x17041118bbc83eb 0x164e2348018891f 0x2e3c4a582151201)))) (q (q (q (w 0x228c114801e8b2b 0x168609e8392803f 0x249a2d1c169020d 0x104446088d9044a) (w 0x4fc0c8808f006a 0x8962d187610416 0x4cc00f8cc714d5 0x1d841bd85a10726)) (q (w 0x24aa208c2250b46 0x4f4099801f198e 0x8942d1876106f6 0x7e20883930452) (w 0x29c1cc8da90391 0x89602c8fd68393 0xe6645f822f11b1 0x104611582311201))) (q (q (w 0x228c1c683bb19c1 0xfec0a181350156 0xb741c983ab1d4e 0xe321ddc37b1302) (w 0x2ac6978ce11022 0x3a9c0a183bf0746 0x23b416e83930756 0x82c1bd83bb045e)) (q (w 0x10441cc8595035e 0xefc1bc4399803e 0xde21ddc1af06f6 0xeec117885b0286) (w 0xdec2ca839902e2 0x50c0e44379803e 0x5ac0b88175111a 0x5ac12e838c82d7))))))) (q (q (q (q (q (q (w 0x255c002894e82d7 0x255c10a890c82e3 0x1410a894e8393 0x82c1bc816b0392) (w 0x89c0e4425d803e 0x7c1bc816b04ba 0x89c486416b8416 0x235a1ccc01f04bb)) (q (w 0xe64115895102ea 0x1446e416b82d6 0x7c12e822b11ca 0x2ac753894e8777) (w 0x17c14f8cdf01d6 0x82c2018e3500b2 0xe3409a8143000a 0x7b467f8224877f))) (q (q (w 0x1d8c6498ba1055e 0xe741c683bf0a72 0xb741c98fb10756 0x82c201837b000a) (w 0x8541dd816b06f2 0x2b47eb41ed8732 0x3a9c56889c11dca 0x14e44cc80c10352)) (q (w 0xdcc2028a2e844b 0xe8416e89991d4e 0xe6410a81ed12ae 0x24320b5c37b02d6) (w 0x24aa0f6c9330442 0x7b400283990442 0xc3a00fc01f02d6 0x13b20b5ca8f06d2)))) (q (q (q (w 0x187a10ac5d90d86 0x33e43a742218202 0xe66002898886f3 0x22721ceca2f084e) (w 0x26621d0c999000a 0x3e8479543998732 0x129425585128777 0xa321d0c3a1093e)) (q (w 0x264c14643bf8d1e 0xe161c283f28823 0x2f3200bc01703f5 0x8fc31c41fb848a) (w 0x109e11a886487e7 0xa5a24fc49d1605 0x23c02142978a6a 0x23e12085108087))) (q (q (w 0x289a120c6671479 0x8f41b344a58492 0x12ae7d887e486cf 0x12e2276c005118d) (w 0x1a644434425884a 0x26e11a809a8973 0x572288c2371231 0x8fc305415d8dae)) (q (w 0x16862dc8fb48b2b 0x58a01fc51d007d 0x8d415f41638636 0x35611780d4857f) (w 0xa22d1c6691809 0xef40e940298246 0x5e61a28178877b 0xa322d3c68d0519))))) (q (q (q (q (w 0xd84146435f86be 0xd8e1b1828c86c3 0xa3213cc2790519 0xd4c146427784ee) (w 0xdae1b5828c86a7 0xa321b6c36d0519 0x1a1c14645cd8d12 0x174e33a828c8b9f)) (q (w 0xa322edc67b0519 0xdbc14645e38d02 0xd5e1ab828c86df 0xa321aac3550519) (w 0x25414640998132 0x246048828c812b 0xa32043c0870519 0xa6c146427d84fa))) (q (q (w 0xa7614e828c8537 0xa32151c2a30519 0x9ec14642a18542 0xa06140828c84f7) (w 0xa3204bc0970519 0xb3c146429f853e 0xb36166828c859f 0xa3216ac2d50519)) (q (w 0xac4157428d85a2 0xa3e158828e855f 0xa42145c2b10515 0xac41ba42918562) (w 0xdd6158869685a3 0xa2a050c2b10141 0xac632586470616 0x196a2f2c36d05a9)))) (q (q (q (w 0x1cc4db45e78542 0x39c4027819a8bd3 0x9b42b382411c6e 0x92c66e419b8102) (w 0xa842ed828c8bdf 0x17fe6fb83a08bfb 0x2542ff460b806a 0xe9c13c8eb28bff)) (q (w 0x30c034461985a6 0xd8404880f48c47 0x3bcc2ab40a98152 0x61c02387b68c4b) (w 0x3ec0928c450f7e 0x9c0118ada8c4f 0x1f445798be28047 0x61c0118627037e))) (q (q (w 0x8e0928c450f7e 0x259a013c68b03bd 0x77e310861f0be2 0x3504263839d0561) (w 0x1b9427884fb1e26 0x118c31681270ce6 0xe7679985568563 0x13c6002858d1209)) (q (w 0xd5e1b1835705e5 0x2fb22d1c3470b45 0x37ea313c435156a 0x2f543bd8073063a) (w 0x1f9c13683470b46 0x18a61e583c11126 0x10d400586f31d45 0x255c10e88690cce)))))) (q (q (q (q (q (w 0x2e54889990662 0x199c41b85e91769 0x18a40058a988663 0x43c21a85ad0b5e) (w 0x3f3447281291266 0x2a244fa866704da 0x2a441e083cb0fce 0x1b6c00545e98c7a)) (q (w 0x18a460d8a9909b2 0x4a4499810f086a 0x199c1368fcd11ca 0x2a244fa83cf153a) (w 0x2a441e083cb0fce 0x1adc4b6400b8c7a 0x37bc429851710f2 0x17a400584990aa6))) (q (q (w 0xf3c4188667086a 0x20bc6cf88850796 0x37ba005c63d000e 0x20bc00584970a1e) (w 0x20c43338435000e 0xf0419885890c7a 0x46433384351522 0x20c43f3863d0256)) (q (w 0x2c33381f28017 0x189c005c17d04ae 0x342452a8b2f0257 0x41c2c08a7302fa) (w 0x1fd474284be83e7 0x367c5658b951836 0x39f40398891112a 0x1aec54c85170b46)))) (q (q (q (w 0x2ac14583790d4a 0x91434281d309a2 0x5f412b817911ca 0x24cc5718d5b1522) (w 0x29542db85ad17be 0x145c7b34257821e 0x100c5398a99151e 0x12fe7fc8b0a8663)) (q (w 0xc5a291c6010a45 0x357c06e815902ae 0x2e4c2bb8a5509b6 0x1f1c3ec879315d6) (w 0x2a4445e88bb1042 0xf2c1e083e9145a 0x159218bccfb022e 0x11362a0844d028a))) (q (q (w 0x159624e86db14aa 0x290c4728fdd16a1 0x168e5938e1a8b13 0x15607a805501e1) (w 0x3c607385a30741 0x28201cc0390515 0x2ac0ca45e98066 0x3aca313c36b01ea)) (q (w 0x68c1d046298156 0x18e615382ab05e6 0x18ee14f81770759 0x4321c8c1130721) (w 0xa8471e410d8346 0x18b41408c788347 0xe0430c463f8ba6 0xd7c1a9829305e6))))) (q (q (q (q (w 0x178c15082d505a6 0xb541c083568527 0xa842ff43579c7a 0xeac14282d48bc7) (w 0x3cdc1d04285875a 0x80c103819d033e 0xa842ed82d48407 0x17fe1e4838e85ab)) (q (w 0x1f32220c8230881 0x21c3be46198542 0xa1614282d28c8b 0xa2a01dc03b0779) (w 0xd7c17942d38082 0x2ac1b0830e8c97 0x9ec324464d84f6 0x2541d046538d92))) (q (q (w 0xc2c16b40958116 0x9dc1c642d7860e 0x4ce0998392860f 0x10b232ac7831ee5) (w 0x126a32ec29f02ee 0x154401246639f22 0x24407640258232 0x7c47940ed814e)) (q (w 0x30c00c4665845e 0x30e02a80f3015a 0x30c29985290031 0xd0c03c8f088187) (w 0x19c606385128a53 0x136e74784db0f05 0x3c3c37484e10fe9 0x96c0148d6502b2)))) (q (q (q (w 0x96e09282f704fe 0x1bfa270c6c90c99 0x466998ef50022 0x193611682171185) (w 0x14ea33ac36b1dd9 0x3d4279830f0992 0x178c142453b8156 0x18b42fd82a102d2)) (q (w 0xdec0d142858ba6 0x2ac1b080f48347 0x5cc7344677846a 0x19ee23782a3010e) (w 0x2241d08491098d 0xca415740898126 0xca6122880e8127 0x17c0494491819e))) (q (q (w 0x19f60b482dc8127 0x3d7a33fc073086d 0x363a340c151079e 0x1f43c0468582e6) (w 0x21c0488e348d0f 0xe8405686448d13 0x8d4346c2db0a26 0x1d0426584728d1f)) (q (w 0x10bc09b8d948997 0x116c2378c7f0742 0x1a462a0893d0ae6 0x114234bc4d90a25) (w 0xe440cd4699828a 0xb2e1658bba8d3f 0x3652350c8271bdd 0x2c741d046a99f9e))))))))) (q (q (q (q (q (q (q (q (w 0xa7c72046ad927a 0xbf41c8446b88d6 0x9a473087db183a 0xfdc31d42fd8052) (w 0xd5c6fb80948723 0x6421abc5db0542 0x19c4079419182d2 0x2cb2338c2351bc2)) (q (w 0xdbc33846b38ebe 0x19c429585128d6f 0x642366c36f1bc2 0xe0c04a83a10276) (w 0x25209dc63b0752 0x73621181cd033a 0x23a2368c82d1bdd 0xdac42746e982ea))) (q (q (w 0x1bc61e5838e8ddb 0x3b4c179819f0911 0x2c3c56c836b06a6 0x12261cc862d0ca6) (w 0x2e4400c860904c1 0x661cc86c70d92 0x2cda380c71b0e95 0x3f646a884150e3a)) (q (w 0x3d52381c39907ee 0x14ac06381a90c12 0x14ae1cc823502ea 0x17c4309859112cd) (w 0x18542c8849a8e0b 0xde22c8c5ed0a1e 0x1c64268885f0072 0x121a01cc74f03a6)))) (q (q (q (w 0x74a1bcc4810cfe 0x39dc2fd84d1019e 0xe64360862d0cde 0x33c0048e76819f) (w 0x10a004cb990d76 0x14c21582c104ca 0x10bc21b8479008a 0x116c2b984c70aa6)) (q (w 0x17ac2f6859106f2 0x22067c39902d2 0x17842484009883a 0x2e441028513017a) (w 0xe64004894d0a56 0x1b5c19b877a817b 0x2d8c57583d2840b 0x129a160c81b103e))) (q (q (w 0x2c321e9c5f10daa 0x206436b8b250de2 0x20f433182d90d5e 0x288c11781ad07a6) (w 0x10de36a8f208857 0x1a945428b0d03fa 0xa6c179874f05ea 0xea41d6871d0702)) (q (w 0xe641f383e307be 0x207c439822088f3 0x55406e87c50f8e 0x14511842b08f2) (w 0x88611781250a2e 0x3d6c35782f51e75 0x6b41e9842b0cc6 0x255c0ba8479045e))))) (q (q (q (q (w 0x4941178221145a 0x412110c5170592 0x161c48241058be2 0x1ba223cc0050857) (w 0x11ac712448182d2 0x250c4bb8d1312e2 0x4ec1fe83fb1dd6 0x255c3b98b910466)) (q (w 0x8842408479121a 0x16bc30784030b5a 0x35c209dc3990b6e 0xf044358663172a) (w 0xbec10e861f020a 0x4ec2fa83e9022e 0xb242db85af0a2e 0x2c343658696820b))) (q (q (w 0xa6c17982f50e9e 0xea41d6871d0702 0xe641ef83e307ce 0x83e1078a988277) (w 0x96c06e4105820a 0x20843e3879315c6 0x187c445887310d2 0x198a110c22f024a)) (q (w 0x17405f861d0a16 0x1bfa02ec1ad17f6 0x198c40e855d1682 0x1742f886110202) (w 0x8042c18a2d0ee6 0x183c20185ad035a 0x41416485b70b5e 0x4ea12dc22f024a)))) (q (q (q (w 0x251409dc1751722 0x10da1fdc2c91422 0xb643a8883d0d4a 0x8bc30f88731042) (w 0x3ddc53f43fd945a 0x9845928d1304e2 0x239416c82f51032 0x142c28e883d161a)) (q (w 0x9c61cc8a2d0592 0x17c408086631211 0x1dcc4ab827107fa 0xf9c1fd8583145a) (w 0x100c2d6825b07c6 0xb242db85af0c1e 0x96e1178125020a 0x17410085831459))) (q (q (w 0x8bc12d85f507d2 0xb242db85af024a 0x1614486425b820a 0x80421bc58307f7) (w 0x2a62100c10504b6 0x4141008a410b06 0x80611d89f4820b 0x1e4c17b4105820a)) (q (w 0x8d4366425b9042 0x2e44366446b80d6 0x87447289570132 0x27d2240c20b0462) (w 0x2392243c1050822 0x11ae7bf818708d6 0x2c343fd850503bd 0x2c9440f887305ee)))))) (q (q (q (q (q (w 0x11ac3df87c50f8e 0xf8c1f489571722 0x77e0928a2d1522 0x1f4439834f02bd) (w 0x14143ff888b0c3e 0x3a3c58687f103fa 0x77c0d687d70796 0x4945168a910dd6)) (q (w 0x183c0be859682bf 0x77e08284110a9e 0x2a241abc39906ad 0x41420884870923) (w 0x1aec27081b4894f 0x2432268c39914fe 0x41420881df094e 0x8bc240890c83bf))) (q (q (w 0x14fc33888e48903 0x103c3558333094f 0x2c3434e8b791032 0x2a442db85af12ce) (w 0x154e0d88125145a 0x14fc47286771dbd 0x187c544850d0542 0xe642f883bf10e6)) (q (w 0xa7c07b83a08c2b 0x36ec3c2815b0ce3 0x3746928a85008e 0x18543e3825b030e) (w 0x13644b886c1088a 0x5d45c881b10aa6 0xf8c1f483e712ae 0x10dc0928a9107be)))) (q (q (q (w 0x16b4208848103be 0x2fea33fc487020a 0x2fa34bc9670d3a 0xd3c388850d0da6) (w 0x1b04410840d0666 0x2e440d889710c2a 0xefc24086eb02ea 0x1f0230ac5f109b2)) (q (w 0x88426f850d069e 0x1fc43ff861512ae 0x1a5c2f88bfb0796 0x11d45168a910dd6) (w 0x10dc092867f035a 0x414208848103be 0xce4253434f890e 0x111219cc1b10666))) (q (q (w 0x12540dc8b170d82 0x56c07b8559085e 0x2d8c0c3806b008e 0x35440c881b15c6) (w 0x2e440d8833918ce 0x4941df848103aa 0x1b4c16240d58732 0x6cc54487c10542)) (q (w 0x3544ab85f50442 0x16bc2d6896703c2 0x28b454886eb0b6e 0x49424081ad08ea) (w 0x2e4419c40d5886e 0x13440f0c31712ae 0x1d5430e850d11ca 0x3542f886d9017e))))) (q (q (q (q (w 0x10dc33f834f0622 0x1044243848103be 0x2432082c1050b5a 0x16bc0af81df8922) (w 0x57e4fa84810b6e 0x194a0efc1df13e9 0x1aec3a781b50e32 0x325a110c39914fe)) (q (w 0x1b0c3df80b510b2 0x3b7c235897106c6 0xa840f381751722 0x303205ac399024a) (w 0x328405f88bd08fe 0x17d416082f10632 0x77c09280b512ae 0xf9c2408a2d1522))) (q (q (w 0x19840af8a8913ea 0x1adc47240b5820a 0x36ea0afc1b10a7e 0x37469287b70ce2) (w 0x21cc03680750f8e 0x57c286861f1116 0x17c44b886c1088a 0x2e440d8855309b2)) (q (w 0xf7c1f183e912ae 0x4942d68481145a 0x2d452189f5086e 0x2fec34e888083bf) (w 0x1bac54881df0cda 0x10dc09281050902 0x18720efc0b51486 0x17c436c875503c2)))) (q (q (q (w 0xc441f380d50442 0x290c4fa843703be 0x19842d68481016a 0x3e043a440b5820a) (w 0x2e444fa897102ea 0x7d42fa80d592ae 0x77e30784030ee6 0x39ec0ef83e901a9)) (q (w 0x196c32c84690da6 0x16b43b98eeb053a 0x18b4330860f0806 0x4145218a891e7a) (w 0xe2206ac399016a 0x26423d41df8732 0xc9419788e5121a 0x82c118822f08d2))) (q (q (w 0xa7406a865b0cb2 0x3cf4544862d03be 0x183c20185ad1486 0x26605a81050cc2) (w 0x1b5c2ae8b410df5 0x40434b8663103a 0x1740d685f10c22 0x3562db85af0b5a)) (q (w 0xa842f38721075d 0x255c0ba8a8908c6 0x49406a83df07d2 0x100c3b989f5086e) (w 0x2a4408286610c1e 0x26405a8a99145a 0x2d411783fa816b 0x3fd428940998132))))))) (q (q (q (q (q (q (w 0x1c5c38787190dc2 0x7863308874816b 0x2b8c5b182fd030d 0x2fec40c881b164a) (w 0x16dc2d7805d0202 0x253a110c1250592 0x241411083e90276 0x16dc2d785ad1446)) (q (w 0x161c5438a3b0592 0x2640f080050476 0x41604c8583020a 0x264082822f08f1) (w 0x3f7480485728133 0x344c4b88dc308d2 0x3b7a082ca431722 0x255c542817505ea))) (q (q (w 0xe6454881170812 0x1a7454281888277 0x4ee150813b0796 0x21cc4108a890bb6) (w 0x141443088430c3e 0x2a4471485c90be2 0x14ac3474189945a 0xec20f0c0e706de)) (q (w 0x290c4728fdd0a32 0x1b7c2008f808443 0x2a7c3888bd90e5a 0x25c436085350aca) (w 0x2a242ed82a103ce 0xdbc0f08957022e 0x8bc2cc85ed0442 0x29542bd890d0806)))) (q (q (q (w 0xb1618c869a8583 0xbec05f83cb0782 0x255c2fa83e9022e 0x143c544810505eb) (w 0x62424b84b10976 0x1ccc52189f50582 0x24341178541035e 0x26452a86eb0af6)) (q (w 0x4ec54441898b5a 0x210c30f88731042 0x27d42f8850510c2 0x28b45488e290b92) (w 0x25c45c882f48277 0x27d454482a103ce 0x1bac24b84b10a1e 0x15dc0c486611486))) (q (q (w 0x29542bd890d045e 0x2ddc7c042c18132 0x75408b8a9f1ea6 0x34f217ac3990806) (w 0x39c1d0852d0e32 0x2f6453f82f512ae 0x25c43608565093e 0x27d454482a103ce)) (q (w 0x1984160813b0b32 0x1ccc2bb8a430312 0x15ec486822f035e 0x1e0a09dc09914aa) (w 0x3dcc02681e502ae 0x2e543688e8e8313 0x255c43586d7022e 0x17ac6898db903ea))))) (q (q (q (q (w 0x12c454c85171522 0x20b45ca8dee83cb 0x45c6948f8d10d6 0x79e28b822f0bea) (w 0x2e440fac5931775 0x12ec0f281e712ae 0x6bc1e98e290962 0x8bc2a08a2d1522)) (q (w 0x243454c8a891486 0x7963998a550af6 0xe842f8867b0441 0x16b425885651c52) (w 0x28b454881af0e66 0x79e52a857b121a 0x39c0f38d1303e9 0x7941f489571722))) (q (q (w 0x8bc2a08a8913ea 0x26452a857b121a 0x13f430641e58276 0x19ec043869100d2) (w 0x26140a2817708de 0x37bc150842f1b2a 0x2e5416c882d13ea 0x21cc4358a891042)) (q (w 0x16642f6861f0442 0x290c28b81e50932 0x8bc548860f0b5a 0x26452a857b121a) (w 0x2d120f2c13b1532 0xe8435481a50ad6 0x196c234846f130a 0x18fc31681df053a)))) (q (q (q (w 0x7943308f3d1512 0x150409d85771486 0x183c20185ad14aa 0x264225413b8132) (w 0x112a04cc13b0af2 0x34946dd413b8af2 0x3b7c3618bfb07be 0x5d454485db0542)) (q (w 0xf34684811d13ea 0x24cc67d89570452 0x3ec73a41a58732 0xb640c0811b0f3e) (w 0x20843e387d504b6 0x222c439807100f2 0x47478582290c3e 0x4020efc517079a))) (q (q (w 0x47452181df138a 0x28b45488d090aee 0x2a6452a8229079a 0x16fc52a8933034a) (w 0x2642d689330b76 0x142dd892a8203 0x15e408080990896 0x43c6ca40998202)) (q (w 0x131429a8fdd1116 0x344c36287170a06 0xdc6ca41018bd6 0x51413c85fd034b) (w 0xd8c0808d730742 0xa8407381751dbe 0x176c684822f13ea 0x38044ab85411512)))))) (q (q (q (q (q (w 0x1dbc2bb81018732 0x24cc30784030b5a 0x2a742dc8a550b82 0x11344b841df8132) (w 0x239433d83a083cb 0x17ac689803f089a 0x11a40f283a0807f 0xfc5dd8d730a86)) (q (w 0x5d407385411f02 0x174c324403f8542 0x1a9c53f862d04f6 0xf7c75381f10d4a) (w 0x27d45448399007e 0x34241178e0112ae 0x77c54c8a55079e 0x2a742dc85c11266))) (q (q (w 0x1ca201fc0990b5a 0x16e422541df8b9a 0x264545803f0af2 0xea201fc03f000a) (w 0xe6475382f30702 0x349c24f89708133 0x159c2288a7e83cf 0x1edc0228f430742)) (q (w 0x32a40c3810f0226 0x28b45d78b6300ee 0xcf406c40778102 0x367420782c71fde) (w 0x39c03b881b10d6 0x8bc700895713ea 0x290c5168a91079e 0x295449985771a12)))) (q (q (q (w 0x16e42e085bd0276 0x401a06cc5ad007e 0x392c43941f58c12 0x210c6e882fa853b) (w 0xb0671485c90a0a 0x2fc17d86690589 0x125c25d850f1bba 0x3e5c32b42c787d2)) (q (w 0x288217ac77306ea 0xbf61f487c10786 0x1fbc3ec804d1c9d 0x3284026c7df117a) (w 0xbf419a82c50fe2 0x199c13682f50dd6 0x8bc548860f14fe 0x290c04084031512))) (q (q (w 0x45c1e083cb07d2 0x3bac15389f485eb 0x79c31687730cbe 0x2a24307840305ea) (w 0x183427d84690732 0xb0424c85990b3a 0x45c1e583c1058e 0x28b4548860f03aa)) (q (w 0x17ac544854f045e 0x2042d680d9153a 0x2a6217ac03f1486 0x43c2b18fab09ae) (w 0xc4611a80ad0866 0x19a453f81e71531 0xc4411043178cce 0x255c5c88d13062e))))) (q (q (q (q (w 0x24cc1178a4305ea 0x36454e85eb1512 0xbd62bb85ad007e 0xbee1a3851705f5) (w 0x1fc4650826d0099 0x79c19a82c514fe 0xc5c17d8a9905fa 0xb0424c85990b3a)) (q (w 0xfa41e583c1058e 0x2a4406c85f5022e 0x2042a7822f145a 0xfc54485771486) (w 0x28fc8028838809b 0xd1c28b8d95085e 0x2041178a99130a 0x370c18885128583))) (q (q (w 0xc5c160822f0442 0x290c2a08d731722 0x12ec08242c58aee 0x18442f88e290962) (w 0xc5c16082c50bda 0x1344ab8b911ae6 0x2a2417a85771486 0x28b4548803f0b5a)) (q (w 0x2a742a0854f045e 0x156a026c93301b2 0x5aa082c8210f8e 0x2a620b5c1b50522) (w 0x1f145cc881f1a5a 0x3f940c3826514fe 0x8bc52180811916 0x2a242bb811d079a)))) (q (q (q (w 0x36454e803f009a 0x19bc35d84c2809b 0x19a419842918c5a 0x2b8c2ae82911532) (w 0xddc3df87c314fe 0x8bc3078a4308ce 0x9c44ab4291824a 0xf8c1f483e713ea)) (q (w 0x16b43b9805d07fa 0x28b4548860f0806 0x16bc11780d9153a 0x16ec49981250b6e) (w 0xa4454c804d14aa 0x36454e804d14aa 0x17601f8a890b5a 0x1dcc06a875308c1))) (q (q (w 0x28b4548860f0806 0x1743088a990b6e 0x13452a8125045e 0x17601f80d9153a) (w 0x49c574832b0711 0x100c54c805d1a46 0x295454482910c1e 0xfc06c8a9d009a)) (q (w 0x7ba02ec3990b5a 0x8bc1368af51872 0x3d444b840d5824a 0x35453f88890d76) (w 0x364c44188e50a6e 0x49430781d507d2 0x29fa138c67908c6 0x2f6406a84950892)))))))) (q (q (q (q (q (q (w 0x23942b985370112 0xfa44fa888318a2 0xa4433c8463024a 0x1114438816a8583) (w 0x370c4b886c1015a 0x9b459488e5046a 0x2e440d884030c62 0x2224289416b8732)) (q (w 0x2e440b58a7f0886 0x9c4160416b88c6 0x494307816b12ae 0x6741d0416b8522) (w 0x109c22281b1839e 0x8d44b886c1015a 0x144a138c5371722 0x222435d84431ea2))) (q (q (w 0x239429b80d514fe 0x118c09283e91106 0xf9c63140d58cf2 0x220c07783cb1116) (w 0x8bc1a280e900f6 0x9c2074c26d024a 0x20ac60d40ef9b86 0x3a4445866b0a1a)) (q (w 0x255c07788e500f6 0x8bc5168a9101aa 0xa443758475024a 0x239206aca8902d6) (w 0x255c5b180ef1226 0x35438285f51036 0x16bc5168a9100ba 0x16ec49981250b6e)))) (q (q (q (w 0x13452a8a890522 0x16b401f80d9153a 0x1766848a54809b 0x4ac52140d5809a) (w 0xe2c12b886881d3 0x1ebc30f83cb0782 0x290c28b86690a9e 0x3542a880e914fe)) (q (w 0x2a7401f804d121a 0x7ec1d040ef81b2 0x2b40e5819d02c2 0xc9a095c165048a) (w 0x147c10484690dc6 0x3140958d1312e2 0x2e440b281e905d6 0x392a095c3990c5a))) (q (q (w 0x94003883900e6 0x87407785f312ce 0x3a453f812b12ae 0x43c2a8817911ca) (w 0x2a745168a910b5a 0x24cc026890d01b2 0x19a406a83470b76 0x2a645218517007e)) (q (w 0x21b42ae8330800f 0x145c334860f0c3e 0x139412840259532 0x206440e8b250aba) (w 0xf9434e4073868e 0x259c0398d2d081a 0x16b410e80250be6 0x16dc2d78a2d1522))))) (q (q (q (q (w 0x2a6428b8669068e 0x1ca077ca9d0c7a 0x28b454887050be2 0x1ce54c85b70b5e) (w 0x21473482a90711 0x23940958e2508de 0x59403980250462 0x18f453f80ef12ae)) (q (w 0x290c3348517000e 0xfc30784030b5a 0x13448680d9153a 0x2a6406a85bb1266) (w 0x13448685850732 0xd143e040079512 0x3fd431a88e50da6 0x10422a828b0652))) (q (q (w 0x2e6433786bb1cee 0x2a740748a7f0c5a 0xe2012c10f0a9e 0x8cc0f98a7f0d76) (w 0x153c54e802512ae 0xfc2d68585021e 0x24cc026890d01b2 0x27d2012c0d50b76)) (q (w 0x23946508245017a 0x18d4382841f0da6 0x206443488b71fea 0x10464b84550516) (w 0x19bc35d8e7704ca 0x18f453f862d1732 0x28b4548803f1486 0x13448680d9153a)))) (q (q (q (w 0x3542dd89330a9e 0x24340038585004a 0x10aa003ca89009a 0x259a012c005024a) (w 0x138c0b180530fc6 0x8bc7b28ac31ec6 0x942158517068e 0x28ec3d285790896)) (q (w 0x2a1c5118a83007e 0x1c2c18007000a 0x35dc16986468083 0x13635d88970e32) (w 0x9431e8a771e52 0x15e42258f4905c6 0x1043ab85831476 0x36401f85ad1516))) (q (q (w 0x1e1cc8007000a 0x963ab86830099 0x1c0028d7914d5 0x1065d282f0807f) (w 0x1a241d0803d0a75 0x7a40e78645033a 0x2ac1b082e3046a 0x2e94744403d8732)) (q (w 0xb2c130404d895e 0xe6411a85470c0e 0x1ce092814680a7 0x29ca042c3e90fad) (w 0x2f6003803f07a2 0x8e42508eb70a25 0x1efa06ac75d0c06 0x37cc53f40d98d46)))))) (q (q (q (w 0x24342be8a4306ee 0x37840e48c8681d3 0x92c1b786030a46 0x49425788e50f1a) (w 0x18dc3df40ef921a 0x2c2c53f843501de 0x1d74074857d1486 0xc1463a40e9921a)) (q (w 0x2f9432388e5050e 0x17a41ef86511106 0x3b441d483ab013e 0x3dd469280390e36) (w 0x3d6c66d86c9104a 0x8e4301890d02ea 0x119a01cc3990c5a 0x27d204fc40d174a))) (q (q (w 0x4942a78a890072 0x2434521837714fe 0x7241f4809e8073 0x15f401cc03912ae) (w 0x2a644868125068e 0x1c53980bd01d2 0x27d2095c03f0b5a 0x1ea440f80b902ea)) (w 0x5cc7c30f8a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2040039),(3,968327252440260661),(4,344405803003166405584720026600471738425497),(5,69124886197237511982585935963206623273),(8,34714767393885434938667962935482419152891448508460),(9,309519165702374330993159348249),(11,1139543212245459137),(12,5132043912580033989117679601164433),(13,127008962437172),(14,125732454690528032190963780),(15,100609676443681),(17,132044846211443892887748190919455863414807),(18,626472924403035518565576253481),(19,136896714440768),(20,1531270604227944453),(21,1207024627612819469),(23,12953264180),(24,74960521948416937849954335),(28,1551071083543001403001319114962687478309341095756533276692),(29,341682879392931493082508784550312372502661),(30,4868332968512300307754740792565800),(31,1121514510956896309),(32,1265547232640491545),(33,7231862353554964619397),(36,34155880939179279103795225),(37,1135023664799686749),(38,210471871973069588414983249937),(41,4665496491564233520239575076937873),(42,7674638256168252833927),(43,517249969199440316075822910370519823327278),(46,16643686424),(49,5192923329041231410319974565560482),(50,279804977834523933116106801160),(51,64987142326133364151984153),(57,3136239259495308714009),(59,4694644460956812871805581199450174383695577113),(66,25692072013785569052319769),(67,79723788034088),(68,8191322753160126275721),(69,84121834545192),(70,126035128889805807785943093),(71,9445746396615620681873),(72,79723788017704),(73,126455045546025),(74,84122438541352),(75,110510113595432),(76,824254400864444566),(77,66498779107938667024400497),(78,4612194980716792684617),(79,5030532777368660598447066291838996),(80,7379382251952721133609),(82,4058720597063177322528),(84,7674624745369370665000),(87,552187755304267865441906606220),(90,5192918377281037429373716636500143),(91,436900846605934617),(92,3133592297391976119626594991562643324610420744),(94,968325052813025333),(95,4058720597062372016160),(97,4868335443787030466444542472159367),(102,571993285661066193087746924678),(103,5160821994237138445644482155934151157630932760708158164130811765782079179360118841362),(106,626470505961059945455249776797),(108,1265558228562255897),(109,257515709381282286892631638024),(110,10330559516384881221654),(111,34155881083305463101202437),(112,29319845655362830996938769),(113,27808430103891370167156744),(114,4612194980717128228937),(115,959367336615452819),(116,344406966280476911413578999939820088205365),(118,62870046285209169761968168),(119,25579100035158570735410387681700452446760174264360),(120,2453371926978828033736139050865492362819371140),(124,59543433953165718772588552),(126,9334975827192111595660),(127,544759510605645776477924532364),(128,23386791817767824331442759411652847489357613277224),(129,1031444175261311109),(130,71946615370704290883761966548881915910),(131,214),(132,250093207855143206098196234260),(133,138555176222816),(134,7748474770410060284051),(136,1117010917370028062),(139,436884902009806879),(141,8215069157966257656968425051930630),(147,1071983720276877513),(149,626462645434168942836910039081),(150,1026874044844417049),(151,8781690634858913194150),(152,9335137974920974434463),(153,100615582801972),(154,86321663205428),(156,117107988783156),(157,16711868500),(158,86321931657268),(159,84122639835188),(160,117108257234996),(161,86321663090740),(163,2398346974699022655508),(164,117107988668468),(165,65799077966111156447896891583153815584),(166,1585320401322631197),(167,7822104116319625445429),(168,15385147560759206092853),(169,1878069770868924493),(174,37783101327077308130410554),(175,614091105309866124841918464016),(179,240188175608624209742031691796),(184,1294366),(189,1139542661952815261),(193,1085491218207752351),(196,239478553862198823068477049721445096407767843881558020),(197,2292179710789637652135441617723417),(200,7932924198398115086472),(201,1878069767647240212),(202,7121267467952263020704),(203,34156213156235533949059120),(204,30528070408617470642561044),(205,284377895766299539827196684444626906325016880376594436),(209,8523364136589279526952),(210,8117535783460008960133),(211,968376734893375635),(212,72845455256526777952116878),(213,4503234730088753546258102210412686),(214,2398355985198288732180),(216,66496823753066853476384900),(217,152464114477142015958780081212701322723377),(218,9335115471767049961634),(219,29319845709414272392757277),(220,8043748802220925706402),(221,6247685326002871438342724295802900),(228,1116979579207557153),(230,4462662485356834677454709325987880),(232,1139542661952872654),(239,140754200338472),(240,40047415470692786307509481039243386920),(241,8707908163810150654085),(242,614084758449376228123637686405),(243,74962293187207959471120597),(244,66497340275412816878534801),(245,8228238736214193242252),(246,1116978479695929377),(247,30527332484806378459922440),(248,4612172442925433061408),(249,9150274166832625000489),(250,8449613206687674048671),(251,4462645154197428393775879282729105),(252,34155733486817281222803473),(254,14942340134597927993410),(256,182),(257,4503165401215386987793049950797956),(258,13577312598339336134697),(263,1966192),(264,614076596539639133972722679824),(265,136354543099976),(266,1139543211976794269),(269,1745097),(271,37783101282028116576018457),(272,337596666116700528635621289864618783801369),(274,41210956487175204050932945395138044039),(275,16711352344),(285,2039990),(288,89464237222577361268318233),(289,16644743369),(295,1000289707807975867736719171613),(300,1589826197356093460),(301,15975173130948329078804),(302,1245208),(303,16711680064),(304,549710363957796167558068674705),(305,594280437793124716511207915572),(308,14610298741271156064322),(311,16711975012),(312,42041866001033267883507938035607249041),(314,10773348923201055662084),(315,95118829191208),(316,95118829854760),(317,125905692565544),(318,90718635196456),(319,11363577191111498047513),(320,125905155432488),(321,95118829854772),(322,8523427204578262851624),(324,125905155432500),(325,774709854475821097),(326,8560081975006121230376),(327,1026915284114505769),(329,4685801179857093704432538341515304),(331,8892253987565024190600),(332,140754468700379),(333,100617059360808),(334,7159948101264211158555420273057800),(335,100616522227752),(336,127005875298344),(337,127004801294376),(338,7932924208295196221575),(342,11946467380),(343,1035923583015108649),(344,2676403882784222319239738964812512095822585897),(346,1135031365005623451),(350,487779811128841541318787465224),(351,527424420677833349357475340401),(353,446499651663900788226638423720145010892808),(356,107),(358,792724804889280552),(359,1044931881714614312),(360,8855301943827497320489),(362,8892371075659052679208),(363,1067480666646577192),(364,122113314206249757130006560),(365,532378599793567362925697572997),(366,104465886789684),(367,1139543211641413805),(368,1806001728584532012),(371,8892344059559316570272),(372,1878056573507633157),(374,180758892994059742028555821076),(375,1153060609002799291),(376,1441187618107940889),(377,102266259734690),(379,96725429056282854917668884),(380,20771337609743357579739415999789916185),(381,4169401049958750429215),(384,96725429056282854917644313),(385,37782510914157413711216669),(387,100616924201000),(393,940933566386292390880713711624),(399,136354073264205),(400,37782068079683264107937804),(416,97867541938228),(422,1153027619761152157),(424,277330607695589446404865884176),(425,106114751782952),(426,97318524297256),(427,8892371093251708624936),(428,633901772789642017668414570641),(429,1085473625552068770),(430,1085469776657268881),(431,106114751766568),(432,97318390079528),(435,8892371081157080768665),(437,106114751537192),(438,132504104607784),(439,132503030603816),(441,95118292983860),(443,3726625148993387438105),(444,446468079780808867878734050117595882135570),(445,12282388532),(446,11007066164),(447,968361341596360756),(450,1139516821147476115),(451,34155733486841473699938324),(454,12282265652),(456,7932969247039175057448),(457,12282134580),(458,11363464594522804396052),(459,100615851122740),(460,163),(461,436895895179730969),(462,3726656680787848798228),(463,1117010918040305694),(464,9798992004),(465,125906363719732),(466,76473819180403598176731188),(474,1711436585461260333),(475,76473450434668909953187892),(476,954848893110493205),(477,30528955852333008231235601),(478,41709335863394957651673433412612554892),(483,14905446626656480772125),(488,136354543099988),(494,519970067997303138912428745599190470869036),(496,8855121764102300934165),(503,32038895686787773401235486),(505,8892235973166648926343),(511,279803768724151291762180300820),(514,10537295924),(515,125906362728488),(520,139104932995112),(526,76473450461726246140805320),(528,14295392308),(529,7932969233844632977544),(530,3136297812335899353094),(532,1080950232232017972),(533,136904634458136),(534,100616455241780),(536,7342628389138921070644),(540,8117526765266241986693),(542,16711843924),(543,18777373909228961172332419005009862681),(544,14647165200672710238212),(547,1035942826683719814),(549,1736788),(551,4685803654226015032211545680773270),(552,8449599695888791535749),(553,262472306053458110236139733022),(555,1026932878649892996),(556,2040022),(558,179225630400518),(559,240188780329932554224498057238),(562,4612140917726900461600),(563,84633957858827069777190932),(568,9335011874131072393349),(569,1035941177416278150),(571,4612122919271846379549),(574,66498963696980992978034821),(580,344405636869954298064583933284158356504616),(581,954878033323925636),(582,8523251546600273862791),(583,4612122911575734722585),(585,74959230671817182565277716),(589,15053020595190753755202),(593,16644874292),(594,9445602261083559796881),(596,1387199398966370324),(597,869295345074798742),(598,136353871503511),(599,84627943648315083336130577),(602,61147003104702867452716371966354128924),(603,1711436583582441549),(604,277331515718263861816842534956),(606,13429734148748914237484),(607,1139543212245614656),(608,8117288054693976645684),(609,841870561897736548819130556441),(611,999917328065290387),(613,569519521055222926080761659551),(615,16912449632),(617,2515298597341651348065471051612188),(618,1139543210634780829),(621,419245490366274176847365094384573421338630),(622,7140240110045289796707033200984080),(624,9335083920729994043432),(627,19647332235236435579535368),(628,227056533880894),(629,1126006022265561242),(630,594283158466672309414565298359),(632,2039832),(633,7637744768020833730696),(634,122608969900183),(635,279803768465896889575868178452),(648,549703714644382320567417708686),(649,14631420108),(656,2271892347914856037619194541916176),(657,1117016417613045964),(660,153825243599987664419887988331581316194313),(661,72845713664078841734471825),(664,72544293960510360868069530),(670,1080987069898621072),(671,1117003217700716560),(674,871608923411475771952847912968),(677,8080498149338322731155),(678,626470203840253963996700598429),(686,3481969),(687,72846562322402519974977681),(688,257513593465923039463133675537),(692,2619734912536380850180),(694,77380587593332082769060007),(696,12986944728737324933137),(708,812163626551371777302206136345),(709,1585320401323024401),(710,2039961),(711,16711868512),(712,435579043897374348013737594402126755700777),(714,4462645154196358469107155039518856),(717,7464498730753579028238997021065296),(719,1860038329325281306),(720,2535578531065224425210870703341584),(721,36557989103176568615828316027817656455),(722,1004404982089474194),(723,136905372803112),(724,16912449560),(725,9224385467181551575197),(741,9150598488680643207209),(743,132506789388328),(745,128108608659496),(746,1139547060267884750),(747,1117016417478754461),(749,132506789404712),(753,69823399006939383589814312),(754,8892375584755567099944),(759,72846082459334432886194312),(765,8560329705974398378119),(767,1387177408666705940),(773,7932924201697455186054),(779,1585320401323024457),(780,8781695141205171683368),(782,4058707070319363227680),(785,62569216823390260020969607),(786,122416283436329225825755142),(787,4219219097729045318078567740932136),(788,58337718276889817516220557),(791,1126026365982359730),(793,2398355975300804952081),(794,8892402627796626940069),(796,571983612852525207852974039172),(797,968378385771323432),(798,3726625148993387438100),(799,1040457422299242536),(805,7121280979301035163688),(806,711647912471568409),(810,435580207154340540889419202633322809311236),(814,968374534258720808),(818,684600474036764705),(826,869299192224423976),(827,62870525909568882736169000),(829,8523364123394603802664),(830,968378385771470900),(832,37782510914149167978160176),(834,8191322758109539328135),(835,18610672720312785016853357644136726537),(836,1080944184649654312),(837,136902150586440),(838,2431073904870263988886923507941674731149860904),(840,245460664067400753745470967110205885263904324142768201),(842,8301967182756440096913),(844,8449599695888791609477),(847,284377895766299539827196684444626906325022927824805892),(848,119997989129282646002180164),(849,1878047777884643353),(852,69219120722232883017269396),(854,8855405533766356091012),(857,9335137974922853458065),(858,13429734148748914294828),(860,307042076661112988414421516332),(871,623994323171112632275012427829),(877,1139547059999326365),(882,8855513641600037798089),(883,131957436039342),(886,7121267459155297443880),(889,12986944720490987782175),(896,140754468831443),(897,5132021624520875510997301821956246),(900,176477790969924),(906,115153910974974218081640473),(927,4612122918172804513823),(928,126457260597391),(930,1387155418031357977),(954,3481897),(961,1823994134176776196),(962,3318039),(968,8117526747124434444435),(969,3547445),(970,12987070831177568526368),(972,3318025),(973,14315015698960621871108),(976,3350797),(977,29319919527918515213860884),(982,3547409),(984,1585320401255530525),(986,99135643833552435346219033),(987,2435105338364073656324),(988,140754468831411),(994,3514649),(995,3547417),(996,84627943648308485461057558),(997,3136252754899148898312),(998,8781695141205171814550),(1001,11806208975237504294929),(1002,3547421),(1004,3547423),(1008,3252519),(1012,8080633258977015341204),(1015,3547433),(1016,1769972931565568044),(1017,14352044320389790793794),(1018,1783483730447679532),(1019,9445746397711977652305),(1022,2271892346101135253292025345753104),(1026,68725181423645),(1040,3547457),(1041,3252549),(1042,1139548160047939757),(1043,3252551),(1056,3318097),(1057,3318109),(1063,869295345208918175),(1087,131957436178623),(1089,2398355975300804935697),(1093,29319919473846178935898120),(1099,9445872513900143747292),(1114,1031448572636569773),(1136,2150158270771006118226982751887364),(1141,139104865755329),(1155,1391667815899537428),(1162,4169450589554852831249),(1193,9335137974922383736992),(1197,9150490364358582894632),(1200,131954348261448),(1201,9335137989766461898914),(1208,136354073264332),(1211,633901773527669423096294776980),(1218,1080981019094589574),(1221,140754468692125),(1223,9445602264933259952303),(1224,954875284611965077),(1226,76473450380641657678979229),(1227,1139547611097202752),(1242,13023815693936053395461),(1247,4612122914324513988633),(1249,4612122919273994256444),(1252,3579082728196763017236),(1258,6896247071900905226262980759437316),(1272,13577312602188096856112),(1283,123709488267348),(1284,13577312602189103489072),(1291,70126147164364328548991125),(1298,279807093712985176152765308945),(1303,136349240836228),(1319,15436882135),(1320,67103315957858958371430554),(1328,1711436585125765173),(1334,76171182117838041390915780),(1355,8117454689530262225029),(1362,240188780772654411993527296020),(1366,6383316631413488566420),(1372,3416445),(1373,279807698175895011507852148768),(1375,4612172460519766851616),(1377,279796513545776008663348224020),(1378,131401304367238),(1381,3383679),(1383,1387141674135953433),(1384,549700692145365843257385468049),(1388,869299742987010207),(1390,176475173322772),(1391,89464679944432381115809817),(1392,3449141),(1393,3416405),(1396,1040457422434017446),(1397,3514721),(1401,3449173),(1402,382843355278901268),(1403,34155881083312061513474077),(1405,12986944727637813633041),(1413,1153060609002873052),(1414,262470492037476332793191841836),(1418,7822122132367738052740),(1421,900799097895395409),(1425,250093207781356229803358027796),(1426,3416373),(1427,544751954487240799467821211788),(1429,2793781),(1431,1253448),(1437,29319845709414273399390228),(1438,3514709),(1445,9224371956933029240979),(1446,69822587381741831979188369),(1450,3121461),(1452,563000534983155732),(1455,4612100382582011887636),(1456,1711436584387518493),(1457,3449113),(1460,62870636653085369849487502),(1461,140754468700339),(1467,105565935476894),(1471,4612100385331395133472),(1474,68010157743385838343037070),(1480,1139531116677685405),(1482,3449161),(1484,1139543212379906212),(1485,257520848090832965900962103304),(1489,983009019136208714960300400665),(1493,29319845686869884097708052),(1495,3449129),(1497,257515709381291294091886379016),(1499,4612172460519766851664),(1501,8191322758108935544991),(1502,4612122918174146920480),(1505,477898356109135971996419629198),(1506,515045321926098099812703469702),(1507,1531279404348022804),(1509,29319845686869884097691656),(1513,229254349103172),(1516,1117010917370028164),(1533,2398355985748044546068),(1534,12987016787981905764384),(1535,4612122919274463854624),(1537,3514697),(1541,1153045212618424477),(1543,1153027619291390109),(1545,34155733495824480477544465),(1546,19647332181193240051105812),(1549,14610298737421724516418),(1552,139104932995301),(1556,169335864131637),(1558,140750441799847),(1559,102762421323924269040902169),(1561,1139548160517644493),(1562,99135643779503741924089881),(1566,4503148070659668846165739286274198),(1570,229254349103124),(1571,1153027618351866001),(1572,72846562295392469364818062),(1574,563000535318700052),(1575,4612100396326712680473),(1580,106389641527147772022104089),(1581,7121298998646541639825),(1583,99136086609449551411879961),(1584,163281033789460),(1588,968374535534575763),(1589,1531274456545533977),(1591,99136086640974748669124625),(1595,257520848017045989605989679112),(1601,72846488539933675336818864),(1605,18135842811238431282331656),(1606,1950105372258115613),(1608,154487558414356),(1614,3481929),(1615,7379400274594278998037),(1619,136353871994952),(1620,10330505466592283009046),(1623,309519165702428384634584989728),(1627,12544240884268099248148),(1629,8560320698771720708229),(1630,187475122028636),(1633,12987070831176427577376),(1634,6653432566578965862614287772098630),(1641,4612194980714980483113),(1643,13614165544744260255752),(1645,8191178623676855869590),(1648,6494006103054195196039),(1652,27808430103891370167156756),(1654,1117023564639813798),(1656,8117346603139205382289),(1658,1135033560404074557),(1659,9298059818841827450941),(1661,436884901539864605),(1662,9298185943824139460677),(1665,10330415389101976133654),(1666,99136086640987943144554504),(1667,12544222866020157857817),(1670,1265562078530797588),(1671,27808430103891370167140360),(1673,1117015317564457119),(1675,9445872497403173912738),(1679,869296994543485073),(1680,123314603042287727034376258),(1681,1117018059497611305),(1682,139104060407987),(1683,1085494519158989007),(1684,1585320400517324825),(1688,131957302001805),(1692,1585320401322631193),(1693,1116998822943662096),(1695,187470759501844),(1696,62871559003799854209179781),(1698,2150116177182228783602249391816713),(1699,1117010915759415428),(1701,77380144848956864352092305),(1704,968380035039117471),(1707,12987016787981436035104),(1708,4612100385329381629981),(1710,557140118928181498678174949518),(1711,1585320401255964704),(1713,237502900961340),(1714,10330559504839942021139),(1716,3579091739247865233428),(1718,13577880060690558484528),(1719,20771479621279251839931340023090495532),(1721,8523395679382683246727),(1726,106390084249001693230407705),(1728,563009331411771440),(1729,10330559509787811454981),(1730,12138412504199987634217),(1732,1531274456545304595),(1733,10330613570575056158737),(1738,990910129817288852),(1741,99135754491495030974652441),(1742,1441220604597854240),(1746,4612100385331193577503),(1749,990910129816895557),(1751,257506036793989630105254789128),(1752,257506036793989633953746812936),(1753,990910129816248341),(1757,7932955736241568268447),(1760,136905372795073),(1765,7932969247040450379935),(1766,1589788262325731336),(1768,14905446628855839596585),(1769,7932955736241568268423),(1770,8892375605650314944687),(1772,1153027619761291439),(1773,1153027619761291423),(1774,257520848090832965900827885576),(1777,614081131044552415654418989201),(1779,11806353092076257116189),(1782,1711436584052072501),(1783,99143944953953997900292164),(1784,257511175503540295367743766536),(1785,1139543212245655772),(1787,118209782268051),(1792,563003284097769503),(1794,136905372770497),(1795,131957436039345),(1798,67103463518287554891948182),(1800,1139543212715376833),(1809,563003286044024861),(1810,1116979029519540358),(1811,1085493418036633764),(1812,2515281262251981731506388558430236),(1813,968389931113570457),(1820,12839492374438441771036),(1821,968378385771577497),(1825,8191322751510859006111),(1826,89464347903039054343864345),(1827,62870046285209169761992837),(1828,1589824000480419869),(1830,4612122914324849532953),(1831,89471357805394803795492870),(1833,257520848090801439051752808456),(1836,15089733919008555704326),(1841,869295345343234198),(1842,6003850754157854623380473691291652),(1845,14610330271413866733609),(1846,119688268305299409180672066),(1851,1085497268072390852),(1875,860288145685758111),(1876,1117012568047149199),(1880,69823804943402543954854023),(1881,869299743725289634),(1887,15089819494548301324294),(1890,13577312604388730609711),(1896,1040449723704950919),(1897,8855482117502895767718),(1898,1116978479696093205),(1899,279807698175895012607363776544),(1902,138001461469350),(1904,8892344059559316570269),(1905,1117016417277452433),(1908,106394622611929981703127072),(1909,9445872502353861918882),(1917,17614238560735380225243086713983975468),(1921,2535563671855448907461402672087084),(1922,12987016787981905371153),(1925,34154847921514998585786385),(1927,14647012049144898576388),(1933,4169401061503622438929),(1934,9445602261084499443874),(1936,279807698323500492044639010848),(1937,9445872497404247556256),(1941,10330613552982870097937),(1946,8818584112559025389730),(1950,1117024664284897353),(1952,8560329707621518287023),(1953,10330505465492771381255),(1954,53171412006145085557749886066492489732),(1957,28412671639275495575904288),(1958,614084758006465190030046634132),(1960,139104060399773),(1963,62569327476838052316414088),(1965,1040432130780553366),(1972,1153060607593390253),(1974,8523220018653901873302),(1979,9335083938325132976273),(1984,1130507972356915350),(1985,10330469431197724491796),(1986,1265567026333163540),(1988,30528513220542283947081736),(1990,1000289707808124493122297569312),(1991,626470203840285498540880658594),(1993,124807321936022),(1995,140754468757724),(1998,1878056573507805204),(2000,1265567024185417748),(2001,70126220964835477874401430),(2004,1153060608667197597),(2005,279803768797938268057018507284),(2006,262472608284849956900842233900),(2009,8855482117502896029894),(2012,67103020796430335752716433),(2013,139103322161345),(2014,67405252188283597323616392),(2015,512564606734553706001419346056),(2017,8523413689382341042342),(2021,76473450434700800018342033),(2025,1000352269719303060980098236441),(2028,8523265057398753345686),(2030,1117002668414541833),(2031,7121235940555177066655),(2032,1153060609606721693),(2035,67102725648525156399890567),(2037,1035913686403522593),(2038,12986944719391476154397),(2039,1441187618040913952),(2044,141304224686144),(2056,1878056576125411401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687977 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b4c7d984f51f45 0x1b1c2e9862d1a4a 0x1f640c441618542 0x2bd442b82731042) (w 0x58453f8435178e 0x3e3442185c70b3a 0x18042918bfb0962 0x1c53985ad0bd6)) (q (w 0x1ccc0928a2d1522 0x27d452183e91532 0x32ec1464161807e 0x3b4c1d08f410502) (w 0xa842e9862d0bf6 0x351c6ae83a082c7 0x29c1d040ed81da 0x30e12584f30186))) (q (q (w 0x187440e855d0969 0x30a0b5c3e905e2 0xfc54440c38d12 0x8e430180ec82f3) (w 0x1a2433b82f281db 0x2b40e7819d033e 0x3b406280c70a26 0x2e4411c867b1dc6)) (q (w 0x146c05c40ed8732 0x3f74115834b095e 0x180c11c80ed11ca 0x3e3a05cca431532) (w 0x30c0b1835506c2 0xe644b88469098e 0x2f14006814e8187 0x2b424e868901fa)))) (q (q (q (w 0xa8477180c31bee 0x3c3c0c040c38496 0x20e441882e90f8e 0x21744148e391bde) (w 0xcec17087f10fea 0x1a8a076c4d30686 0x5640ab8b2509b6 0x5ac60a88190dae)) (q (w 0x3cf421a80ed05e2 0x1cac5a5816314fe 0x1ccc5168a910b32 0x6b40d781611486) (w 0x27d454c812507d2 0x5e405c81c912ae 0x2434074812b0afa 0x2f42d6800714e6))) (q (q (w 0x10425740ed807e 0x3b406188e50696 0x255c0e4816113ea 0x15f452181790172) (w 0x16b40748a990256 0x153c0d7800714e6 0x10601f890d017a 0x14ac15784731c85)) (q (w 0x5d466d857d044a 0x282061c2390c06 0x3042f7866f03c6 0xda405580c30d7e) (w 0x27d429c82610352 0xddc0268a7f11ca 0x180c11c857d1486 0x2f4486800714e6))))) (q (q (q (q (w 0xfc0208a9d079e 0x243409284930732 0x10454e80bd079e 0x194453640c3807e) (w 0x30423983ab1322 0x2eec38c871d0396 0x151c2d581a1170a 0x3b8c055808f0a66)) (q (w 0x290c04c804d11ca 0x5d4315857d19b6 0xf3c2a786030472 0x2a7454c8cd314fe) (w 0xfa42be809e809b 0x27d402689570392 0x30c54c876d068e 0x1c53984030b5a))) (q (q (w 0x10448680bd024a 0x364257404d807e 0x23e52183cf11ca 0x98405480ab0361) (w 0x5e433d85390c06 0x29cc11c857d011e 0x10454e85ad000e 0x13401f890d017a)) (q (w 0x124c01f89f50732 0x2f41e7890d024a 0x23e01f8041153a 0x72c02985d3142d) (w 0xd84055827b0e32 0x9842a385ab0342 0x29fc47289f51dc6 0x18ac52180131e16)))) (q (q (q (w 0x16b430182390afa 0x4942a7800714e6 0x2a741e7890d017a 0x23c3b68a99009a) (w 0xe64201803f0082 0x255c0e480848027 0x10454e83cf0026 0x4e01f890d017a)) (q (w 0x103c0c08529030d 0x10640c87bf0812 0xfc53985810025 0x51c4ab4013800e) (w 0x4741e68603009b 0x1ca029c933121a 0x23947e58957079a 0x2a7435187bf095e))) (q (q (w 0x15f452a8a430b8a 0x24cc48683cd0aea 0x1c539801300a6 0x290a029c5ad007e) (w 0x4741e6857d05da 0x29cc0098933121a 0x14c54c8347000e 0x3e8c7694073807e)) (q (w 0x58c2e9862d0706 0x5d453f8a890542 0x241c1c7408593ea 0x132047c11d079a) (w 0x2954521808f010a 0x4741e685750afa 0x29cc0098933121a 0x1cc01f8053000e)))))) (q (q (q (q (q (w 0x1c01f8a730b02 0x1e4c55c819a800f 0x21a409081130fde 0x15c4445845f10e6) (w 0x1aec05a40138a32 0x18c708403f912e 0x1361cc874d0e3a 0x1344f583771209)) (q (w 0x104416f8025000a 0x3fe4013825f0896 0x16b42bc86eb000e 0x142dc8a8a804b) (w 0x94013c44b14d6 0x3eaa012c0050af2 0x253c026c5f5042e 0x81c2b7850080a7))) (q (q (w 0xc8c192853d0c12 0x1b1c20d83590a26 0x3bac11b875107f2 0x16b449583991316) (w 0x1ce00285830eb6 0xfd43a68c2d1db9 0xe643ad89f31dd6 0x23e1fa898e810b)) (q (w 0x1c74047805313c5 0x142d68eeb0e9a 0x2141cc81250eb6 0x112c2dd858300e6) (w 0x942bc825f0b5a 0x97c3ad81df000e 0x3fc4bb4053800e 0x3542039c7511a62)))) (q (q (q (w 0x3772042c75b16d6 0x17d451d843500fa 0x82c53b894f11ba 0x142528f231636) (w 0xe643ad87290cc2 0x16b40428a871256 0x27b42dd8583000a 0x97c00280530896)) (q (w 0x241400380250af2 0x960028a6b000a 0x9a029c3d90729 0x9600280250af2) (w 0x2a2423482a71f85 0x262c77586c712e2 0xe642d68f971f52 0x2a242b6812e804f))) (q (q (w 0x258c26a89710dc2 0x2161cc8f971316 0x9246708dcb00e5 0xef44728d3b130a) (w 0x21454c8d31144a 0x9c53f826d0cce 0x1a9438e872d1486 0x262c7d48fe10aee)) (q (w 0x1c5068a730b5a 0x1c2d684be804f 0x17ac5dd895680e7 0x317c7d5804d08b6) (w 0x1f0c64e80731532 0x90c5218081030e 0x66452140738a82 0x4740398a7f0aee))))) (q (q (q (q (w 0x29cc01389330446 0x944fa8025121a 0x38a464e8544804f 0x17b42f887c310d6) (w 0x16b47d5818700ee 0x2042a78a2d1522 0x6d2039c04d0cd2 0x30415280590422)) (q (w 0x6404d8d251ba6 0x39c039822d11ca 0x1344ab83f7046e 0x6bc54c87330b5a) (w 0x15dc5218007141a 0x1a141d040598732 0x2e4407381f50d52 0x32744368d2912ae))) (q (q (w 0x3654228842f1a0a 0x15042d68059021e 0x290c28b86690102 0x30ca02cca990aee) (w 0xafc2d18f810992 0x3041038d13015a 0x8b44728d3b0136 0x8dc073854d00e6)) (q (w 0x1344ab83f702ea 0x6bc54c87330b5a 0x15dc5218007141a 0x3412039c39900b2) (w 0x43c6ca842f1b0a 0x19a402c8a7f00e6 0x16b42bb8a430102 0x243453989f51532)))) (q (q (q (w 0x9400380271ff2 0x327422d8cc480b3 0x9a43e18bbb1046 0x3eac0c389570bd6) (w 0x2043348517009a 0x2a4431882431486 0x1ce2a0854f145a 0x36c464581fd049d)) (q (w 0x47411180811f56 0x348c13685771486 0x28b4548807314fe 0x2434499811d0446) (w 0x16449985bf13ea 0x1c0138ff91532 0x3762013c02514e6 0xfe420d405986a6))) (q (q (w 0x1644fa4085846e 0xe645068eeb011f 0x3cf42fa8220813f 0x129452189570416) (w 0x15dc6a880631e46 0xe647f0871d1f52 0x28342d6809f13ea 0xa846fb4063800e)) (q (w 0x2a6544809f82c6 0x2d64c284510741 0x17c4342831f1c51 0x28b454885eb0bda) (w 0x1a3205ec5410a9e 0x80a061cad91f7e 0x27d206ccad91a26 0x18c7fc80a98152))))))) (q (q (q (q (q (q (w 0x30a076ca73000e 0x2e441b58689007a 0x30e1cc82370f22 0x239405e822d0441) (w 0x29cc2d681730186 0x2f65c881af0e66 0x26141d08a971b29 0x290c79e80bc8187)) (q (w 0x16b411b87910186 0x37dc2d240bd8aee 0x2ac1508691039e 0x19d475983f11512) (w 0x11c41248b9513ea 0x3cf4694822110d6 0x17d454c8a430a2e 0x15dc1cc8957042e))) (q (q (w 0x3fe450685ad017a 0x3b40038a7300c6 0xc34057869080c7 0xfc42098d251512) (w 0x5dc31d83ab1d66 0x2a6400a800d053e 0x561cc85771486 0x225c2e7872b007d)) (q (w 0xe647fc896306da 0xa6c41282f2807f 0x35441d6871d0702 0x2be1cc83f702ea) (w 0x7741e381bb0fe9 0x46c0a583ed07d6 0x1e403881571e1e 0x474111888b1a06)))) (q (q (q (w 0x1f543c987c70bea 0x2f628b8d2910e6 0x28342d6803f0151 0xcc0d2403f800e) (w 0x1a4c04c8d2505ae 0xeb435682a10536 0xfdc0ba8d510722 0x3f62bb89f501db)) (q (w 0x255c2bb80bd1485 0x1c50685ad01fa 0x16cc2df8a2d1522 0x9c01f80631266) (w 0x945398a99121a 0x25c4150812e807f 0x1bdc7b48a890da6 0x16439686a505e6))) (q (q (w 0xa643a687511f2e 0x34a4436855d1532 0xa8454440598732 0x15bc352859a80c7) (w 0xe9c1d687211a4a 0x3fe4013808e817b 0x28342d6803f12c6 0x9e1cc8007004a)) (q (w 0x1d3a01fc0250151 0x23e396819f0a62 0x192a06cc0ab01b1 0x5d4427808f19b6) (w 0x17ac2fa8957046e 0x145c08440fd8732 0xa4c54440ff824a 0x2954092888b00d6))))) (q (q (q (q (w 0x92431341098732 0x140c28e88e50a7e 0x295407f8a430212 0x3fe1cc8a7f1532) (w 0x8b44ab86ed11c9 0x3f407f820b042e 0x16ec49985ad13ea 0x1c5068a7314aa)) (q (w 0x37dc04b895a81fb 0x25e1cc82a10526 0x3f207fca431512 0x94013890d007e) (w 0x7a4053814e807f 0x10541758385164e 0x3f61cc823718b6 0x8dc0ba87031511))) (q (q (w 0x24cc2d685f512ae 0x27d45068a550b76 0x940038a73004e 0x1bfc36a86b88213) (w 0x99c15982b71dae 0x21b43c9855d0e8a 0x49430f888b10e6 0x344c7dc89708237)) (q (w 0x9245c883f702ea 0x18e40448e468257 0x13ec27f874309d6 0x130c68f83651a2e) (w 0x19cc15886e50dc6 0x2a24093862d15d2 0x255c5d187bf15c6 0x140c2858c1b0256)))) (q (q (q (w 0x3eac5218f770236 0x9243998a2d1522 0x2a640928c1311ca 0x165a044c3990c62) (w 0x85c4ab812b1eee 0x49460988e50112 0x29cc4868a9914aa 0x46e12c861e8113)) (q (w 0x34ec0e7819d1bc5 0x924095808f015a 0x3e845d1408f91ca 0x142c60d808f12ae) (w 0x28342d6811b0a06 0x16bc5168a91000e 0x304c2dd89330b6e 0x29fc31e8a431532))) (q (q (w 0x14bc047411b824a 0x46c10b89570256 0x22453f863d1486 0x27d40848c1311ca) (w 0x28342d68a99007e 0x4942db85af000e 0x29542dd8933121a 0xfe0128a73004e)) (q (w 0xb7c1b68f1d13e9 0xeec47240898732 0x27d475986b3011f 0xb7c25f8a7f0112) (w 0x4942d6803f1ff2 0x29542dd8933121a 0x945068a73004e 0x27d2013c399000e)))))) (q (q (q (q (q (w 0x28342fa8957069a 0xfe2e08933000e 0x174c31685fb0169 0x290c79e82208113) (w 0xa846fb8089012e 0x12944ab82171512 0x16b401f89f5069a 0x16e452a8007141a)) (q (w 0x2a741cc85c11266 0x22611b8790807f 0x2d402b86a714fd 0x22541038061040a) (w 0xfdc0ba8bbb1156 0x290c04489f500ee 0x17d44ab82370aee 0x16b42f586130be2))) (q (q (w 0x28b45488007141a 0x170449985b10b7a 0x2a742dc8a550a82 0x9c3b5803f1532) (w 0x4260128a73121a 0x197c3738e070109 0x18b4155846f0c12 0x16b405a8a891ae6)) (q (w 0x170449980e70a82 0x1c50685b914aa 0x26c0608bc2810b 0x9b451288e50836) (w 0x21453f8d230d4e 0x16b411b83f702ea 0x16e452a8007141a 0xe6454c85c11266)))) (q (q (q (w 0x145c15e8d94810b 0x290c08780810cd2 0x306a039c24300e6 0x117c7908f0f0daa) (w 0x15dc521851701be 0x1cc53f8d230d4e 0x27d40428957042e 0x28b454885ad0212)) (q (w 0x16e452a85b10b7a 0x1dac01f8a99153a 0x94539890d004e 0x8dc42789f4807f) (w 0x1c50685f512ae 0x213a039c5c11266 0x16c2f24085846e 0x3f7472940b5853e))) (q (q (w 0xb3a06fca4311ca 0x176c15082d5006a 0x3aa01ac36d1512 0x198418480df0492) (w 0x16c05a82cd1d66 0xa7c31d845b00c2 0xd45ec83a10ae6 0x2144ab82170a82)) (q (w 0x15dc1cc836d13ea 0x2d61248cf080b7 0x146405f86d319d9 0x16942b580b511ca) (w 0xf7c75983f10e42 0xe8414f863b0756 0x85c521803517b2 0xdb44fa808512ae))))) (q (q (q (q (w 0x29cc2bb839900b6 0xd40318df6806b 0xdb40398a5513ea 0x24cc0038a0d0b5a) (w 0x29cc54e85b90b82 0x35cc34284ca806b 0xe844fa8bbb07ee 0x8dc2a082430d32)) (q (w 0x8434f405b8112 0x20e41d087ef0f26 0x81c6cd8bb300c2 0xfdc0ba88ab08b6) (w 0x199c4fa80771776 0x15045168a910102 0x29fc653826d12ae 0x255c11b808900b6))) (q (q (w 0x17ac30886130bea 0x29540038a0d0b5a 0x862e089330b72 0x15040f386071ae5) (w 0x1867f38bba80b7 0x8dc29a80ad0b45 0x16c54440738732 0x16c04483a080b7)) (q (w 0x13e40f2405b8d32 0x2eec52882070342 0x15044fa83f702ea 0x35cc54440b5846e) (w 0x24cc2a080b50742 0x28342dc8a550b82 0x7aa05ac5ad000e 0x4a059c1450166)))) (q (q (q (w 0x329c009c07b045a 0xe84039807b91ca 0x2a4405a8d130166 0x8402d8a7f145a) (w 0x1704499803f006a 0x9c54e85b914aa 0x29cc0038a0d121a 0x16b404480250b5a)) (q (w 0x17044998007141a 0x9c54e85b914aa 0x2a2202dc02514e6 0x111c641408988de) (w 0x79c35486410c86 0x152c6ca82b506b6 0x4dc1c18c69021a 0x2f642b980890742))) (q (q (w 0xe642a082430d32 0x4c21c88e48167 0x2a440038a0d0b5a 0x16e452a8a7f145a) (w 0x329c54e85c11266 0x2d654e85b914aa 0x152c14b8ea901e5 0x9241b88503026e)) (q (w 0x37c5cd83a10142 0x116c04480810cce 0x2f642bb85731486 0x16b40598a7f016a) (w 0x17044998007141a 0x842dc8a550a82 0x27d410b803f006a 0x29cc486805b12ae)))))))) (q (q (q (q (q (q (q (w 0x2260128027153a 0x2a24337862d0bf5 0x13bc38840b393ea 0x1aa4320864309f6) (w 0x152c6ca82b506b6 0x4dc1c18c69021a 0x1a645ec80b30742 0x2ce1cc89f50a82)) (q (w 0x28b4548843900f5 0x1fb457586f280f7 0x44c72c8e650936 0x2a4402281ef0242) (w 0x2041368217145a 0x13f47de40b58cce 0x28409b854b0c1a 0x9241b880b50742))) (q (q (w 0x2a4423a801311ca 0x255c4fa8bd9145a 0x1ec6538a73121a 0x16c04480b314fe) (w 0x16f40038a0d0b5a 0x29542e089330b62 0xfc01a80210b72 0x29cc4868027153a)) (q (w 0x17141e84013804a 0x23ac54e89330043 0x960098007141a 0xdac31d862900a9) (w 0x140c6f740278732 0xd6053809101ea 0x140c6fb80270741 0xd45448def0542)))) (q (q (q (w 0x39b4472882706d6 0x234418801d18de 0x29fc3538f3d086a 0x28b454c8a5513ea) (w 0x3fc0038a0d1522 0x15d412680a913ea 0x23ac54e890d004a 0x760098007141a)) (q (w 0x9e065814f1e99 0x114c2718cd71411 0x2c942ff8b0c806b 0x1f246d787bf04ce) (w 0xb0a01fc081024a 0x35ba02ac775193a 0xc6c56f405b8dae 0x65c44d83ef0fde))) (q (q (w 0xed42ff805b0dfa 0xd402a88ad1012 0x239456283490a36 0x16d40928a2d1522) (w 0xd633480810b86 0x3b8c7a680330b29 0xd413080a70d2a 0x2a7430785ad001a)) (q (w 0x5d41fb820711d6 0x283452881a1049a 0xe644ab89f5000e 0x80c01383a0801b) (w 0x2944103819d001a 0x16b44ab83f702ea 0x94126801d1532 0x27d40098007141a))))) (q (q (q (q (w 0x361cc8a55121a 0x1bbc55c8a6100b5 0x1f2401f87bf067e 0x1b5c36a8e6d1e1e) (w 0x9e33485c30b6a 0xce1cc8037089d 0x1f8401acc611c9d 0x9c736800104d6)) (q (w 0x19a404081250daa 0x9e39a838e8003 0x2c9401bc55d0dee 0x19a409287bf0f86) (w 0x22e43c98036807f 0x76c0ec8755117a 0x49401f87c908ce 0x17fa01bc66908ea))) (q (q (w 0x1bd4586805716aa 0x1be201fc337067e 0x1f0c592855d004e 0x9e33481250f7e) (w 0x564787826b0069 0x1f8401f80270f92 0x401b85071cda 0x204334800d0003)) (q (w 0x2a6400e8a2d1522 0x170c2da890d024a 0x28344758a9d14aa 0x15d41098013000e) (w 0x360098a890c5a 0x2a4404086690001 0x29542da8125145a 0x1b940938a888003)))) (q (q (q (w 0x255c25880011486 0x180430185230aea 0x2a6400e890d001a 0x1c50688eb153a) (w 0xddc1e840018026 0x24340008a7f0426 0x3b82000c01d0026 0x944fa800d8732)) (q (w 0x40038a0d0026 0x172000c0130afe 0x594244401382fa 0xc44ab401d8ba6) (w 0x9e0098000804b 0x16b40b2870313e9 0x28342dd8933048e 0x945448001000e))) (q (q (w 0x1c5068a9d165e 0x1e53980270002 0x29cc00385b900b9 0x42c0800102fa) (w 0x6000817d09e2 0x164003c4130179 0x21b42ae8f3d0a2e 0x30bc52a80ed12ae)) (q (w 0xa8453f886915c6 0x27c04b8a4317fa 0x243449982230002 0x9e53989f51532) (w 0xeb4390887f09d9 0x116c0aa85730756 0x2a647ee858902fe 0xeaa01aca431e7a)))))) (q (q (q (q (q (w 0x9e41858bd91a4a 0xdac34482cd032a 0x29542a08027006a 0x1f1c5718b95185e) (w 0x2ff4439886910d6 0x27c53f80971486 0x29cc1118a990002 0x37dc4868933023a)) (q (w 0x9e1cc89f50542 0x22bc04b8aeb1dd1 0x88c0008b61013e 0x9c54e80379532) (w 0x24344998a7313ea 0xfe05780ec804f 0x197a013c0271511 0xe9c39083811e6a))) (q (q (w 0xe8202bc3991d66 0x15c13c8bd90c46 0xd41b58689059a 0x21cc43587c7172a) (w 0x37dc04b8a4317fa 0x11a44fa82a1013e 0x2a64000854103a2 0x2c8a01ac11d0446)) (q (w 0x29fc04b8a430a2e 0xd452a89f5013e 0x88c54c80011512 0x2434499811d14e6) (w 0xdc4fa4027804e 0x24cc0138a9d1512 0x30a013ca73121a 0x3cf402c8015000e)))) (q (q (q (w 0x2a24150809f1bee 0x21ac4368b950aba 0xfc28b89571a72 0x177c4fa85771486) (w 0x1e54c8a730002 0x5d41af83530131 0x44e44015810a 0x544ab8217024a)) (q (w 0x24340038a5513ea 0x2afa003c02714e6 0x27c2fa8a7f0d4e 0x2a2410b80011532) (w 0x2a744fa801512ae 0x29cc4868027000e 0x1fcc3cd81c0800f 0x17c43ea850f0a32))) (q (q (w 0x11dc4588bbd0bda 0x27d2013c3db16c2 0x100c7fc836d1bb6 0x21c3054035800e) (w 0xb544a982cf04aa 0xe642ed836d0542 0x1c544803513ea 0xa8425482ce806b)) (q (w 0x2d84458879313ea 0x176c01a8a9d07b6 0x2434499811d1512 0xd6003836d14e6) (w 0x2f641d0829f0755 0x1ee41878c6904f2 0x1b0c0e281c70386 0x254c20b8eb305be))))) (q (q (q (q (w 0xdb42018ff913ea 0xde1cc8035000e 0x23947ee85191795 0xf643fa403f9486) (w 0x9e418740578792 0xe0c25583a10162 0x18ec1d683a90536 0x2a242ed861880b3)) (q (w 0x1641ef80bf0da6 0x21cc3e3817f02aa 0x17d45db861f0d4a 0x544ab821706da) (w 0x290c4728fdd0a32 0xa845ec87cc80b3 0xc3c54482790bb6 0x3acc05280ab0da6))) (q (q (w 0x17d41b6867507be 0x16e1cc801512ae 0x16410d8d6914a9 0x17d455f86a500b6) (w 0x400a8957042e 0xac05d80d680b3 0x362c787879d00ae 0x2a445218fdd0a32)) (q (w 0x4844728217145a 0x1640928a550436 0x1a943e387ad00b6 0x1cfc69c8abf10e6) (w 0x255c2fa82170002 0xdc54e89f5002a 0x29cc4868007006a 0xecc07d8d44800f)))) (q (q (q (w 0x103c5d58187062a 0x4746f38301037e 0x345a015c22f079a 0x984304868d06aa) (w 0x8d42ef8b91007a 0x37b454e40358732 0x3dc0ab8957006a 0x2a4416c87730f06)) (q (w 0x21cc410822f145a 0x290c62c88691572 0x45068a731532 0x2eac0c3804700f2) (w 0xac499822f007e 0x20843e387930faa 0x2a6428b8c5910e6 0x28b45398a0d1486))) (q (q (w 0xe8201ac0011522 0x39c53f8a890c7e 0x564028895700ca 0x3d140228071030a) (w 0x8bc01a81210226 0x1f54015893313ea 0x21cc41087c70f26 0x290c54c851718b2)) (q (w 0x2a445168a73141a 0x31ac52a402b8002 0x31644348ae30056 0x283454c80011486) (w 0x34fc635402b94e6 0xf3408e857714aa 0x7f430d40358002 0x207c43982d91aae))))))) (q (q (q (q (q (q (w 0x3c1201bc7c50f8e 0x36240418ae310d2 0x1e643c2815b0006 0xa44ea4003808e) (w 0xc16c881915c6 0xdc0c380dd008e 0x8bc4e48125045e 0x2b8c4ea4003824a)) (q (w 0x2952014c869136a 0xac23a82430006 0x28b454880011532 0x29cc4868007141a) (w 0x186c7f68fac8007 0x207c43983011bce 0x1efc3e287c7164a 0xe3a015c3cd045e))) (q (q (w 0x3ec0df87d115c2 0x61c02380790f6e 0x8bc67d802b1f06 0x2a44000811d079a) (w 0x1c5068933145a 0xf65218a73121a 0x1a1a022cb9103c1 0x6040c3831902ae)) (q (w 0x21cc41087c7081a 0x17d469c83cb014a 0x11e117811707d2 0x96c2f685f11df5) (w 0x2ffc5de83e707c6 0xf3c39d8b7f1162 0x11c4ab8045153a 0x28b45488001007e)))) (q (q (q (w 0x11e52186eb045e 0x2e546c585690905 0x1464439886b0f8e 0x1144728fdd15f6) (w 0x27d45218a2d03aa 0x1fd47878184808b 0x1f1c17883190d0e 0xf0405288731042)) (q (w 0xfa42fa8d390796 0x112028c22f022e 0x782022c5df1b56 0x146408088e50ba2) (w 0x2a743b783cf177a 0x44c0288957008a 0x4023810f0242 0x28341178a2d1522))) (q (q (w 0x27d452186eb14e6 0x1c001803d0b2e 0x34fc2ab403d921a 0xf34000857714aa) (w 0x3f4a022c11d141a 0x162c25981fd0366 0x155430d86211abe 0x207c43982f704fe)) (q (w 0x1f143e38b2515c6 0x11e092822f0f7e 0x208412d81fd1fa5 0x188442b851501a6) (w 0x1edc0148d890c36 0x3740c3806d00ea 0x7545c8815f008e 0x8bc5168a910002))))) (q (q (q (q (w 0x2a7409284750dd6 0x27244ab40299c9a 0x29540928029008f 0x283411780010aee) (w 0xc01e80451266 0xe0038a73121a 0x15dc003c3ff1485 0x44998223023a)) (q (w 0x2a640018a73121a 0x1c6d98c768053 0x290c33485170102 0x3c42648d24807b) (w 0x4ac15f80ad1b96 0x351c0608bc313ea 0x255c47284710136 0xf41058217045a))) (q (q (w 0x29cc48680010bbe 0x39aa01ec3990006 0x32bc72283130882 0xe2c3f78ab9172a) (w 0x21cc434886b0792 0x2ff463b8bbd0242 0x145c0408a91000e 0x2392022ca430cd2)) (q (w 0x85c1168957188e 0xf454e876b008a 0x153c54c80030002 0xe644868a730052) (w 0x1efc06e40298aee 0x88c0928c450046 0xf60928c448047 0x1f540de404594aa)))) (q (q (q (w 0x1e8407d88570146 0x1bc69087b70aae 0x61c6ab87b10c42 0x1efc4348d8301ba) (w 0x7e401183d7008a 0x28b452a8223024a 0x532011c0011522 0x295400080231c92)) (q (w 0x3f7a011ca731532 0x31c292851116d2 0x2e4412489711a26 0x7dc07e40458732) (w 0x92402285e10a5e 0x11c022c39911ca 0x295409281f9000e 0x24cc5398a990002))) (q (q (w 0xc50680290046 0x1142cb4051921a 0x7e4028821712ae 0x2a640008a55024a) (w 0xa4011893314e6 0x8e4868003141a 0x311a022c39d14fd 0x85c4e440518732)) (q (w 0x8c3b5805112ae 0x295409281f911ca 0xa45398a990002 0x8e4868003141a) (w 0x20462c86690539 0xd1c1178a43000e 0x2a640118577000f 0x44868a730006)))))) (q (q (q (q (q (w 0xf34024843e8053 0x2ac19682d08093 0x14047ab820701e6 0x344c0dc80c70a4a) (w 0x1661cc823512e2 0x16202dcf770089 0x1ac02d80471722 0xdc06e818702aa)) (q (w 0x1c2018a2d1522 0x7e44728e4d153a 0x8bc0248933024a 0xc0008a9914e6) (w 0x8c486802914aa 0x283411f8130800f 0x2a7469c802b12ae 0x1efc3e3819310e6))) (q (q (w 0x290c01f8081030e 0xc5168a910002 0x4745398223000e 0x24cc2bb8399121a) (w 0x255c10b81668047 0x12e2014c399132a 0x1cdc6618b0d0482 0x1dd443980530bfe)) (q (w 0x1f0c3e38b251572 0x61c2f685f10f7e 0x1ca015c081154a 0xe840308d130bba) (w 0x14ac0ba83f705b6 0xde11b854101ce 0xfe11688e513ea 0x1bac5168a910056)))) (q (q (q (w 0x8c5218029153a 0x24345398003000e 0x85c01540498002 0xa454e804912ae) (w 0x28b454880011486 0x1bac0018a73121a 0x28342bb8023000e 0x188428285908053)) (q (w 0x1f1c40f88730057 0x12655281870f8a 0x4029ca430102 0x15dc1178a2d1522) (w 0xc539890d0052 0x81c27c85728053 0x1fa42ee8d130a26 0x4310886b00ee))) (q (q (w 0x39c0ea8a430a82 0x239202cc9f502ea 0xfdc02c8519006e 0x8dc521810f13ea) (w 0xde506803f141a 0x36547f0803b08ad 0x177c7fc84bf1c22 0x1174241403b89aa)) (q (w 0x12f435a84970a1e 0x221402b882f0482 0x32a40ac8f0f1cb2 0xf643e387ef172a) (w 0x1cfc55f887310d6 0x20409085f51a72 0x255c01d8a9d042e 0x2a440008a43006e))))) (q (q (q (q (w 0x283408786eb145a 0x85c6e68d38806f 0x29cc2bb80368077 0x21ac015861a806f) (w 0x27d407380771036 0x28b454880010bbe 0xae0ea8a43045e 0x22c428288210b21)) (q (w 0xf3c39d8bbd17fe 0x2a44000802b153a 0xae521822f145a 0xec43981590209) (w 0xac4ab822f1a72 0x2a440008a430102 0x44c01b8577145a 0x29cc48680230052))) (q (q (w 0x119a011c0070006 0x88c09280299922 0x1440478a7e8057 0x40158125002e) (w 0x201454e8ff9141a 0x2954001890d14e6 0x255a00bc0070046 0x243453980170736)) (q (w 0xac01a802314aa 0x295453980030002 0x165a00bc90d0046 0x8dc098402b8046) (w 0x17c425c40358732 0x1e543108d5f0966 0x2ae443985550e6e 0xde3df87c715c6)))) (q (q (q (w 0xa5c07a8d4101b1 0x2394035853706e2 0x374795818702aa 0xee1cc8237024a) (w 0xec3df8f9d006d 0x4943758a2d0002 0x1d5201bc9bf07b2 0xaec3698351062a)) (q (w 0x1ac132828b0abe 0xa5c7138295055e 0x17ac6898dcb018a 0xfdc528838303fe) (w 0xf43f388b713ea 0x2434548800114fe 0x8dc6a083f30dd6 0xdc46f1816d033a))) (q (q (w 0xee4728537141a 0xd4418a83190ea9 0xa5c14a806b0576 0xe0c2f58d131b96) (w 0x1f9c45b89f514a2 0x67401d826d1f3a 0x239429b83711bc6 0xf241ec8037045a)) (q (w 0x2a4401a8a9d137e 0x29cc00386eb0006 0x24340118a55024a 0xac50680171266) (w 0x34e401e88688057 0x29cc000802b12ae 0xae486802314aa 0x4945168a9100a5))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c1384035845e 0xde4fa88e50a56 0xee09280011889 0xd43df8f2b006d) (w 0x4947268a9d0002 0xac11780470076 0x295409280171266 0x243400080070046)) (q (w 0x15d4001c00314e6 0x2740548a7e800f 0xc4758a9d0002 0x1c52a8a431532) (w 0x4946484017941a 0x24c1d740238002 0xae3a08bbb0e46 0xd610380610199))) (q (q (w 0x30f428d80f91169 0xfdc10383231a76 0xe643168a51033e 0x15746b68054806f) (w 0xd2428d855710a6 0xcc07a403b8cd2 0x2ac0608ee30742 0xdc01d88e504c2)) (q (w 0x6740d0802b0c5a 0x180c1fb8a51040e 0xe641268a430cd2 0x1cdc2cf815c8067) (w 0x2cf456588af0eaa 0x7640eb8557109a 0x554019895703b6 0x27d401184670f92)))) (q (q (q (w 0x2a640228081145a 0x2d641e488051266 0x448681251486 0x23ac54e800714aa) (w 0x5e50680170006 0x316a011c39915b1 0xe640da40338732 0xee1cc83a4806f)) (q (w 0xb9a01ec3991d4d 0xe6461e403f8732 0x11e1cc8ad0808b 0x982028c3991fb1) (w 0xe6425240538732 0x1661cc835c80af 0x60a02dc3990861 0xe64131405d8732))) (q (q (w 0x1964028a5480c3 0x5e00b857d0005 0x22c43c98acf1219 0x2a741ed80010e76) (w 0x24cc0018a0d11d6 0x283400b89f5001a 0x2cac31240178006 0x311440c82d9071e)) (q (w 0x31143df818700e2 0x2a44000857514aa 0x2a645218003145a 0xf34486811d03da) (w 0xa035c0171266 0x180c029406d87a2 0x104472895709c2 0x2a440008c451e16))))) (q (q (q (q (w 0x49400b8003145a 0x2e45444041921a 0xc03585d9121a 0x9d456e406f802e) (w 0x1e43c187dd05b2 0x4940c38d6500e2 0x1bc4ab8c910796 0x2a4400089f50082)) (q (w 0x18c454c8017145a 0x1ac036890d024a 0x1b403781c91486 0x1e432a4041802e) (w 0x343c410815902ae 0x72442b83e919d2 0x10d4037855512ae 0x40038a55024a))) (q (q (w 0x243400b8a2d1522 0x10453f8a991486 0x1ae6278a548083 0x40208a9d0aea) (w 0x10648680170006 0x12bc38b836f11c9 0x1a8c2ea87bf0a4e 0x1aec2ba8a551616)) (q (w 0x243400b80030eba 0x1be02085cf1486 0x1ae54e800700d5 0xf34486800100de) (w 0x215a037c0171266 0x24345218c2f191a 0x24cc0378a7f00da 0x37ca037c0170002)))) (q (q (q (w 0xc000806b0bb2 0x1bc020890d002e 0x10d468680ee80e3 0x42ba8a55024a) (w 0x1ac00b8003121a 0x104037807114fe 0x290c48680170002 0x1c0148a548083)) (q (w 0x449981ed023a 0x1e4868041002e 0x243403681250071 0xd1c00180070bb2) (w 0xa602080171532 0xa42ba80e914a9 0x1c00b80030bb2 0x243400b800100d6))) (q (q (w 0x4c001c0030afa 0xd7c1a984aa800f 0xc44ab823d109e 0x1c4fa800302d2) (w 0x344a009ca43141a 0x105401a88b5099a 0x1441538825169a 0x354438e83f71f26)) (q (w 0xa60158206802f 0x38ac71d80171511 0x5a44ab823d07ee 0x290c00189f50062) (w 0x5c31e8a7e802f 0x4c52180070252 0xa003ca0d1266 0x24cc03280138af6)))))) (q (q (q (q (q (w 0x1614003c007153a 0x15ec52a40178006 0x290c28b81b70057 0x8a454c80030002) (w 0x5e53980171266 0x5e00b85850005 0x5e00b85810005 0x186c30b88190b21)) (q (w 0x8a47248c45036e 0xb401340398252 0x9e1908b5f05fe 0xc016c35713e9) (w 0xaa00bca89002e 0x2a4451680010072 0x29cc49980071486 0xc2c08003002e))) (q (q (w 0x1062003c0030b0a 0x303c00bc35f0046 0x38344b840238ed6 0x1aec7a8402b9a26) (w 0xa8c758403994fe 0x152404a84231c4a 0x25c423485730e3e 0x283454480071a26)) (q (w 0x327435040418006 0x1e8c42985f104d2 0x17840e6810f196e 0x3cf421a80410962) (w 0x45c8801d14fe 0x145c5448a91145a 0x1c50682471532 0x8c001857b14aa)))) (q (q (q (w 0x1c506824714e6 0x295450680250006 0xc25680030af6 0x17d478d401d9486) (w 0x8cc122895711ca 0x1b9c7cb865e8047 0x1a406580c902f6 0x63c712846f0546)) (q (w 0x1060c889f4804b 0xc04585e313e9 0x8744e440519512 0x2954087802512ae) (w 0x1dcc54480410af6 0xc00380230806 0x2a6400e80510002 0xa1453f401d94e6))) (q (q (w 0x7454e80e513ea 0x2a24001857b14aa 0x12b454c8a731486 0x2a24001802d0006) (w 0xd42f08d12803b 0xe0417187030066 0x35447ad8e2b0ed6 0x2a244fa834d07ee)) (q (w 0xc0038a0d048e 0x960188a0c8047 0x944ab81650045 0x290c001857b14aa) (w 0x182438085728047 0x643a8817b08d2 0x21b436980548033 0x1fc1188afb1576))))) (q (q (q (q (w 0x961a386690a2e 0x1c4fa87730031 0x18b401288e50806 0x29cc54c81f314fe) (w 0xc0b280011512 0x2bcc5ca80ce8033 0x22ac2f888210fde 0x27d439d89c31162)) (q (w 0x2a741e78c4d0232 0x1c5488a2d0032 0x15ec52a86690a2e 0x29fc316802511ca) (w 0x29cc54c800303e6 0x255a00cc0011512 0x2a64539801905f6 0x6600e8a430046))) (q (q (w 0x27d2011c1650055 0x64544800306ce 0x29fc00489f4804b 0x15ec11980191512) (w 0x2a004c003000e 0x7400180012022 0x24005ca731486 0x2834001857b14aa)) (q (w 0xae42414009804a 0x116c217850306f2 0x2ab42b9864f0e2e 0x16642a381a10d7e) (w 0x2a446898971008e 0x1af46a5402b8666 0x10a015c3330056 0x74c51784cd1852)))) (q (q (q (w 0x2b438b8059034e 0xf7c01186bd0a6a 0x22c43c9802b0d02 0x8cc39d86170ede) (w 0x20c4693811902ca 0x27d42fd815110d2 0x43c1e780e111ca 0x45398a0d189a)) (q (w 0xc003857b14aa 0x2a24337862d153a 0x15ec52a800b14fe 0xc0128a0d0012) (w 0x2600c801d1486 0x4c52a80310005 0x290c0048957141a 0x40c2458634803b))) (q (q (w 0x195c6ea8e77006e 0x10745cc86bb0072 0x29454e86d313ea 0x8742fa83e91c02) (w 0x349c53f862d0cde 0x4c52a800b14fe 0x29cc54480070002 0x7400489570032)) (q (w 0xc2c280030b02 0x10d47f58b3a8007 0x29dc5438a3b0a2e 0x1453583b9149a) (w 0x1d6c0ef857f0af2 0x5a003c005140a 0x1932004cc0f046e 0x4944f68b3b00ae))))))) (q (q (q (q (q (q (w 0x244828517086a 0x1f43e5400b9476 0x10d402b821711c6 0x25844f983e112aa) (w 0x293453b800b1216 0x143ad81df0012 0x1c0028a050af2 0x1e2bf800514d6)) (q (w 0xe1a004c13b0005 0x2414005c125045e 0x1451d8013800a 0x140008009150e) (w 0x15fc0028a6b0006 0xc00080070006 0x24ac1818a8a800f 0xc00285171fd6))) (q (q (w 0x2600180051476 0x2a6c11183db004d 0x28a454689611262 0xee4004890b1416) (w 0xc0028579149a 0x4941c340098002 0x253c00a89ec802f 0x145028017042e)) (q (w 0x142bc8a4d120a 0x2454380051476 0x2600180050002 0x8bc28b83cf1779) (w 0x5647e8a3314ae 0x4c47d8c4f1489 0x400486cf002a 0x29ac00380030af2)))) (q (q (q (w 0x1e001857f000a 0xfdc6a883810065 0x28144a788dd13da 0x2c02681f9000a) (w 0x24142bc843d024a 0x5d40144009800a 0x140048a3a8017 0x15fc5358005150e)) (q (w 0xc0008007000a 0x29dc04e8a4c800f 0xc2c380068013 0x1c2c18002800f) (w 0x4e627810a800f 0x169c0028dc11409 0x293200ac003000e 0x13c400bca7706ee))) (q (q (w 0x15e40014019800a 0x15e47028018803b 0x1c375868b002a 0xddc4f540158006) (w 0x1400a8a048033 0x644f240158006 0x39342088a8a8033 0x8e2bc8005149a)) (q (w 0x8c52484110025 0x14482857f0af2 0x293409280488027 0x96040822f1446) (w 0x15e400980050592 0x39346108a448027 0x163c2bc80131466 0x163a009c005120a))))) (q (q (q (q (w 0x92011c2270046 0x4c002801900ce 0x5400e80010046 0x1451d80070006) (w 0x15d453540198006 0x6600c8003000a 0x8c0098005002d 0x1c00c80051476)) (q (w 0x241400a80010006 0xc2c18003000a 0x2994000c0030b1a 0x2a744758a0c8007) (w 0xc0008458800f 0x299c7dd89fe8003 0x4e5c880d48007 0x560c285690909))) (q (q (w 0x5e0b783831cc5 0x100200cc8e108a5 0x37dc08683a90536 0x2a2a00ec3830a92) (w 0x42514023800a 0xe341448060804b 0x5041c940278002 0x15e422c40298002)) (q (w 0x4141402b804a 0xc60008340805b 0xdf2019c00106e5 0x409c40358002) (w 0xe6000813e806f 0xdea020c0010291 0x41c640438002 0x12600082dc808f)))) (q (q (q (w 0xe5a026c0010725 0x41cf40518002 0x15e000837e80ab 0xab202cc0010259) (w 0x41d140618002 0xee000803a80cb 0x1012033c001076d 0x421040698002)) (q (w 0x6e000801a80d7 0x16a036c0010859 0x409a405b8002 0x1c6000813c80df) (w 0x50a039c0010851 0x426040758002 0xbe000802e80ef 0x7a03cc00104f9))) (q (q (w 0x413b401f8002 0x1f6000840680f7 0xc1a03fc0010265 0x432e40838002) (w 0x21e0008664810b 0x19f2044c0010345 0x8642b040018002 0x32c2368c488117)) (q (w 0xe82046c6050dba 0x141c4f8407580ea 0x2461a382f0811f 0x293203ec07d0401) (w 0xae100801b0056 0x442049c57f1419 0x2561ef83a907d2 0x21cc6be84b709b9)))))) (q (q (q (q (q (w 0x2e8c3df87c71572 0x16e46e887f51082 0xbe41a2833d066a 0x10aa04bc5b91b4a) (w 0x26610080250036 0x2a2a032c0650079 0x94100801b1842 0x26e100801b150e)) (q (w 0xb2400f809714d5 0x26c511807d0132 0x25e100801b0056 0x29aa04fc5b914d5) (w 0x27c100801b1a72 0x25c178881f15d6 0x26401582010036 0x194024402b8136))) (q (q (w 0x5c4032c20102ea 0xae012857f0056 0x160c00d82fb1475 0x1f40158201004a) (w 0xae100801b14d6 0x6c0158065129d 0x41c012857f0402 0x6e100801b140a)) (q (w 0x6c702802708b1 0xe8200dc201004a 0xc2012c06b00c2 0x132013c04100f2) (w 0x21401383a1006e 0xa44868059004f 0x6c4fa804314aa 0x10c013402994ca)))) (q (q (q (w 0xa60148a72804f 0x2ddc0c685470355 0xa3c2b9805f05ca 0xe402d80470742) (w 0x4036807f009a 0xcc01e40018036 0x5d402b83a90742 0x132015c0850086)) (q (w 0x1441d0403380e2 0x224544403780d2 0xcc4864039921a 0x17ac0878d688067) (w 0x16ec0b48001009a 0x243401c80331266 0xda000ca0d003e 0x10c04a4033810a))) (q (q (w 0x5d4031806c8073 0x24cc05b85f512ae 0x29cc00080590066 0x299400d802913ea) (w 0xa603c80348003 0xdc58a403d8742 0x13404180611cc6 0xde0178043010a)) (q (w 0xe8201ec0730079 0x21403d8079002e 0x1060378074802f 0x341a023c02713e9) (w 0x170421d86b1197a 0x11c01b89f4809b 0x243402c800114ca 0x6c000802f14e6))))) (q (q (q (q (w 0x11e019823a8003 0x14600084590002 0x24aa02dc01b04dd 0x344205405f9c46) (w 0x1243fe882107be 0x123c1908d63009a 0x33dc64f892102ea 0x21c508894513c6)) (q (w 0x24ac38a873a8093 0x17c4225804919ea 0x16c02f85f50bda 0x160c0258005044e) (w 0x8c50280498592 0x1bac00285790b0e 0x422c80510002 0x11e02384588047))) (q (q (w 0x24d454d811f09ed 0x16a452b8cfd148a 0x2451d404d8036 0x12c002804d0092) (w 0x161c2c18a050036 0x116402380050af2 0x1453580010046 0x8ec00040098002)) (q (w 0x8e0008459004e 0x2a1c4958af71499 0x10442c180051476 0x2422c802300b6) (w 0x1450280510002 0x40028a6b0002 0x15e401b823a8013 0x422c80090002)))) (q (q (q (w 0x6c02c89048013 0x400480050b0e 0xf1475f84e68013 0x170c2da8f030936) (w 0x140048a6a8047 0x1604000c1070002 0x19c23e828e800b 0x6c1378a7e8013)) (q (w 0x4e2ec8012806f 0x16083800504b9 0x37dc01d82a10c5d 0x1841d0854902de) (w 0x6c02180850106 0x27f401389dc8077 0x1262be8000808f 0x12e1b687691815))) (q (q (w 0x3b540f680811f11 0x2832026c17d1486 0xec4fa4051932e 0x430784cf0afe) (w 0x1f2c087800880b3 0x290c0e484350102 0x15fc4c58a5505de 0x5f42ba85d9042a)) (q (w 0x2952004c01b0eba 0x15d42bf8037009a 0x133c01b8009009b 0x42be80590c1e) (w 0x24009804c8013 0x183c26780590afa 0x15fc47540098002 0x133c002800900a2)))))))) (q (q (q (w 0x2608380010c1e 0xe82009c4351a1d 0x2140208bd9003a 0x2140208029003b) (w 0x1ed2014c0010096 0x1c243e9404b8a12 0x12c1ee404d886a 0x206c18e8acb172a)) (q (w 0x22c3e9861d102e 0x12e1f48037068a 0x1465218f8508cd 0x12c09185f90031) (w 0x430786331106 0x1ed2025c3e9000a 0x2b2c5ca875509be 0x1fd46ce88171036))) (w 0x2040ac8f0f0046 0x11c3e908ca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,224),(1,123709420437568),(2,24),(3,136354542354496),(4,1974396),(5,4665503919204469264050270221099049),(6,1085491218207924381),(8,34714767393885434938667962935482419152891448508460),(9,250091696365773224897927086088),(10,3657703346091418375775703495527196019365314564),(11,968380035039010856),(12,17614218290707897049534109228034351108),(13,229),(14,614083246332726872576338460712),(15,12281454625),(16,9150598488681985318941),(17,6277751589081767929587063990111931541308909807085706251788292),(18,14295646342),(19,118211795673128),(20,74962293115125072638746664),(21,968374535870193704),(22,11611185285),(23,1581209),(24,11946721428),(25,118209782194216),(26,1343636),(27,100),(28,1117010917369323583),(29,139102650818600),(30,1080950232030691368),(31,1085491218207924384),(32,10537312390),(33,1499315),(34,549700692219197856098387468438),(35,968379478638592040),(36,1761481),(37,83818033499211880273578242769807530409787282377924625),(38,2048751176628414407002948767047697),(40,614078709503154479208492900372),(41,67103315912816914783772817),(42,136353871831070),(43,118208171581587),(46,132506252222623),(59,990879889489010821),(66,118209782013992),(70,8892371098750877425799),(71,13577312602188029698096),(72,11806425149668885520409),(73,123709488103488),(78,4612194980716792684617),(109,257515709381282286892631638024),(113,27808430103891370167156744),(131,214),(169,1878069770868924493),(197,2292179710789637652135441617723417),(228,1116979579207557153),(246,1116978479695929377),(248,4612172442925433061408),(263,1966192),(271,37783101282028116576018457),(327,1026915284114505769),(356,107),(464,9798992004),(530,3136297812335899353094),(562,4612140917726900461600),(563,84633957858827069777190932),(582,8523251546600273862791),(615,16912449632),(628,227056533880894),(656,2271892347914856037619194541916176),(661,72845713664078841734471825),(686,3481969),(688,257513593465923039463133675537),(720,2535578531065224425210870703341584),(741,9150598488680643207209),(747,1117016417478754461),(782,4058707070319363227680),(793,2398355975300804952081),(961,1823994134176776196),(987,2435105338364073656324),(994,3514649),(1018,1783483730447679532),(1019,9445746397711977652305),(1162,4169450589554852831249),(1283,123709488267348),(1319,15436882135),(1372,3416445),(1377,279796513545776008663348224020),(1391,89464679944432381115809817),(1457,3449113),(1471,4612100385331395133472),(1482,3449161),(1495,3449129),(1513,229254349103172),(1537,3514697),(1562,99135643779503741924089881),(1671,27808430103891370167140360),(1681,1117018059497611305),(1708,4612100385329381629981),(1728,563009331411771440),(1757,7932955736241568268447),(1768,14905446628855839596585),(1784,257511175503540295367743766536),(1846,119688268305299409180672066),(1890,13577312604388730609711),(1896,1040449723704950919),(1898,1116978479696093205),(1927,14647012049144898576388),(1953,10330505465492771381255),(1957,28412671639275495575904288),(1958,614084758006465190030046634132),(1974,8523220018653901873302),(2030,1117002668414541833),(2039,1441187618040913952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2687977 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x1ef42d084df09d1 0xdc21a818501b6 0x39b419a8f4a80b3 0xdc02c8f0f0046) (w 0x36a011c3e90102 0x8c2fc85a10032 0x170c02580510246 0x28b4000860f0b6a)) (q (w 0x290c21a80050102 0x187200cc03708ca 0x1fd46e88df1063a 0xfa40ac8f0f0f06) (w 0x343c08a812301c6 0x1fd440c8fee8047 0xf142328f0f17a6 0x1482025c3e916fe))) (q (q (w 0x61406d87bf02a6 0x8c2fc85f70096 0x343c02683c50246 0x11941f4801916fe) (w 0x20451680010c1e 0xdc5218435000a 0x28340e480290092 0x42ba8a55001a)) (q (w 0xb24004800502fa 0x3562006c95713ea 0x4a00cc0010042 0x5f452a8ed50b8a) (w 0x3f742ba80139266 0x64506803f04a6 0x24cc10680491486 0x44fa8957001a)))) (q (q (q (w 0x15fc0048005006e 0x2c41d0400d8002 0x1147a681d3011a 0x1440878a891eda) (w 0x7c00082390086 0x29540ba86030b5a 0x15f401580570aea 0x13c3db40218002)) (q (w 0x3d32011c5610c66 0x239429580530bae 0x7c51686030046 0x8e40ea8055141a) (w 0x27d42be8a430056 0xb401840238002 0x123415383a1008a 0x8c1ef8dbb0016))) (q (q (w 0x343c0878123022a 0x290c04084350042 0x15c11c802b0afa 0x29540ba80430c06) (w 0x283400f80010aea 0x2e4fa81d500aa 0x862e2803916fd 0x7c005893307aa)) (q (w 0x1542ba8a0d14aa 0x15fc00081d513ea 0x240028001001a 0x172c014400b806e) (w 0x401b800b13ea 0x199c01589f4801b 0x4006857d1486 0x4a006c00b006e))))) (q (q (q (q (w 0x1240138a431fba 0x172c000803f04a6 0x8344fa8019141a 0x66499800112ae) (w 0x27d42ba802114a9 0x17450681ed07aa 0x400689330032 0xdc004800502fa)) (q (w 0x41c000857f0016 0x300c00a4009841e 0x1fb409181150f8a 0x20456f84351586) (w 0x295414a80491486 0x255c1ef85751b76 0x348c1a38091081a 0x10c00280090076))) (q (q (w 0x28b453f89f5003e 0x6c000860f099e 0x362ba80008017 0x10d47a184251869) (w 0x29fc0068a5508ce 0x2b7c047801b1486 0x348c1a380491486 0x2ebc5b1855d0076)) (q (w 0x2c40d881d172a 0x24000860f099e 0x6c4fa801f000a 0x74007803c8017) (w 0x7c41ea89330056 0x100c37580850072 0x2453f86a7003e 0x3b14008400d8036)))) (q (q (q (w 0x15d455c855d14aa 0x40488819103a 0x7c2328d23145a 0x1a9c00683471b02) (w 0x3e00d800914fe 0x62c04e82390fed 0x15d43018a550026 0x290c040800f12ae)) (q (w 0x29fc353800d0092 0xb2400587330eda 0x1bac00089f5003e 0x6c00280090806) (w 0x2e08380010afe 0x15fc00580070001 0xe000800b0006 0x1e00d857f14fd))) (q (q (w 0x36000857f13e9 0x74c03b80ab051d 0x87c48e400f806a 0x11c2c1803313f6) (w 0x40038009141a 0x87c0248a428023 0x281c01a80411266 0x442bf8027002e)) (q (w 0x2c0038005010a 0x24a002c0090002 0x3a005c0010016 0x16b4472824d0082) (w 0x87c04e89151266 0x1245038a43086a 0x24345278ed1004a 0x14005802f0afe)))))) (q (w 0x3402180070d4e 0x6c00480030002 0x20e 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h59 h63 h64 h92 h94 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,Z4070,Z772,Z772⟩,(R Z1603 u127 127),Z2413⟩,⟨⟨Z161,Z3800,Z161,Z161⟩,⟨Z925,Z4146,Z925,Z925⟩,(R Z1839 u44 44),Z2683⟩,⟨⟨(R u65 Z441 65),Z3931,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1084 21),Z2009,Z2887⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4000,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u121 Z1274 121),(R u108 Z2256 108),Z3323⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z789,Z4088,Z789,Z789⟩,Z1659,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,Z971,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z473,Z3949,Z473,Z473⟩,(R u85 Z1157 85),Z2035,(R u121 Z2943 121)⟩,⟨⟨Z648,(R Z4018 u27 27),Z648,Z648⟩,Z1378,(R u101 Z2304 101),Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z812,Z4110,Z812,Z812⟩,Z1737,Z2570⟩,⟨⟨Z331,Z3896,Z331,Z331⟩,(R Z1013 u28 28),(R u37 Z1913 37),Z2793⟩,⟨⟨Z501,Z3966,Z501,Z501⟩,Z1196,(R u121 Z2093 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z697,Z4035,Z697,Z697⟩,Z1501,Z2345,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4128 u43 43),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1797,Z2647⟩,⟨⟨Z388,Z3913,Z388,Z388⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),Z2842⟩,⟨⟨Z543,Z3984,Z543,Z543⟩,Z1220,(R u108 Z2156 108),Z3306⟩,⟨⟨Z742,(R Z4052 u27 27),Z742,Z742⟩,Z1556,Z2375,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z776,Z4074,Z776,Z776⟩,(R (R Z1629 u28 28) u64 64),Z2426⟩,⟨⟨Z174,Z3817,Z174,Z174⟩,⟨Z929,(R (R Z4151 u51 51) u60 60),Z929,Z929⟩,(R Z1844 u44 44),Z2688⟩,⟨⟨(R u65 Z449 65),Z3935,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1108 85),Z2018,Z2900⟩,⟨⟨(R u108 Z598 108),(R Z4004 u51 51),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1288,(R u108 Z2261 108),Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z793,Z4095,Z793,Z793⟩,(R u101 (R u65 Z1698 65) 101),(R u108 Z2474 108)⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,Z981,(R u101 Z1896 101),Z2765⟩,⟨⟨Z478,Z3953,Z478,Z478⟩,(R u85 Z1167 85),Z2046,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z668 u69 69),Z4022,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2322 101),Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z817,Z4115,Z817,Z817⟩,Z1754,(R Z2589 u122 122)⟩,⟨⟨Z343,Z3900,Z343,Z343⟩,Z1019,(R u101 Z1934 101),Z2797⟩,⟨⟨Z505,(R Z3971 u43 43),Z505,Z505⟩,Z1201,(R u121 Z2106 121),(R Z3205 u122 122)⟩,⟨⟨(R Z718 u94 94),Z4039,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1507,Z2354,Z3445⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z896,Z4133,Z896,Z896⟩,Z1808,Z2666⟩,⟨⟨Z396,Z3919,Z396,Z396⟩,(R u85 Z1065 85),(R u37 Z1974 37),(R Z2858 u127 127)⟩,⟨⟨Z548,Z3988,Z548,Z548⟩,Z1224,(R u108 Z2200 108),Z3310⟩,⟨⟨Z753,(R Z4056 u27 27),Z753,Z753⟩,(R u63 Z1563 63),Z2380,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z781,Z4079,Z781,Z781⟩,Z1641,Z2437⟩,⟨⟨Z179,Z3826,Z179,Z179⟩,⟨Z933,(R Z4156 u60 60),Z933,Z933⟩,(R u108 Z1853 108),Z2693⟩,⟨⟨Z460,Z3940,Z460,Z460⟩,Z1129,Z2023,Z2908⟩,⟨⟨(R Z612 u92 92),Z4008,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u108 Z2268 108),Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z797,Z4099,Z797,Z797⟩,Z1723,Z2541⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,Z989,Z1905,Z2770⟩,⟨⟨Z486,Z3957,Z486,Z486⟩,Z1180,Z2051,(R Z3155 u127 127)⟩,⟨⟨Z677,Z4026,Z677,Z677⟩,(R u21 Z1455 21),Z2332,Z3417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z822,Z4119,Z822,Z822⟩,Z1758,Z2630⟩,⟨⟨Z369,Z3905,Z369,Z369⟩,Z1038,(R u101 Z1938 101),Z2804⟩,⟨⟨Z510,Z3975,Z510,Z510⟩,Z1206,Z2135,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z722 u94 94),(R Z4043 u51 51),(R Z722 u94 94),(R Z722 u94 94)⟩,Z1514,Z2362,Z3454⟩⟩,⟨⟨⟨Z150,Z3763,Z150,Z150⟩,⟨Z901,Z4137,Z901,Z901⟩,Z1813,Z2675⟩,⟨⟨Z403,Z3923,Z403,Z403⟩,(R u85 Z1073 85),(R u101 Z1987 101),Z2865⟩,⟨⟨Z555,Z3992,Z555,Z555⟩,Z1228,Z2214,(R Z3314 u127 127)⟩,⟨⟨Z760,(R Z4060 u27 27),Z760,Z760⟩,Z1580,(R u63 Z2390 63),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z785,(R Z4083 u43 43),Z785,Z785⟩,(R (R Z1655 u92 92) u94 94),(R Z2457 u44 44)⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,⟨(R (R Z962 u27 27) u51 51),(R Z4162 u60 60),(R (R Z962 u27 27) u51 51),(R (R Z962 u27 27) u51 51)⟩,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z469,Z3944,Z469,Z469⟩,(R u21 Z1133 21),Z2029,(R u121 Z2939 121)⟩,⟨⟨(R Z639 u5 5),(R Z4012 u60 60),(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2276,Z3357⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z807,Z4106,Z807,Z807⟩,Z1728,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,Z1008,(R u37 Z1909 37),Z2778⟩,⟨⟨Z495,Z3962,Z495,Z495⟩,Z1190,Z2057,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z690,Z4030,Z690,Z690⟩,(R u85 Z1488 85),Z2341,Z3428⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4124 u43 43),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1763,(R Z2642 u123 123)⟩,⟨⟨Z378,Z3909,Z378,Z378⟩,(R u21 Z1044 21),Z1958,(R u63 Z2826 63)⟩,⟨⟨Z517,Z3979,Z517,Z517⟩,Z1216,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3302⟩,⟨⟨Z730,(R Z4047 u60 60),Z730,Z730⟩,Z1518,Z2371,Z3467⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,⟨Z921,Z4142,Z921,Z921⟩,Z1822,Z2679⟩,⟨⟨(R u1 Z408 1),Z3927,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R Z2881 u64 64)⟩,⟨⟨Z560,Z3996,Z560,Z560⟩,Z1232,(R u108 Z2252 108),Z3319⟩,⟨⟨Z765,Z4066,Z765,Z765⟩,Z1587,(R u63 Z2402 63),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z773,Z4071,Z773,Z773⟩,Z1606,Z2415⟩,⟨⟨Z164,Z3810,Z164,Z164⟩,⟨Z926,(R Z4148 u51 51),Z926,Z926⟩,(R Z1840 u44 44),Z2684⟩,⟨⟨(R u65 Z443 65),Z3932,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1085 21),Z2011,Z2889⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4001,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u121 Z1277 121),(R u108 Z2257 108),Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,(R Z4089 u51 51),Z790,Z790⟩,(R u37 (R u1 Z1666 1) 37),(R u108 Z2462 108)⟩,⟨⟨(R Z270 u5 5),Z3868,(R Z270 u5 5),(R Z270 u5 5)⟩,Z972,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z474,Z3950,Z474,Z474⟩,(R u85 Z1158 85),Z2043,(R u121 Z2944 121)⟩,⟨⟨Z650,Z4019,Z650,Z650⟩,Z1381,(R u101 Z2311 101),Z3384⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,⟨Z813,(R Z4111 u60 60),Z813,Z813⟩,Z1750,Z2573⟩,⟨⟨Z333,Z3897,Z333,Z333⟩,(R Z1014 u28 28),(R u37 Z1915 37),Z2794⟩,⟨⟨Z502,Z3968,Z502,Z502⟩,Z1197,(R u121 Z2096 121),Z3186⟩,⟨⟨Z701,Z4036,Z701,Z701⟩,Z1503,Z2346,Z3436⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3752,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4129 u43 43),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1799,Z2659⟩,⟨⟨Z389,Z3914,Z389,Z389⟩,(R u85 Z1060 85),(R u37 Z1969 37),Z2851⟩,⟨⟨Z544,(R Z3985 u27 27),Z544,Z544⟩,Z1221,(R u108 Z2158 108),Z3307⟩,⟨⟨Z743,(R Z4053 u27 27),Z743,Z743⟩,(R u63 Z1557 63),Z2376,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z777,Z4075,Z777,Z777⟩,(R Z1630 u64 64),(R Z2429 u127 127)⟩,⟨⟨Z175,Z3820,Z175,Z175⟩,⟨Z930,(R Z4152 u51 51),Z930,Z930⟩,Z1845,Z2690⟩,⟨⟨(R u65 Z450 65),Z3936,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1109 85),Z2019,Z2902⟩,⟨⟨(R u108 Z600 108),Z4005,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1305,(R u108 Z2263 108),Z3331⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z794,Z4096,Z794,Z794⟩,(R u101 (R u65 Z1703 65) 101),Z2485⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,Z982,(R u101 Z1898 101),Z2766⟩,⟨⟨Z479,(R Z3954 u51 51),Z479,Z479⟩,(R u85 Z1168 85),Z2047,(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),Z4023,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1391 u92 92) u123 123),Z2325,Z3397⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z818,Z4116,Z818,Z818⟩,Z1755,(R Z2591 u122 122)⟩,⟨⟨Z344,Z3901,Z344,Z344⟩,Z1021,(R u101 Z1935 101),Z2799⟩,⟨⟨Z507,Z3972,Z507,Z507⟩,Z1202,(R u121 Z2109 121),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z719,(R Z4040 u43 43),Z719,Z719⟩,Z1511,Z2358,Z3447⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z897,(R Z4134 u51 51),Z897,Z897⟩,Z1809,(R (R Z2668 u51 51) u60 60)⟩,⟨⟨Z400,Z3920,Z400,Z400⟩,(R u85 Z1066 85),Z1983,Z2859⟩,⟨⟨Z550,Z3989,Z550,Z550⟩,Z1225,(R u108 Z2201 108),(R Z3311 u127 127)⟩,⟨⟨Z754,(R Z4057 u27 27),Z754,Z754⟩,(R u63 Z1569 63),Z2382,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z4080,Z782,Z782⟩,Z1642,Z2439⟩,⟨⟨Z180,Z3827,Z180,Z180⟩,⟨Z934,(R Z4157 u60 60),Z934,Z934⟩,(R u108 Z1859 108),Z2694⟩,⟨⟨Z462,Z3941,Z462,Z462⟩,(R u21 Z1130 21),Z2025,Z2909⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,(R (R Z1313 u25 25) u58 58),(R u108 Z2269 108),Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z804,Z4103,Z804,Z804⟩,Z1724,Z2553⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,Z1001,(R u37 Z1906 37),Z2771⟩,⟨⟨Z488,(R Z3958 u60 60),Z488,Z488⟩,Z1182,Z2052,Z3158⟩,⟨⟨Z678,(R Z4027 u51 51),Z678,Z678⟩,(R u21 Z1461 21),Z2333,Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z823,Z4120,Z823,Z823⟩,Z1759,Z2636⟩,⟨⟨Z372,Z3906,Z372,Z372⟩,(R Z1039 u92 92),(R u101 Z1939 101),Z2806⟩,⟨⟨Z511,Z3976,Z511,Z511⟩,Z1213,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u63 Z3231 63)⟩,⟨⟨(R Z723 u94 94),Z4044,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1515,Z2365,Z3456⟩⟩,⟨⟨⟨Z151,Z3764,Z151,Z151⟩,⟨Z903,(R Z4138 u60 60),Z903,Z903⟩,Z1814,Z2676⟩,⟨⟨Z404,(R Z3924 u27 27),Z404,Z404⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),Z2869⟩,⟨⟨Z556,Z3993,Z556,Z556⟩,Z1229,(R Z2222 u123 123),(R Z3315 u127 127)⟩,⟨⟨Z761,(R Z4061 u27 27),Z761,Z761⟩,Z1582,Z2391,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z786,(R Z4084 u43 43),Z786,Z786⟩,(R Z1656 u94 94),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z186,Z3832,Z186,Z186⟩,⟨Z967,Z4163,Z967,Z967⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z470,(R Z3945 u27 27),Z470,Z470⟩,(R u21 Z1140 21),Z2030,(R u121 Z2940 121)⟩,⟨⟨(R Z643 u5 5),Z4013,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2278 37),Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z808,(R Z4107 u51 51),Z808,Z808⟩,Z1729,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,(R Z1010 u28 28),(R u37 Z1910 37),Z2790⟩,⟨⟨Z496,Z3963,Z496,Z496⟩,Z1191,Z2058,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z692,(R Z4031 u60 60),Z692,Z692⟩,(R u85 Z1490 85),Z2342,Z3430⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4125 u43 43),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1765,(R Z2644 u123 123)⟩,⟨⟨Z379,Z3910,Z379,Z379⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R Z2829 u51 51)⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z3981,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,Z1217,(R (R Z2142 u41 41) u58 58),Z3303⟩,⟨⟨Z731,Z4048,Z731,Z731⟩,Z1519,Z2372,Z3491⟩⟩,⟨⟨⟨Z158,Z3782,Z158,Z158⟩,⟨Z922,Z4143,Z922,Z922⟩,Z1830,Z2680⟩,⟨⟨(R u1 Z417 1),Z3928,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R Z2883 u64 64)⟩,⟨⟨Z562,(R Z3997 u43 43),Z562,Z562⟩,(R u121 Z1265 121),(R u108 Z2253 108),Z3320⟩,⟨⟨Z766,Z4067,Z766,Z766⟩,Z1591,(R Z2404 u43 43),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R Z4072 u51 51),Z774,Z774⟩,Z1608,Z2417⟩,⟨⟨Z172,Z3813,Z172,Z172⟩,⟨Z927,(R Z4149 u51 51),Z927,Z927⟩,(R Z1842 u44 44),Z2685⟩,⟨⟨(R u65 Z446 65),(R Z3933 u51 51),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1103 85),Z2016,Z2893⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4002,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u121 Z1280 121),(R u108 Z2258 108),Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,(R Z4090 u51 51),Z791,Z791⟩,(R u37 (R u1 Z1672 1) 37),(R u108 Z2467 108)⟩,⟨⟨(R Z272 u5 5),Z3873,(R Z272 u5 5),(R Z272 u5 5)⟩,Z979,(R u101 Z1894 101),Z2753⟩,⟨⟨Z475,(R Z3951 u43 43),Z475,Z475⟩,(R u85 Z1159 85),Z2044,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z651,Z4020,Z651,Z651⟩,Z1384,(R u101 Z2317 101),Z3385⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨Z814,Z4112,Z814,Z814⟩,Z1751,Z2586⟩,⟨⟨Z334,Z3898,Z334,Z334⟩,(R Z1015 u28 28),(R u101 Z1932 101),Z2795⟩,⟨⟨Z503,Z3969,Z503,Z503⟩,Z1199,(R u121 Z2100 121),Z3187⟩,⟨⟨Z710,Z4037,Z710,Z710⟩,Z1504,Z2348,Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z883,(R (R Z4130 u43 43) u60 60),Z883,Z883⟩,Z1800,Z2660⟩,⟨⟨Z391,(R Z3915 u60 60),Z391,Z391⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R Z2853 u127 127)⟩,⟨⟨Z545,(R Z3986 u27 27),Z545,Z545⟩,Z1222,(R Z2168 u122 122),Z3308⟩,⟨⟨Z747,(R Z4054 u27 27),Z747,Z747⟩,Z1561,Z2377,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R Z4076 u60 60),Z778,Z778⟩,(R (R Z1631 u28 28) u64 64),(R Z2432 u127 127)⟩,⟨⟨Z177,Z3823,Z177,Z177⟩,⟨Z931,Z4154,Z931,Z931⟩,(R u108 Z1846 108),Z2691⟩,⟨⟨Z455,(R Z3937 u60 60),Z455,Z455⟩,(R u85 Z1112 85),Z2020,Z2906⟩,⟨⟨(R u108 Z604 108),Z4006,(R u108 Z604 108),(R u108 Z604 108)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u108 Z2265 108),Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z795,(R Z4097 u60 60),Z795,Z795⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121)⟩,⟨⟨Z288,Z3877,Z288,Z288⟩,Z983,(R u101 Z1901 101),Z2767⟩,⟨⟨Z481,Z3955,Z481,Z481⟩,(R u85 Z1170 85),Z2049,(R u121 Z3138 121)⟩,⟨⟨(R Z670 u69 69),(R Z4024 u43 43),(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1392 u92 92) u123 123),Z2329,Z3399⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z819,(R Z4117 u51 51),Z819,Z819⟩,Z1756,(R Z2592 u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z3902 u27 27),(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2802⟩,⟨⟨Z508,Z3973,Z508,Z508⟩,Z1203,Z2112,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z720 u94 94),Z4041,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1512,Z2359,Z3449⟩⟩,⟨⟨⟨Z146,Z3761,Z146,Z146⟩,⟨Z898,Z4135,Z898,Z898⟩,Z1810,(R (R Z2672 u51 51) u60 60)⟩,⟨⟨Z401,Z3921,Z401,Z401⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z2862⟩,⟨⟨Z551,Z3990,Z551,Z551⟩,Z1226,(R u108 Z2203 108),(R Z3312 u127 127)⟩,⟨⟨Z756,(R (R Z4058 u27 27) u51 51),Z756,Z756⟩,(R u63 Z1573 63),(R u63 Z2385 63),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,Z4081,Z783,Z783⟩,(R (R Z1653 u92 92) u94 94),Z2444⟩,⟨⟨Z181,Z3828,Z181,Z181⟩,⟨Z936,Z4158,Z936,Z936⟩,Z1867,Z2698⟩,⟨⟨Z463,Z3942,Z463,Z463⟩,(R u21 Z1131 21),Z2026,Z2910⟩,⟨⟨Z621,Z4010,Z621,Z621⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2271 108),Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z805,(R Z4104 u43 43),Z805,Z805⟩,Z1726,Z2554⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,Z1002,(R u37 Z1907 37),Z2776⟩,⟨⟨Z491,Z3959,Z491,Z491⟩,Z1187,Z2053,Z3178⟩,⟨⟨Z681,Z4028,Z681,Z681⟩,(R u85 Z1484 85),Z2335,Z3425⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z825,(R Z4121 u60 60),Z825,Z825⟩,Z1760,Z2639⟩,⟨⟨Z374,Z3907,Z374,Z374⟩,(R Z1040 u92 92),(R u101 Z1941 101),(R u63 Z2814 63)⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,Z1214,(R (R Z2139 u41 41) u44 44),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z724,Z4045,Z724,Z724⟩,Z1516,Z2369,Z3458⟩⟩,⟨⟨⟨Z152,Z3776,Z152,Z152⟩,⟨Z906,Z4139,Z906,Z906⟩,Z1818,Z2677⟩,⟨⟨Z405,Z3925,Z405,Z405⟩,Z1076,(R u101 Z1995 101),Z2875⟩,⟨⟨Z557,Z3994,Z557,Z557⟩,Z1230,(R u108 Z2250 108),Z3317⟩,⟨⟨Z762,(R (R Z4062 u27 27) u60 60),Z762,Z762⟩,Z1584,(R u63 Z2392 63),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z4086,Z787,Z787⟩,(R Z1657 u92 92),(R Z2459 u64 64)⟩,⟨⟨Z189,Z3854,Z189,Z189⟩,⟨Z969,(R Z4165 u60 60),Z969,Z969⟩,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z471,Z3946,Z471,Z471⟩,(R u21 Z1142 21),Z2031,(R u121 Z2941 121)⟩,⟨⟨Z645,Z4014,Z645,Z645⟩,(R (R Z1339 u94 94) u122 122),(R u37 Z2285 37),Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z809,Z4108,Z809,Z809⟩,Z1732,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z323 u5 5),Z3886,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1011 u28 28),(R u37 Z1911 37),Z2791⟩,⟨⟨Z497,Z3964,Z497,Z497⟩,Z1193,Z2062,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z693,Z4032,Z693,Z693⟩,(R u85 Z1493 85),Z2343,Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4126 u43 43) u51 51),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1791 u43 43) u51 51),(R Z2645 u123 123)⟩,⟨⟨Z384,(R Z3911 u51 51),Z384,Z384⟩,(R u21 Z1050 21),(R u37 Z1960 37),Z2838⟩,⟨⟨Z539,Z3982,Z539,Z539⟩,Z1218,(R (R Z2143 u44 44) u58 58),Z3304⟩,⟨⟨Z736,(R Z4050 u27 27),Z736,Z736⟩,Z1525,Z2373,Z3495⟩⟩,⟨⟨⟨Z159,Z3783,Z159,Z159⟩,⟨Z923,Z4144,Z923,Z923⟩,Z1831,Z2681⟩,⟨⟨(R u65 Z434 65),Z3929,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1081 21),(R u101 Z1999 101),(R Z2884 u64 64)⟩,⟨⟨Z565,(R Z3998 u43 43),Z565,Z565⟩,(R u121 Z1268 121),(R u108 Z2254 108),Z3321⟩,⟨⟨Z770,Z4068,Z770,Z770⟩,Z1596,Z2409,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z775,Z4073,Z775,Z775⟩,(R (R Z1628 u28 28) u64 64),Z2421⟩,⟨⟨Z173,Z3816,Z173,Z173⟩,⟨Z928,(R Z4150 u51 51),Z928,Z928⟩,(R Z1843 u44 44),Z2686⟩,⟨⟨(R u65 Z447 65),Z3934,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1106 85),Z2017,Z2894⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4003 u51 51),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1282,(R u108 Z2259 108),Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z792,Z4093,Z792,Z792⟩,(R u101 (R u65 Z1692 65) 101),(R u108 Z2472 108)⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,Z980,(R u101 Z1895 101),Z2764⟩,⟨⟨Z476,Z3952,Z476,Z476⟩,(R u85 Z1166 85),Z2045,(R u108 Z3095 108)⟩,⟨⟨Z656,Z4021,Z656,Z656⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2320 101),Z3394⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z815,(R Z4114 u43 43),Z815,Z815⟩,Z1752,(R Z2588 u122 122)⟩,⟨⟨Z335,Z3899,Z335,Z335⟩,Z1016,(R u101 Z1933 101),Z2796⟩,⟨⟨Z504,Z3970,Z504,Z504⟩,Z1200,(R u121 Z2102 121),Z3198⟩,⟨⟨Z712,Z4038,Z712,Z712⟩,Z1506,Z2353,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z894,(R Z4131 u43 43),Z894,Z894⟩,Z1801,Z2663⟩,⟨⟨Z393,Z3918,Z393,Z393⟩,(R u85 Z1064 85),(R u37 Z1971 37),(R Z2856 u127 127)⟩,⟨⟨Z546,Z3987,Z546,Z546⟩,Z1223,(R u108 Z2198 108),Z3309⟩,⟨⟨Z748,(R (R Z4055 u27 27) u43 43),Z748,Z748⟩,(R u63 Z1562 63),Z2378,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z4077,Z780,Z780⟩,(R (R Z1632 u28 28) u64 64),Z2435⟩,⟨⟨Z178,Z3825,Z178,Z178⟩,⟨Z932,Z4155,Z932,Z932⟩,(R u108 Z1849 108),Z2692⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R Z1128 u94 94),Z2022,Z2907⟩,⟨⟨(R u108 Z606 108),Z4007,(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u108 Z2266 108),Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z796,(R Z4098 u60 60),Z796,Z796⟩,Z1712,Z2537⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,Z985,(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨Z484,Z3956,Z484,Z484⟩,(R u85 Z1171 85),Z2050,(R u121 Z3150 121)⟩,⟨⟨Z671,Z4025,Z671,Z671⟩,(R Z1393 u123 123),Z2330,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z820,Z4118,Z820,Z820⟩,Z1757,(R Z2593 u122 122)⟩,⟨⟨(R Z352 u69 69),Z3903,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2803⟩,⟨⟨Z509,(R Z3974 u51 51),Z509,Z509⟩,Z1205,Z2117,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z721 u94 94),Z4042,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1513,Z2361,Z3452⟩⟩,⟨⟨⟨Z149,Z3762,Z149,Z149⟩,⟨Z899,Z4136,Z899,Z899⟩,Z1811,Z2674⟩,⟨⟨Z402,Z3922,Z402,Z402⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z2863⟩,⟨⟨Z554,Z3991,Z554,Z554⟩,Z1227,(R u108 Z2205 108),(R Z3313 u127 127)⟩,⟨⟨Z758,(R Z4059 u27 27),Z758,Z758⟩,(R Z1574 u27 27),Z2386,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,Z4082,Z784,Z784⟩,(R (R Z1654 u92 92) u94 94),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z183,Z3829,Z183,Z183⟩,⟨Z942,Z4159,Z942,Z942⟩,(R u37 Z1873 37),Z2699⟩,⟨⟨Z465,Z3943,Z465,Z465⟩,(R u21 Z1132 21),Z2028,Z2911⟩,⟨⟨Z622,(R Z4011 u60 60),Z622,Z622⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u108 Z2275 108),Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z806,Z4105,Z806,Z806⟩,Z1727,Z2560⟩,⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1005,(R u37 Z1908 37),Z2777⟩,⟨⟨Z492,Z3961,Z492,Z492⟩,Z1189,Z2056,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z688,Z4029,Z688,Z688⟩,(R u85 Z1487 85),Z2340,Z3427⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z830,Z4122,Z830,Z830⟩,Z1761,(R Z2641 u123 123)⟩,⟨⟨Z375,(R Z3908 u43 43),Z375,Z375⟩,(R Z1041 u92 92),Z1957,(R u63 Z2815 63)⟩,⟨⟨Z513,(R Z3978 u60 60),Z513,Z513⟩,Z1215,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3301⟩,⟨⟨Z725,Z4046,Z725,Z725⟩,Z1517,Z2370,Z3460⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,⟨Z920,(R Z4141 u51 51),Z920,Z920⟩,Z1819,Z2678⟩,⟨⟨Z406,Z3926,Z406,Z406⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R Z2880 u64 64)⟩,⟨⟨Z558,Z3995,Z558,Z558⟩,Z1231,(R u108 Z2251 108),Z3318⟩,⟨⟨Z764,(R Z4063 u27 27),Z764,Z764⟩,Z1585,(R u63 Z2398 63),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,Z4087,Z788,Z788⟩,(R (R Z1658 u92 92) u94 94),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z190,Z3861,Z190,Z190⟩,Z970,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z472,Z3948,Z472,Z472⟩,(R u85 Z1156 85),Z2034,(R u121 Z2942 121)⟩,⟨⟨Z647,Z4017,Z647,Z647⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2299 u41 41) u61 61),Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z811,Z4109,Z811,Z811⟩,Z1735,(R Z2567 u58 58)⟩,⟨⟨(R Z326 u5 5),Z3895,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1012,(R u37 Z1912 37),Z2792⟩,⟨⟨Z499,(R Z3965 u27 27),Z499,Z499⟩,Z1195,Z2063,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z694,(R Z4034 u27 27),Z694,Z694⟩,(R Z1496 u94 94),Z2344,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4127 u43 43),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1796,(R Z2646 u123 123)⟩,⟨⟨Z387,Z3912,Z387,Z387⟩,(R u21 Z1052 21),(R u37 Z1961 37),Z2839⟩,⟨⟨Z541,Z3983,Z541,Z541⟩,Z1219,(R u108 Z2154 108),Z3305⟩,⟨⟨Z741,(R Z4051 u27 27),Z741,Z741⟩,Z1553,Z2374,Z3500⟩⟩,⟨⟨⟨Z160,Z3795,Z160,Z160⟩,⟨Z924,(R Z4145 u60 60),Z924,Z924⟩,Z1837,Z2682⟩,⟨⟨(R u65 Z437 65),(R Z3930 u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1082 21),(R u101 Z2000 101),(R Z2885 u64 64)⟩,⟨⟨(R Z587 u44 44),Z3999,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u121 Z1271 121),(R u108 Z2255 108),Z3322⟩,⟨⟨Z771,(R Z4069 u43 43),Z771,Z771⟩,(R Z1601 u127 127),Z2412,Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
