import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2696085 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3260747) (lf 141838207991812) (lf 141838207991812)) (lf 123705863954585) (lf 125358017388676) (lf 8121032805)) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 62128917192781) (lf 974965)) (node (node (lf 117108525670533) (lf 125355600674856) (lf 117108525670533) (lf 117108525670533)) (lf 1378133375302656018) (lf 136903762043033) (lf 1121531563521933528)) (node (lf 120409073901723) (lf 106115557187765) (lf 6510338079) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 1477237857751449608) (lf 62129722662989)) (node (node (lf 44531361898505) (lf 105562780467216) (lf 44531361898505) (lf 44531361898505)) (lf 15906218125) (lf 1728595) (lf 2056437)) (node (node (lf 10256777027746147745798) (lf 125357211287616) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1098981675319574692) (lf 14832853147) (lf 114852565098911132447113276)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1008928926708908190) (lf 3293467))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (lf 1026915284316102788) (lf 15906513101) (lf 1080994217999302828)) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 12544200348022960848916) (lf 8389599349)) (node (node (lf 14429642887) (lf 136353804124246) (lf 14429642887) (lf 14429642887)) (lf 3557105689) (lf 68725987057693) (lf 1720442135247568958)) (node (lf 122608365609119) (lf 864796144299262110) (lf 123709890961569) (lf 3309867))) (node (node (node (lf 92918464454791) (lf 3441009) (lf 92918464454791) (lf 92918464454791)) (lf 128104984289447) (lf 14966989007) (lf 62129856716849)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 12618104419007622332438) (lf 16980549813)) (node (node (lf 7969714099905612644488) (lf 138555109113976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824091) (lf 123709890863261) (lf 3187075)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 107598678076771388835266596) (lf 3309887)))) (node (node (node (node (lf 9798992004) (lf 3359055) (lf 9798992004) (lf 9798992004)) (lf 88521223381137) (lf 118211393151111) (lf 66528037642281)) (node (node (lf 918828892453707908) (lf 3539325) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020201997) (lf 62128917192721) (lf 1007735)) (node (node (lf 7822122132367603810436) (lf 105565196386356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1532083) (lf 136904298930329) (lf 1024123)) (node (lf 981886983818403986) (lf 139100906021045) (lf 6376054863) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 1695949) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 125353990062096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 6107619411) (lf 2056439)) (node (node (lf 87421443301511) (lf 138551351017536) (lf 87421443301511) (lf 87421443301511)) (lf 12013854871) (lf 9224371956933029675162) (lf 141304224522429)) (node (lf 1302559) (lf 4362592303) (lf 53332689952801) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3506533) (lf 11208417415) (lf 11208417415)) (lf 11745435815) (lf 15906611405) (lf 7584211023)) (node (node (lf 7748434236364146507923) (lf 136349643374616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 12544308438262509764628) (lf 8389566565)) (node (node (lf 2214797321) (lf 131956428636256) (lf 2214797321) (lf 2214797321)) (lf 8120705065) (lf 68725718491165) (lf 141304224751809)) (node (lf 8191210140627843104918) (lf 11806208975238779502624) (lf 9445746397716005191840) (lf 3195187))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 792726454291169416) (lf 13893165199) (lf 13577312605488242360368)) (node (node (lf 99516071190675) (lf 105563719991326) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 119311441649815) (lf 2023543)) (node (lf 972865490711117960) (lf 68723839311931) (lf 139103053717661) (lf 3260675)) (node (lf 53330676293661) (lf 5704884293) (lf 130307766132901) (lf 3473729)))) (node (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (lf 123705863938193) (lf 5436399685) (lf 136905372803301)) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 132506252353741) (lf 1007715)) (node (node (lf 7822230220957885309060) (lf 125356405981236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187621) (lf 1117015867454570648) (lf 1007675)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 6241787981) (lf 13429788191944442740780)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 14295916691) (lf 2056419)) (node (node (lf 118207768879239) (lf 1736788) (lf 118207768879239) (lf 118207768879239)) (lf 135252682358950) (lf 53332555816989) (lf 9445872513900345000124)) (node (lf 86441664369572614550798358) (lf 11732417495893935505438) (lf 1585320401457348640) (lf 3309861))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (lf 95668787273862) (lf 6376005711) (lf 16108085454)) (node (node (lf 46731190509587) (lf 98966515908636) (lf 46731190509587) (lf 46731190509587)) (lf 35737416572945) (lf 9003002018649834406036) (lf 7852564533)) (node (node (lf 88520954929289) (lf 131956697071716) (lf 88520954929289) (lf 88520954929289)) (lf 1405189057927249944) (lf 139103322218715) (lf 141303956250849)) (node (lf 18144022470673) (lf 141300197744817) (lf 1868003) (lf 3506485))) (node (node (node (lf 756688309946753158) (lf 3449251) (lf 756688309946753158) (lf 756688309946753158)) (lf 1044931881915941000) (lf 6510223439) (lf 141303419347121)) (node (node (lf 117110136283283) (lf 125354929586206) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 9076770979996205891734) (lf 16712130775)) (node (lf 87421711769747) (lf 35738221977629) (lf 9298167940976811278492) (lf 3350935)) (node (lf 53330676293649) (lf 6778560517) (lf 9003074085041039229092) (lf 3375433)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454617) (lf 5436399625) (lf 131957033566376)) (node (node (lf 113810124955783) (lf 83572547584016) (lf 113810124955783) (lf 113810124955783)) (lf 11611185293) (lf 1008921229322190992) (lf 811059)) (node (node (lf 47830433718279) (lf 138550545711156) (lf 47830433718279) (lf 47830433718279)) (lf 33538661720085) (lf 8255152219) (lf 68727732019293)) (node (lf 121506840682645) (lf 103915996946589) (lf 123710025097375) (lf 3473689))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 99517413499013) (lf 7315628109) (lf 139104396091565)) (node (node (lf 3422724115) (lf 98966247473176) (lf 3422724115) (lf 3422724115)) (lf 11745419407) (lf 981902380739747986) (lf 1859763)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (lf 1107989973884518550) (lf 53332555767885) (lf 8255299679)) (node (lf 88521357615247) (lf 12953575583) (lf 141302345490653) (lf 3162411))) (node (node (node (lf 2751602697) (lf 3309935) (lf 2751602697) (lf 2751602697)) (lf 89464347790445215167578120) (lf 5302181903) (lf 62129856946281)) (node (node (lf 46730922074117) (lf 123155772080156) (lf 46730922074117) (lf 46730922074117)) (lf 91880723694654925561987088) (lf 1761367) (lf 16712114389)) (node (node (lf 119307817394325) (lf 2031736) (lf 119307817394325) (lf 119307817394325)) (lf 12685107355) (lf 139103053766813) (lf 1157563659344281824)) (node (lf 53328528793625) (lf 141300197630113) (lf 55531981545509) (lf 3326265))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (lf 1532079) (lf 53331750412305) (lf 8892402629997261095088)) (node (node (lf 99516071190661) (lf 138549069316126) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607889) (lf 136903762043093) (lf 1693419988264583272)) (node (lf 120407060603027) (lf 68723570810925) (lf 53332690001999) (lf 3482023)) (node (lf 106113677910173) (lf 117111747289221) (lf 9003074085041038983332) (lf 3490121))))) (node (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 1630279) (lf 66527500738601)) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 3288702989) (lf 7584096337) (lf 1007733)) (node (node (lf 117110136348821) (lf 1376296) (lf 117110136348821) (lf 117110136348821)) (lf 1482931) (lf 136904298930389) (lf 1153058410315186392)) (node (lf 837756402579759250) (lf 106115557187741) (lf 6376087639) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 8265006124671490523280) (lf 1477237857751433224) (lf 62129722662957)) (node (node (lf 82208726765350394861289480) (lf 116557896908816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8707709976289488437388) (lf 5839167571) (lf 2007267)) (node (node (lf 87421443301523) (lf 1572928) (lf 87421443301523) (lf 87421443301523)) (lf 1098981675319574676) (lf 14967070931) (lf 14020088509751603462204)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 1843297) (lf 3326235))) (node (node (node (lf 10134610055) (lf 3391845) (lf 10134610055) (lf 10134610055)) (lf 1026919682362613892) (lf 14832738501) (lf 1135039063399170220)) (node (node (lf 14161191059) (lf 125354526933016) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 12544308438262509879316) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8120606761) (lf 68725718556749) (lf 1720439936224313406)) (node (lf 87421577519247) (lf 1581121) (lf 141302345474209) (lf 3326251))) (node (node (node (lf 92919001325703) (lf 3457393) (lf 92919001325703) (lf 92919001325703)) (lf 128104447402121) (lf 16040730831) (lf 62129722499121)) (node (node (lf 46732801122309) (lf 138548935098396) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 12618104422856248573974) (lf 16443547861)) (node (lf 972865490711134356) (lf 9224227824150620029082) (lf 139103322218653) (lf 3195139)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 107598678076773038304034852) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 14362984647) (lf 7584161833)) (node (node (lf 9961593105863934074886) (lf 3359103) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234853) (lf 101553901350691461298487312) (lf 974947)) (node (node (lf 7822230220957885309074) (lf 116560312827956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1466515) (lf 1117015867454570708) (lf 8389615707)) (node (lf 981886983952621714) (lf 139100906021021) (lf 52232641437727) (lf 3326229))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 1794253) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 1179664) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 5839151123) (lf 2023651)) (node (node (lf 10671562903) (lf 117661971955796) (lf 10671562903) (lf 10671562903)) (lf 12819161239) (lf 1810525) (lf 139104127525053)) (node (lf 34636831121431) (lf 4362592287) (lf 53332555735073) (lf 3440927))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 14832738445) (lf 7584210991)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 121510599237781) (lf 8389566549)) (node (node (lf 10330320810210796666888) (lf 136354475212896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8120705049) (lf 105180088500219139439820828) (lf 141304224686305)) (node (lf 8191210140627843072142) (lf 106115691421857) (lf 9445746397716005126304) (lf 3326259))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957412) (lf 16040714383) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 116558836432926) (lf 117108257235091) (lf 117108257235091)) (lf 97318390276241) (lf 9076798002144061571270) (lf 991351)) (node (lf 17044376608787) (lf 68723570860085) (lf 139103053652125) (lf 3293443)) (node (lf 35736342700049) (lf 6778626117) (lf 128108474179749) (lf 3506497)))) (node (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (lf 123708011454621) (lf 7047012421) (lf 132506789388457)) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 123709085556881) (lf 1007699)) (node (node (lf 1237015) (lf 1474612) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 1117015867454554264) (lf 16980599003)) (node (lf 88521223397525) (lf 106115557073053) (lf 123710025195679) (lf 3293463))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (lf 99517145063557) (lf 7315529805) (lf 139104396091621)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 14698602707) (lf 2056403)) (node (node (lf 14429659287) (lf 131955623329876) (lf 14429659287) (lf 14429659287)) (lf 135252682358934) (lf 68725718605909) (lf 9445872513899808129212)) (node (lf 86441664369572614550798350) (lf 12953575611) (lf 12986944728738600452128) (lf 3375401))) (node (node (node (lf 1140924423) (lf 3244399) (lf 1140924423) (lf 1140924423)) (lf 1384489) (lf 7449747535) (lf 16108085422)) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446953) (lf 9002984002601856041108) (lf 7852433461)) (node (node (lf 119307817394327) (lf 136354743648356) (lf 119307817394327) (lf 119307817394327)) (lf 4228358203) (lf 123709890977949) (lf 141303956250817)) (node (lf 35736342749213) (lf 141300197744801) (lf 1876069) (lf 3522869))) (node (node (node (lf 756688309946753156) (lf 3473785) (lf 756688309946753156) (lf 756688309946753156)) (lf 163831125229612) (lf 7583965263) (lf 132507057660081)) (node (node (lf 86321931657349) (lf 1294366) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 9076798002144061472918) (lf 2040055)) (node (lf 102815008792731) (lf 68723839311925) (lf 1826911) (lf 3391749)) (node (lf 87045020344130017658339344) (lf 55531042086981) (lf 8707908163813707907236) (lf 3408201)))) (node (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 1477237857751449668) (lf 136355549880488)) (node (node (lf 927828394321764486) (lf 85771570872336) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906218149) (lf 1080978823360118928) (lf 679987)) (node (node (lf 47830836371475) (lf 116561118134336) (lf 47830836371475) (lf 47830836371475)) (lf 93091568025196665124454420) (lf 6241869851) (lf 14020088513050675347548)) (node (lf 103914386137229) (lf 139100905971885) (lf 122610245099679) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (lf 125906229502117) (lf 100344827939109294114897932) (lf 139104127590605)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 1744981) (lf 1728691)) (node (node (lf 10671546503) (lf 125358687682646) (lf 10671546503) (lf 10671546503)) (lf 4362510377) (lf 68725987057749) (lf 1720442135784570974)) (node (lf 105014166282395) (lf 106115691307167) (lf 123710025212065) (lf 3195179))) (node (node (node (lf 2751668233) (lf 3342703) (lf 2751668233) (lf 2751668233)) (lf 92919941079177) (lf 7449731087) (lf 62129856946257)) (node (node (lf 46732801155093) (lf 125354795368476) (lf 46732801155093) (lf 46732801155093)) (lf 91882494582086001678942224) (lf 12618104422856248672326) (lf 16712114357)) (node (node (lf 119307280490633) (lf 2064508) (lf 119307280490633) (lf 119307280490633)) (lf 16845873339) (lf 139103322218709) (lf 1157563658807279808)) (node (lf 35736342749201) (lf 869299194305052832) (lf 107598678076773038304280644) (lf 3178813))) (node (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (lf 12483674284) (lf 6510223437) (lf 9445818464107209818288)) (node (node (lf 117108257235077) (lf 105564391079976) (lf 117108257235077) (lf 117108257235077)) (lf 8855301943827497320616) (lf 119311441764505) (lf 141303956185305)) (node (lf 120409073885339) (lf 68723570810909) (lf 6510338135) (lf 3514795)) (node (lf 123705863954589) (lf 125908377182341) (lf 1908841) (lf 3162443))))) (node (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 5839118407) (lf 7047258153)) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315267629) (lf 6510223377) (lf 958563)) (node (node (lf 117110136283269) (lf 136350717116456) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 123709622493337) (lf 1153058410180968664)) (node (lf 981871590655615122) (lf 139101174472891) (lf 52232909938719) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 745549) (lf 68727060930637)) (node (node (lf 82209907429028706310520840) (lf 117657408552976) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1433647) (lf 6107603027) (lf 2007251)) (node (node (lf 10268893331) (lf 131954281152576) (lf 10268893331) (lf 10268893331)) (lf 1098977826827436180) (lf 16846151899) (lf 141304224768189)) (node (lf 8117414155484147122316) (lf 1564735) (lf 53332690051153) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3424613) (lf 11208351879) (lf 11208351879)) (lf 1026919682631049348) (lf 15906480325) (lf 1135037413527748780)) (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 12544308434414017740820) (lf 8121131093)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 8120606745) (lf 51132995575837) (lf 141304224751857)) (node (lf 7010483411371519295630) (lf 35738356260897) (lf 141302345441489) (lf 3178801))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 14027448463) (lf 13577312605488510992464)) (node (node (lf 83417800140907063963435012) (lf 92369580261406) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607919) (lf 119311441748119) (lf 16443547829)) (node (lf 972861642219094152) (lf 1548349) (lf 139103053717709) (lf 3227907)) (node (lf 35736342732817) (lf 1153027620096835744) (lf 128108474425509) (lf 3375425)))) (node (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 13826056326) (lf 8121032745)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 132506252353743) (lf 974931)) (node (node (lf 7822230218758660702340) (lf 117659824472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824083) (lf 1008925627905638552) (lf 8389615675)) (node (lf 1286173) (lf 106115557138605) (lf 6376054815) (lf 3211543))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (lf 10773132750418941878276) (lf 1794255) (lf 13429734148748914294828)) (node (node (lf 7674638256168252850316) (lf 131951059927056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449600047) (lf 14430150867) (lf 2023635)) (node (node (lf 118208171548823) (lf 123159530176596) (lf 118208171548823) (lf 118208171548823)) (lf 16577257623) (lf 53332555817045) (lf 9445872513900345131228)) (node (lf 34636696870935) (lf 4228341791) (lf 1585320401457348688) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (lf 11342766215) (lf 15906480269) (lf 1648379043718479918)) (node (node (lf 46730922074131) (lf 86871887822876) (lf 46730922074131) (lf 46730922074131)) (lf 26941055115281) (lf 9003002018649834406084) (lf 8389566517)) (node (node (lf 88520954929301) (lf 138553498501216) (lf 88520954929301) (lf 88520954929301)) (lf 8120508441) (lf 105181121531399715726917660) (lf 141304224686273)) (node (lf 1318945) (lf 141300197744829) (lf 9445746396616225063072) (lf 3391797))) (node (node (node (lf 684626317392527492) (lf 3408249) (lf 684626317392527492) (lf 684626317392527492)) (lf 1044928033423917192) (lf 8781650092566125265038) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 8191327264458147414166) (lf 8121147479)) (node (lf 50029859676187) (lf 68723570860061) (lf 9298167940976811344076) (lf 3318163)) (node (lf 53328528744465) (lf 6778691653) (lf 130307497435301) (lf 3522881)))) (node (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 4765294601) (lf 136904835899561)) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 132506252353681) (lf 1007667)) (node (node (lf 47830433718291) (lf 131953475846196) (lf 47830433718291) (lf 47830433718291)) (lf 4094074901) (lf 1794139) (lf 16980598971)) (node (lf 103914654638235) (lf 139101174472877) (lf 123710025162959) (lf 3326231))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (lf 125906229469349) (lf 6241755205) (lf 132507057823917)) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 14430134419) (lf 2056371)) (node (node (lf 10671546515) (lf 136353669906516) (lf 10671546515) (lf 10671546515)) (lf 135251876954262) (lf 51133398294557) (lf 9335178535360133824700)) (node (lf 86441664369572614550765582) (lf 106115691405471) (lf 1585320401457250336) (lf 3457321))) (node (node (node (lf 1140924421) (lf 3260783) (lf 1140924421) (lf 1140924421)) (lf 3288670245) (lf 6375989319) (lf 16040706222)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (lf 62125695639569) (lf 9003002017000365523092) (lf 16980582645)) (node (node (lf 119307280507017) (lf 138553766936676) (lf 119307280507017) (lf 119307280507017)) (lf 4228341811) (lf 139103053766869) (lf 141303956119745)) (node (lf 53328528793629) (lf 106115557105825) (lf 59930162520133) (lf 3227961))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 5436465169) (lf 141303419314385)) (node (node (lf 99516339658901) (lf 131951999451166) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 9076798001593970114710) (lf 2023639)) (node (lf 120407194837147) (lf 68723839311917) (lf 53332690034775) (lf 3416479)) (node (lf 88521357631641) (lf 55531042021381) (lf 9003056068993060733092) (lf 3424585)))) (node (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 1477224662940811272) (lf 1941613)) (node (node (lf 927837190414786694) (lf 86871082516496) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992653) (lf 1080987069898670224) (lf 111830139851395718072385586)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 14020088513050675347516)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 122609976598687) (lf 3244315))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 125906229436549) (lf 14027432133) (lf 139104127590573)) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 51132995510293) (lf 9224480056518695862450)) (node (node (lf 118208171532423) (lf 1753174) (lf 118208171532423) (lf 118208171532423)) (lf 4362510361) (lf 53332555767837) (lf 1720442135784570942)) (node (lf 88521357582479) (lf 12819325087) (lf 141302345490593) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 3375473) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402149) (lf 100949364644900102929432590) (lf 62129856946225)) (node (node (lf 29139004465157) (lf 1277980) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 12617996332616565440534) (lf 16980549861)) (node (node (lf 119307817394313) (lf 136355548954736) (lf 119307817394313) (lf 119307817394313)) (lf 12819325083) (lf 123709890928797) (lf 1157561459784024256)) (node (lf 53328528793617) (lf 1153027620231151792) (lf 107598678076773038304280612) (lf 3211583))) (node (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 7583965261) (lf 9445818464106941382832)) (node (node (lf 117110136316053) (lf 117659019165736) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 136904298930391) (lf 1153058410315284712)) (node (lf 102815008776339) (lf 68723570745373) (lf 53332690001951) (lf 3547567)) (node (lf 88521357598865) (lf 125358554316997) (lf 66528037642341) (lf 3195211))))) (node (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 5839052807) (lf 8121098345)) (node (node (lf 918828892453732493) (lf 3506557) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094009381) (lf 7583965201) (lf 958547)) (node (node (lf 6641530511650192507012) (lf 138549740404776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 136903762026649) (lf 2056315)) (node (lf 981886983952629915) (lf 103916399665309) (lf 6376087583) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 181425459019852) (lf 68727060930605)) (node (node (lf 6493974569610265067656) (lf 123154966773776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 5704933395) (lf 2007219)) (node (node (lf 118207768879251) (lf 136352327729216) (lf 118207768879251) (lf 118207768879251)) (lf 1098981675319459988) (lf 14967070875) (lf 141304224653501)) (node (lf 8117414157133615890572) (lf 4362592315) (lf 53332690051105) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3457381) (lf 13355835527) (lf 13355835527)) (lf 1368103) (lf 13758931085) (lf 1957999)) (node (node (lf 14161207443) (lf 131951596797976) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 102762974726246480931749908) (lf 8121131061)) (node (node (lf 18143619768341) (lf 1835104) (lf 18143619768341) (lf 18143619768341)) (lf 4362412057) (lf 68725718556701) (lf 141304224751841)) (node (lf 8191075032088930599054) (lf 4362592289) (lf 9445746397716005191888) (lf 3211569))) (node (node (node (lf 92918464454789) (lf 3359091) (lf 92918464454789) (lf 92918464454789)) (lf 128104447385737) (lf 14966972615) (lf 13577312605488510992432)) (node (node (lf 86321931657363) (lf 98966650126366) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 122610110881943) (lf 16443416757)) (node (lf 972865490711134344) (lf 35738222026805) (lf 121510330736797) (lf 3252619)) (node (lf 53328528777233) (lf 1613893) (lf 130307766132933) (lf 3408193)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 14362927238) (lf 13282196226605860028456)) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (lf 11879686309) (lf 123709085573265) (lf 974899)) (node (node (lf 7822230220957683957892) (lf 123157382692916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 1117012018962530456) (lf 1007707)) (node (lf 51129237069845) (lf 106115557138589) (lf 6375989279) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 14631420108) (lf 13429788193594314162220)) (node (node (lf 7674638256168252850312) (lf 136349106503696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468943) (lf 14698586323) (lf 2023603)) (node (node (lf 10268893319) (lf 125358553464916) (lf 10268893319) (lf 10268893319)) (lf 104465551376534) (lf 68725987057755) (lf 9445872513900345131196)) (node (lf 34636696838159) (lf 4228243487) (lf 12986944728738600452128) (lf 3244321))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419399) (lf 5436465223) (lf 132507191861423)) (node (node (lf 29139004465171) (lf 92369446043676) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446957) (lf 8117540287063797563540) (lf 7852564565)) (node (node (lf 119307280507029) (lf 1867876) (lf 119307280507029) (lf 119307280507029)) (lf 1405189058732654632) (lf 105181121517887267174711324) (lf 141304224555201)) (node (lf 18144022470681) (lf 106115691323553) (lf 23757357155) (lf 3424565))) (node (node (node (lf 756683911430455428) (lf 3424633) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957384) (lf 1712209) (lf 132507057856721)) (node (node (lf 117108525670547) (lf 123155906297886) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 9076798002144061571222) (lf 974935)) (node (lf 10404369013426366930962) (lf 35738221977645) (lf 8265136760400524181660) (lf 3326211)) (node (lf 53330676293657) (lf 5704818693) (lf 9003074085041039229124) (lf 3547567)))) (node (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 7047094343) (lf 136905372803241)) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (lf 12684992677) (lf 1080987069898670284) (lf 811091)) (node (node (lf 47830836387863) (lf 136351522422836) (lf 47830836387863) (lf 47830836387863)) (lf 3557072917) (lf 6376104027) (lf 2072701)) (node (lf 86322065875085) (lf 139101174472861) (lf 123710025162911) (lf 3408153))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (lf 125905424130181) (lf 7315497029) (lf 139104396091597)) (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 14698569875) (lf 1859795)) (node (node (lf 118208171532435) (lf 138552693194836) (lf 118208171532435) (lf 118208171532435)) (lf 135252682260630) (lf 68725718605853) (lf 9445872510601273245884)) (node (lf 88521357615255) (lf 12953575599) (lf 1585320401323032608) (lf 3522857))) (node (node (node (lf 1677860873) (lf 3285391) (lf 1677860873) (lf 1677860873)) (lf 7046832169) (lf 7449731143) (lf 1974385)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 9003002018649834291348) (lf 16712114405)) (node (node (lf 88520954912905) (lf 1966192) (lf 88520954912905) (lf 88520954912905)) (lf 12819341499) (lf 121510733455517) (lf 141303419248833)) (node (lf 35736342749209) (lf 141300197728417) (lf 59930162520101) (lf 3309881))) (node (node (node (lf 9887797121270329483268) (lf 3539321) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532077) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 117108525703317) (lf 136350046027806) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 123709622509781) (lf 2039929)) (node (lf 102814874558611) (lf 68723839311901) (lf 6510338139) (lf 3449251)) (node (lf 88521357631633) (lf 125908377247941) (lf 9003074083391570215076) (lf 3457353)))) (node (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 1477237857080344584) (lf 68727060930661)) (node (node (lf 927837191354310790) (lf 98965710602256) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 1080987069898653840) (lf 2023669)) (node (node (lf 10256524826167014998022) (lf 123158187999296) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 846776247694688404) (lf 14967087323) (lf 14020088513050675216444)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 1008928926708973774) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (lf 1026919682631073957) (lf 14832771277) (lf 139104127393965)) (node (node (lf 10403094675) (lf 117657945423896) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 12544308438262509879364) (lf 2007157)) (node (node (lf 14429708439) (lf 131955757547606) (lf 14429708439) (lf 14429708439)) (lf 8120705077) (lf 68725987057741) (lf 1720442135784439870)) (node (lf 122606352326807) (lf 12819226783) (lf 141302345474265) (lf 3260715))) (node (node (node (lf 84122371432583) (lf 3408241) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824393) (lf 14027448519) (lf 62129856913457)) (node (node (lf 46731190509573) (lf 131951865233436) (lf 46731190509573) (lf 46731190509573)) (lf 97318524493969) (lf 12618104422856248672278) (lf 16980549845)) (node (node (lf 720660063086346376) (lf 138554572243056) (lf 720660063086346376) (lf 720660063086346376)) (lf 16845889723) (lf 139103322218701) (lf 3162371)) (node (lf 53330676293663) (lf 1153027620231151776) (lf 107598678058756990325784612) (lf 3244351))) (node (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 5436448785) (lf 9445818463007429755056)) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 123709622509721) (lf 1153058410315284696)) (node (lf 120407194820755) (lf 95507501207548606221221916) (lf 6510338127) (lf 3383707)) (node (lf 106113677910169) (lf 116561924366468) (lf 7584161893) (lf 3244363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17c4b1c0650011 0xcbc357833692cb 0xc7c3538326865f 0x3fc11c8399063f) (w 0x259e1818332866f 0x25a607f8233063d 0x137a4b5c7090e7d 0x1a4c25f496d8946)) (q (w 0x220c409896f8e36 0x211442387770ef2 0x187c1f685ff0bc6 0x1a34349873e8ef3) (w 0x25ce440884292e3 0x1376271868d09b9 0x138e39b86a10e65 0xc8a399c57d09b9))) (q (q (w 0x223440c4737871e 0x21fa4bbc7f112eb 0x25ee41989799102 0x25fe2d8897d8e36) (w 0x17e24c0c6290a7e 0x2aa2f9c5f30d46 0x17e621780890122 0x1344319802b0801)) (q (w 0x1b7c389872d099a 0x2fc0c14983895e 0x1a9426741938326 0x128c26144cf89ae) (w 0x3a407c800889af 0x261e446888a930b 0x1c7c39f898990fa 0x262e38486ef0b1a)))) (q (q (q (w 0x13b627686ad09e5 0x217a4c6c69f0645 0x45c399498f92f2 0x1b6c37089608e67) (w 0x1d243a3891e9323 0x25343aa89289327 0x1aa439649939326 0x24a410388f8932b)) (q (w 0x8040b34997929a 0xed41dd827a9333 0x26760ff81669337 0x267e445888d10d5) (w 0x20324d0c0fd09a1 0x249a4d1c819111a 0x26964a588f7040e 0x1c0e382869f0e05))) (q (q (w 0x23ba382c87b0ff9 0x59c4d3c21903fe 0x26ae44688309353 0x26be2da89ad9116) (w 0x1a763bf88670d39 0x219e3bf888b0e7d 0x23a24d4c9a9123d 0x59c4d482190402)) (q (w 0x26c634b85de9353 0x20cc4d9c881101d 0x249c30a8920936b 0x26ac40c49b791f6) (w 0x20e24dcc4db1357 0x16d43f588399076 0x1bd419949bb8792 0x26fe384873a937b))))) (q (q (q (q (w 0x20424e0c6d50dfd 0x1a4c39d49c390e2 0x16da4e3c4db138b 0x272640787751066) (w 0x26824e5c9b50b5d 0x8bc13d49a18dce 0x273e38a8362939b 0x59c4ce81f511a5)) (q (w 0x274e10588cc93a3 0x23524eac78d023d 0x9ea4ebc8d101fa 0xbd41f249d985d2) (w 0x27760fa81c693b7 0x1c024efc44d0e69 0x1a442ef49e18de6 0x279631984e293c7))) (q (q (w 0x1cba3b6c76d0f25 0x279e35387938d6a 0x27a636a86df1269 0x27ae37086df1215) (w 0x109c3e0882f1005 0x1bc437f49ed84e6 0x27c6126833493df 0xc8a4f9c6f30dfd)) (q (w 0x27de07889f5860e 0x271a4fcc0f10011 0xf724e3c45908b6 0x8bc18f49fb85ea) (w 0x27fe1d2833293fb 0x1b84500c3910e61 0x130434384c89407 0x9cc3b887c28983)))) (q (q (q (w 0x1c0435284f08f87 0x281e25684d0940b 0x2826201897109b5 0xee4505c24d065d) (w 0x283e126804e941b 0x1e3a508c71504f5 0x3dc485478f90d2 0x13424ebc9d701ea)) (q (w 0xc8a509c5690dbe 0x1dc43ca4a158606 0x285e147827a8f2b 0x204a3e6c8810f99) (w 0x131450cc84710ca 0xe741914a1b8bbe 0x287e124832e943b 0x2052264c9c90991))) (q (q (w 0x14ec4654a219076 0x243c10c89089447 0x289e17a8270944b 0x28a6106820b123d) (w 0x23ba515c5bd0e61 0x21ba516c20d03ea 0x26cc4364a2f90e2 0x28ce2cb84ec9463)) (q (w 0xcd251ac70f0e7d 0x1cfa51bc6ad0d76 0x1c4c2944a398d2a 0x1f063e082729477) (w 0x5e625b81790a51 0xf8a25bca310df1 0x25c426f4a3d85ea 0x82c07a8168947f)))))) (q (q (q (q (q (w 0x4c409380089483 0x291637a83349487 0x291e18186e11439 0x4bc524c1250011) (w 0x82c1cb83e49497 0x293e4388882949b 0x1c024fcc10513f1 0x150438f4a518db2)) (q (w 0x2956384871e94a7 0x1c7a52bc7090e39 0x262438e4a598a56 0xadc15883da94b7) (w 0x297e073800894bb 0x3cc0b44a6181e6 0x65e0cb80a694c7 0x136a532c5270b3d))) (q (q (w 0x2f40044a678af6 0x29ae0ef88b494d3 0x1934213870510a1 0x29b6438881c8e0b) (w 0x21c43fa4a6f9122 0x1084539c83514e3 0x21a43b24a758b6a 0x29e600087bd14ef)) (q (w 0x17bc2fa829b0c85 0xa5414d827094f7 0xe6c13d4a7d8c86 0x2a061918a7f8712) (w 0x109c0008a770ffd 0x25f64be85ac94ef 0x16dc541c97b0e3d 0x2a1e4e68324950b)))) (q (q (q (w 0xc92544c6910bb9 0x1bbc5334a8b8606 0x2a363bf881914cf 0x2a3e40788810fe5) (w 0x2a460ba85590a51 0xe2e1c5839f04f5 0x16d41cfc9ad0e7d 0x1dba549c3ab0b02)) (q (w 0xc1c064476f8ee2 0x2a5634b85da8ee3 0x1dd44078843097e 0xef414b827a9087) (w 0xc0c4b383250646 0x2a6641c85ac952f 0x208254dc97510f9 0x3b44fa48219076))) (q (q (w 0x2a760768a4693eb 0x2a7e1d287070e7d 0x291a550c30904f5 0xf144b54aa381fe) (w 0x21f444885b10e3e 0x20743bf87771062 0x128c37784db1032 0xf1629d86cb0e12)) (q (w 0x130a3bfc7090e35 0x2a96369853d01c2 0x16d2553c6db0df9 0xecc1ef4aa98906) (w 0x26e64dc85b09557 0x16c2556c3ed1241 0x120c2db4aaf936a 0x2ace54185b09563))))) (q (q (q (q (w 0x1fe255ac9ab0b61 0x1df43cd47f99076 0xf8c1c9899a8f37 0x16d241dc1f907ca) (w 0xfb425f4ab78912 0x2aee06b88d09573 0x130a55ec9c31105 0x205455fc71f0d26)) (q (w 0x1f443bb877b1106 0x1d94000477b8f9e 0x1b2c3bd47658ece 0x1ddc40884c28ecf) (w 0xadc15883dc8eef 0x1f3e36b86fc8ef7 0x23b2408c1730391 0x216a40ac57b0b02))) (q (q (w 0x10dc38d485b8f86 0x2b0e18183209583 0x1eda562c35f0d79 0x5cc0d14ac78efa) (w 0x1df63be87d28347 0x2b0a3e9ca7904e5 0x29cc2db4a798476 0x1ef63de82729593)) (q (w 0x2b2e38d8abd0985 0x176a566c6930e35 0x18144a84acf8d22 0x1ffe3ff842695a3) (w 0xc7a569c38104f5 0x2b5e2ef8ad5844a 0x2b661cc838704f5 0xd6c5434adb91a6)))) (q (q (q (w 0x1a4c38f435b8d6a 0x1dd4407887f097e 0x218e43288628eeb 0x17fc20d4837906e) (w 0xa4191487f87da 0x2b7614b8322950f 0x1bf256fc7450df9 0x1fda570c6d50e92)) (q (w 0x36c55d47f790ca 0x2b8e31e85f09577 0x2b960f781e311a5 0x23cbc9b30f2d) (w 0xf6a3afc7610ebe 0x128c53347618772 0x2ba629e85b095cf 0x20c2575c1e30b61))) (q (q (w 0x15ec1e24a8d951a 0x15ec55a8a66878b 0x2a061818a8095db 0x22577c4f90e01) (w 0x1a9c1994af1805a 0x2bd62b984ee95e7 0x2bde26e89ab0b69 0x1af257cc3fb099d)) (q (w 0x32257dc4b10616 0x2bfe0778afd82e2 0x2472580c4b10616 0x2a247ec8fd0676) (w 0x5dc1e04b0380ca 0x141c5284b0582e2 0x2c1e3a2867c94a3 0x2a92584c56909a1))))))) (q (q (q (q (q (q (w 0x2c2e251853d1392 0x2aca586c1fd02cd 0x2c3e366837b03aa 0x1932588c61f0e35) (w 0x114c156885b90b6 0x25ac146865b06d6 0x1c6c38f85ad0e76 0x21c443e88311122)) (q (w 0x2b9c40c881d111a 0x14ec38486cd0dde 0x2c5625684ee9627 0x1c72589c57b1625) (w 0x29a58bc62706f2 0x1e45814b198572 0x2c6e15c809c9607 0x1c0258ec2d70791))) (q (q (w 0x221c5884b1f8db6 0x2b4e1c68ad29643 0x25f2591c2970745 0x142458f4b258a82) (w 0x2ca625684d2964f 0x2cae2c683ab0e7d 0x1c7a596c12b0665 0x151c26b8b2f957a)) (q (w 0x2cc6366837b01c2 0x27a577c6d915dd 0xa3c1204b338572 0xc841f280ff166b) (w 0x2cde109838f0646 0x42259cc6db1225 0xa405e823b166e 0x2b4c13d83231586)))) (q (q (q (w 0xedc37f85030606 0x2cee37987550766 0xc8259ec54709ad 0x42259fc72f0bd2) (w 0x13f44f74b41817a 0x1ad4147832093df 0x130a5a1c2950e5e 0x2d1e2a38b45965e)) (q (w 0x2d2e3658b498e12 0x130a5a6c093015d 0xd344ac4b4f8a8e 0x1e5e3cb814a96a3) (w 0x1bfa5a9cb3b0661 0xf025aac6d90a06 0x9ea5abc27504ee 0x2d6e1d98b59876e))) (q (q (w 0x2d7600280030285 0x90436d82971429 0xcc2121cb5d0486 0x2a3c2114b5f8d4e) (w 0x35c3cb84c4951f 0x1d544f74797839e 0xcd25b1c6db16c3 0x21125a9c30316a6)) (q (w 0x178c38e8b65949e 0x21943cc814a96cf 0x235c3da81cf01ae 0xc8c112838f04b2) (w 0x23b40a180bd1516 0x2b4a5b4c113028a 0x81c1f183df0562 0x91c024832b16d2))))) (q (q (q (q (w 0x24ac37e85fb0606 0x1bcc37f805b0a06 0x13025b4c75513de 0x138c40989430a8e) (w 0xfb43da85c110ca 0x24ec12c83e511ae 0x89414780cb166e 0x2b0c191829b0476)) (q (w 0xadc1d98ad304f6 0x24ac02d8b6912ce 0x1bfc37e85030bf6 0x91c129875513de) (w 0x2b0a5b4c3030de6 0x2dae1818a87950e 0x1bd409c84b509e1 0xfb44d884c496db))) (q (q (w 0x4e40044b6f8d9e 0x2dce348871a96e3 0x2dd636580d71691 0x2dde2478493085d) (w 0x268c2614b798152 0x163446649a392da 0x24c4377896d01ae 0x21943cc881f0296)) (q (w 0x89402d82590f6a 0x44c0a180bd1516 0xccc1c781cd040e 0xac415b877b07c6) (w 0xc0c26c8247028a 0x1bfc2818aa70bf6 0x94437987550db6 0x8ec13d479984a6)))) (q (q (q (w 0xc8c0848b3716f7 0x1bfc28183031586 0x2b4c37987550db6 0x12412789670766) (w 0x94c3cc80070006 0x9ea3ccc6f3028a 0x13121c1c3830726 0x24845568b378d9e)) (q (w 0xc141208320955b 0x84c1f24b7d84ee 0x1b6c3798b5296ff 0x2d4c3cc8b6896a7) (w 0x1e660a282530db6 0x2da607680ff0011 0x2e06025804d0669 0x223bcc5470ef1))) (q (q (w 0xc8c56180bd0052 0x1e645a84b838606 0x21823ccc3411226 0x1e64491486190e2) (w 0x2d4615b82508f33 0x2e1635d8a370666 0x2d425c3c03f02cd 0x13c419a83331702)) (q (w 0x8340874b898266 0xc01f816702ca 0xccc15b8251000e 0x7c1924b8b866a) (w 0xe0a5c6c0f902d2 0x2e3e1f183e5076e 0xb9413d83831555 0x1c82555cb8f05e2)))))) (q (q (q (q (q (w 0x2e4e2638b91957a 0x176a422c8711089 0x18743974b959432 0xf94178899a972f) (w 0x4bc1284b9987be 0x2e6e19883330562 0x2e7628486d913e5 0x18625cfc61f0e39)) (q (w 0x1bcc5d0c6ff0dae 0x142438182530cae 0x203425f4ba38eaa 0x206446e888d0a8e) (w 0x1634178896d171e 0x9ec08984a30dde 0xedc5c5893d11e6 0x1b6c5c483b90766))) (q (q (w 0x94c37f86a50d4e 0x2e7449883ed0d96 0x255c308894f0432 0x1d5428487031746) (w 0x1a9c5cd4b9d8de6 0x2e741f186f30dfe 0x864284875504a6 0x256c36a89f2973b)) (q (w 0x23145d1c509173a 0x2e963cc89230eaa 0x2d9e1f6861f16cd 0x2e9e4a1858d11f1) (w 0x137c12381130669 0x21c43d9881d04b2 0x1ece4458891111a 0xcd401f801d00dd)))) (q (q (q (w 0x1cfa445c16702c6 0x21944234ba98d22 0x59c00e8162908f 0x2eb636b87009757) (w 0xc9419183571645 0x2ebe07a831e9647 0x59c0b180e912c9 0x21843fa4bb1842e)) (q (w 0x16424384230cd6 0x218615883e28feb 0x1cc45d9c6b50645 0x12fc262852b0196) (w 0x1ad45cb85e2976b 0x2e5e1938323044a 0xecc1db82f104f5 0xe0a5dbc3df07ca))) (q (q (w 0x293c4374bb985ca 0x1b0438486f90e3e 0x293e4ba886a90df 0x2eee375854710dd) (w 0x14ac5dec6eb10dd 0x267e4cf86f8977f 0x293e37c8a4f09bd 0xecc13d4bc18946)) (q (w 0x2f160b983629787 0x25aa5e3ca6f12d9 0x16345e4c6eb133e 0x2f3627b8b149797) (w 0x30c5e7cb810011 0xc7a279c4ef09e6 0x2b525e8c01d003e 0x1241284bd38196))))) (q (q (q (q (w 0x1fd630f87f497ab 0x17ba3ccc7991189 0x2f5e0448447089a 0x2ec42e280a90c36) (w 0x4bc022803f0d56 0xbf418182511736 0xa3c07a80f90482 0x94c1818ac30646)) (q (w 0x29741ed83df0eae 0x93c5694bd98432 0x226a127cbd9130a 0x96402c88a30a8e) (w 0x21bc43b87ef0f6e 0x256c36086eb0df2 0x7c28280a70c1a 0xae45258b8d004a))) (q (q (w 0xc0c12382190562 0xe441b28ad3044a 0x1b1449b47b7871e 0x219443986f90d82) (w 0x1ba430682590f6a 0x57c4b3850500a2 0x894123821902c6 0xe4418183250f6e)) (q (w 0x91e5ec824f12b2 0x1cba3dac4b709ad 0x285c1f247b78c66 0x21be56988659586) (w 0x2612432c21910c9 0x2b4c4324bd9807e 0x203c5a7893090cb 0x1bac37c886d1102)))) (q (q (q (w 0x2f2c4664bdb8d82 0x2f6e3608bdb11ae 0x2f7649884a31279 0x13fc306895b17b6) (w 0x3f44c2803f02ce 0xf3450a80cb01ea 0xee41d988650e9e 0xe9415b832b12b2)) (q (w 0x2f72123c219048e 0x256a432c50509fe 0x21be4378bdb8e9e 0x2f7e1db83b30432) (w 0x32c07a8b4f1199 0x2204569880f0646 0x1be42c6886d11d6 0x14145ef86c11792))) (q (q (w 0xedc1dc83a50606 0x2f7e4ac860d0dde 0x2f8646e8bbb1261 0xe444ac860d12b6) (w 0x53c191873706ca 0x21942828bdf065e 0x285a432c2470606 0xc9c1828a178566)) (q (w 0x24f2193c3e50646 0x24f2432c4ff10ca 0xc0c52583350dea 0x18345e4886e97bf) (w 0x24c447986c50b1a 0xecc1dc83a50432 0x203c5a7486f876e 0x163443688cd1102)))))))) (q (q (q (q (q (q (q (w 0x1b142518bc90df2 0x2f2c475480f8dda 0x58c07e886e97c7 0x8641818b8d17be) (w 0x8641818b8d1496 0x2f063768bc090df 0x2f025efc0fd09a5 0x292c1974be58d8a)) (q (w 0x8641818b8d10de 0x1c6c4c7866a90df 0x2f9e56a85e2931f 0xc825f4c58d1781) (w 0x108a5f5c6a30d72 0x1ae41924bed890e 0x12b45ef4bef8d46 0x1dbc0004bf18dce))) (q (q (w 0x263e384898e8edf 0x2b4a5f9c0590845 0x21841984bf585ca 0x2e944ac4861876e) (w 0xcb44374bf78786 0xecc50b432d8d3e 0x2b4c1ef83e5063e 0x8640b1832d10c2)) (q (w 0x91c437432d8606 0x222a123c3c3174a 0xecc13d82ef1496 0x2b4c07c83df07ca) (w 0x1a7c4308253065a 0x8641818bf7048e 0x22941f687f4865b 0x25423fac93b127e)))) (q (q (q (w 0x2f82304c6090c06 0x21be3048365071e 0x5a44378bd11495 0x2f6419a488b82c6) (w 0xc0c07c8a4b02ce 0xcb43ab888b17b3 0x91c34f86e50dce 0x1fd2123cbf70432)) (q (w 0x24aa3fac609101e 0x32c07a87f517c6 0x182413d831f05de 0xe941dc83b3142e) (w 0x2b4c1ef83e5176e 0x1a7c18188610d82 0x10b459946098dca 0xbf41b180a9030a))) (q (q (w 0xf6c1988a5d04f6 0x8e401281a716b6 0x21bc430c303063e 0x4bc0aa81251496) (w 0x942437c2530256 0x2f8615b888b807e 0x21bc19a896702be 0x2612437c30304a6)) (q (w 0xf443fa80af008a 0xcd44b383a50772 0x32c07a814f02b6 0x1714498830310de) (w 0x1b9430487570b7e 0x13fc432869f0d42 0x8645fb82470a0a 0x256a123c3c3174a))))) (q (q (q (q (w 0x91c19688650dc2 0x250a196c3c3174a 0x4ac0998ba71782 0x2f6c19643d18226) (w 0x1b6c4f94247848e 0xe041c68b58865b 0x5a2304c3e507c6 0x4bc092898512ca)) (q (w 0xb5445787f59762 0x18243aa875712ba 0x2c2432c2c50432 0x5545258325004a) (w 0x2562437c303029e 0x91c4328bc18a12 0x2f6e10c860890cb 0x22aa5f1cbbb11bd))) (q (q (w 0x2f8e5f18bf785aa 0xd941c78bf99262 0x5a45258bd100ca 0x1a7c3738bd902c6) (w 0x2f665ec816297f7 0x219437b824f065d 0x259416a88a4849f 0xb544514bfd927e)) (q (w 0x2ff4407893312ca 0x1bd412783a50772 0x3d407480fd17b2 0x292c0b181670196) (w 0xc0c10c8bfb171a 0x95c4328bdb0eae 0x22c25ecc247058a 0x2f644af82d50fea)))) (q (q (q (w 0x8645ed874f0eae 0x2f8a3fac247058a 0x2b4c19882b9015e 0x21841b2838f079a) (w 0x4ac18182c504a6 0x1a8434f8125025e 0x292c4988155029e 0x2fe2430c2c50c12)) (q (w 0x21bc39b832306ca 0xb14181814f10c2 0xcd41db888a90c3 0x21be181869f12ce) (w 0x94415c8bd70159 0xfc355806f0c36 0x7c120832f12ce 0xc8c192838d079a))) (q (q (w 0xc0c0af886f0e6e 0x24fc3bc893a90df 0x1de6360880f11ae 0x1de4495858d11d5) (w 0xee43bcc6c11792 0x1a7c3728967074a 0x1de2407c0f50196 0xedc1e6832116f6)) (q (w 0x93c1d283b90766 0x21bc06580f5101e 0xc0c12a825310c2 0x17142df87570dee) (w 0x219428284ff0c12 0x86412382c504ae 0xa6413d424f8fea 0x2b4c1d9869f0642)))))) (q (q (q (q (q (w 0x114047832f066a 0x56c4c280b1015e 0x1b141e888b110de 0x93c4af893705aa) (w 0x18243a787570b8a 0x219437b87f50a0a 0xb1410c82530606 0x72a123c24704ae)) (q (w 0x1bbc595424f8126 0x95e1ab83c084ab 0x9021e6c3ab1315 0x5943728779803e) (w 0xc923fac323063e 0x6c2407c6e5047a 0x1eac26284bf031e 0x20744468871101a))) (q (q (w 0x128c1f684df1032 0xaec19847ab8d9e 0x259c15b83349033 0x1c5413d881d8606) (w 0x207412b48618d52 0x12dc5a7486592ce 0x248a437c6c50946 0x21c64ac82470692)) (q (w 0x21c2445cadd0649 0x2d5c3fa4add865a 0xc0c0b1820110ca 0x16f40b347f592ce) (w 0x3e44c284f3007e 0x2dee16a88a089e7 0x21ba56ac36515a9 0x13cc19a486f8dda)))) (q (q (q (w 0x13ce09983030dea 0xb4616982d11159 0x163412a80590f65 0xcc2169c8cd1136) (w 0xe8c13c835704a2 0x1bcc3a38253041a 0xc0c191888b025e 0x2e3452542798db6)) (q (w 0x261436d830304f2 0x21c456e8247025e 0x24945d88b7a84f3 0x2b743a88247174a) (w 0x1ece1bb8b4a8747 0x1c2416886ef05a6 0x1af4250895b1262 0x9041af82250bca))) (q (q (w 0x21945ab83c10642 0x26145d8803f1332 0xcd436d87010bf6 0x32c4b3881d0606) (w 0x1fd407e80f901ea 0x9e41d182530de6 0x2b743a88747048e 0x13cc49e42d190e2)) (q (w 0x1bcc16882790fea 0x2b74123825310e2 0xb463f787ec84f3 0xefc19782b90395) (w 0xcba1afc20105a7 0x91c49143a38562 0x13ce243866a848f 0x16345958a6f09bd))))) (q (q (q (q (w 0xbea2f2c6ef0e12 0xd245e047ed851e 0x2192123c279048e 0xc0c191881d152e) (w 0x424003825084f3 0x21c63608bca8feb 0x231256ec14116e1 0x2dee1238b4b869a)) (q (w 0x2ec636d875513e5 0x2f065bd892312b2 0x90c3088bf712ad 0x86c0a180bd064a) (w 0x2a9c1f18049040e 0x2d4c37984fd1676 0x2f044ac86db0eaa 0x91c3cc82c504a6))) (q (q (w 0x90e491830316f6 0x29a59dc4a316e9 0x1fd25e0c03f008a 0x2dac19183e50426) (w 0x2ec440e850315a6 0x1b6c3aa8b530de6 0xc0c121892312b2 0x91c3cc82c504a6)) (q (w 0x266c1f1424396f6 0x91c4624799840e 0x422121c243068e 0xcc2123c0070006) (w 0xd1c46247f58092 0x2d9e3658b6696a7 0x4d45bdc13b0011 0x2f5e3608b3c9797)))) (q (q (q (w 0x13425ecc5091761 0x90c4894bdb8ab6 0x225fbc34317c7 0xe1413d4bf9807e) (w 0x1040044bfb872a 0x1bd435d830b09e2 0x2f263608bc897fb 0x2fe60b38bab17f1)) (q (w 0x2d3a5fbcbf712b1 0xf8a5ffc6d301c2 0x268a1d1c3b70746 0xc2c5fc49a38946) (w 0x134a5fcc333065e 0xee41974c018042 0x2cc63848b309807 0x239a602c33b1245))) (q (q (w 0x2464089812b0bca 0x1b6448584a30daa 0x2fdc28486f30dfe 0x94c4848b8b0486) (w 0x1bfc36c86a70486 0x30145fb85090de6 0x1b545ce895a980f 0x2e8c5fb4b9d8dfe)) (q (w 0x1fbc3d64ba3980e 0x296e52d896a8f5b 0x2e8c3aa8c0517c5 0x1a9c5c44ba397ee) (w 0x1bcc28489ef0d4a 0x1aec2568b8a93df 0x4cc379850909de 0x2ff45f083349717))))))) (q (q (q (q (q (q (w 0x16f40b38bab17f2 0x243409989ef1716 0x1bcc284824304a6 0x2d425f0cba317ee) (w 0x2ff4450833500be 0x59c5d58bf905aa 0x2e2c3a885bd124a 0x23f45d2813313de)) (q (w 0x90c1298be10676 0x2e8c5fb86f30a12 0x90c3aa8b9c8487 0x90e5fb85090de6) (w 0xb5645c834d122d 0xb541a183411191 0x23f61a088c485ab 0x2caa121c24317c6))) (q (q (w 0xddc46e49ef8e12 0x2fd45db4b2b92b6 0xbc41f246098c12 0xc9c1ef4b51871a) (w 0xfb44aa43278722 0x2e762c6896a9717 0x2e8e01282990481 0x2c6a599c0451665)) (q (w 0x1b6c5614b1b808a 0x2f863798966974b 0x2a9a545c6db1515 0x1bc45774be38de6) (w 0x2fc627d8bf095df 0x263239bc0f50e6d 0x4ec506498d8d5e 0x2b8e36e8ae2941b)))) (q (q (q (w 0x2c0a596c6f31659 0x1bcc5794b038412 0x2f7e3738bde95e7 0x2d7a5fac6eb0e7d) (w 0x1b2c5a74b5f8d3e 0x27be37789ee969f 0x2e725a1c39b1685 0x1a841ad4b9d8dde)) (q (w 0x2fa63628be886b7 0x26025c2c6ad1709 0x16244e349818d92 0x2c3e2a08b0e938f) (w 0x2d9a565c6cb1595 0x207454b4b678bfe 0xf4636283d0952f 0x2e5a5dac6e11769))) (q (q (w 0x1dac0004b978dc2 0x1d8e3b180008ed7 0x62000c7690001 0x1ee413940198ee6) (w 0x1dce3dd82728ed3 0xc02139c7bf04e5 0x1f2c18047b98f92 0x1eee3fd84268603)) (q (w 0x109a3dfc7fd084d 0x200c21347c99002 0x109e40284268f97 0x117221dc8070875) (w 0x209428e445d9012 0x1476413851c8ff7 0x173a3fec8410b9d 0x22343d345cf907e))))) (q (q (q (q (w 0x1176446845c8f4f 0x623fdc88d0ff5 0x220421d40199102 0x1476440851c8877) (w 0x1e1a3d2c7ef0f49 0x21e43b447878fde 0x1eee43c87ba8ed3 0x1dca3b1c87b0ec5)) (q (w 0x21ec3dc477390f6 0x1efe43d87be8f73 0x21523eac8690fa9 0x215c42547ef90ae) (w 0x642b80009003 0x1f22139c85704e5 0x20bc3d047c990ae 0x1dae417876a8f43))) (q (q (w 0x1e123e5c82f0f95 0x1f8c3d147858fc6 0x1e2e3f1878a8f47 0xc023ecc7e30fb1) (w 0x1b6c5b543018fc6 0x200e3708b428fc7 0x271a402c42b1305 0x77c54948078dde)) (q (w 0x209637a8b889013 0x178a2fcc0030bf1 0x222c3bc4827844e 0x1b245cf4779864a) (w 0x20fe5918330905f 0x2106320829f0e61 0x212e11a83070649 0x215607580fb0011)))) (q (q (q (w 0x13ce16b861f09e5 0x215e36286c3125d 0x177c142843713d9 0x101c3b248698bba) (w 0x137c26e84ab10f3 0x21ee11983248957 0x223637088818606 0x24ba4c1c60111e1)) (q (w 0x1bb44b649c78c02 0x2d0e12680089527 0x22420c8410e59 0x1b1c4884b6b8962) (w 0x18044884b898d86 0x2fde3008954973f 0xf7c17182ef1785 0xedc1f14bc387ca))) (q (q (w 0x2f0c5fd82e317f3 0x30161f384d497fb 0x1bd40a08bc10669 0xc140148320980f) (w 0xacc13d8b7d96fa 0xc9c1f283df1006 0xc7c5d181a69813 0x25e45b985dc9817)) (q (w 0x13025b9c6c912e6 0x35c2644c0d81ae 0x2b242114c0f8a7a 0x32c34b8ad69593) (w 0x2b5e36784c1097e 0x2b5a608c29b0c81 0x304256bc9b312e6 0xa545084c118892)))))) (q (q (q (q (q (w 0x1bfa508c4e30e62 0x304e37886d909f2 0x30261c886e11811 0xc8c014829b0481) (w 0x138c39886b50642 0xc145be8322982b 0xbbc171827a96fb 0x305e1d283da85df)) (q (w 0x109a51ac5771469 0x13c2240c4770902 0x12cc5484c198d66 0x322548c7130b36) (w 0xc1c09bc4b5026e 0x18c260dc0ed02e2 0x16c2318c7cb109e 0x15dc51a8c1d935a))) (q (q (w 0xee41994c1f8a5a 0x1bd41818c21827e 0x309629684be9847 0x309e29685770b61) (w 0x26cc4c389710985 0x30a62d888331062 0x1cc2615c5d50d39 0x111c0444c2d8e2a)) (q (w 0x30c608184d0985f 0x10ba619c10509a1 0x29a2cdc59d0b36 0x1cfa61ac08d00fa) (w 0x4fc4744c37875a 0x30ee384882e9873 0xf921bfc7db06fd 0x9c20047db8eb2)))) (q (q (q (w 0x1c3438f4447888e 0x1dfa61fc36d187b 0x1cf2620c6c90c3e 0x1d0a621c2a70552) (w 0x18ba153c2a70552 0x18be14287bb109a 0x30f2405c7bb1015 0xe3c4714c4586d2)) (q (w 0xe4450a4c478722 0xe445614c498dc2 0x10e43174c4b8dc2 0xe9c3888bf48c5f) (w 0x313e3738936989b 0x16c2567cacf0e39 0x16045e44c518b02 0x313e3708c4e98a7))) (q (q (w 0x1cfa62ac6f512cd 0x13427a4c57874a 0x8942f143398672 0x316e429864c98b3) (w 0x317626984430ae1 0x317e3e5884f0c59 0x1f02630c3750fa5 0xf72163c2c70596)) (q (w 0x29cc21142cb8772 0xd9452a4a738b6a 0x1bd456e84ee98c7 0x1d0c344874098cb) (w 0xe3c0818a148e83 0x216432647438dce 0x2d965b285da90b3 0x134426984430801))))) (q (q (q (q (w 0x31a600280f118cf 0x25aa635c7150e5d 0x160447c4c1d983a 0x2b0c3f1824098db) (w 0x18e43974c6f8db6 0x2aca638c27b14fe 0x31d62c08c738e12 0x2f844328b5718dd)) (q (w 0x15fc2bb87ca90cb 0x15fc2bb87fe98df 0x14f406b8c2898ef 0x30962528c2498f3) (w 0x31ee25684f909a1 0x125a305c60b15a1 0x14ec2d84ad188be 0x31fe29d8c2898fb))) (q (q (w 0x320617882e504f5 0x1cba641c20f07c9 0x1dd2608c6b51822 0x210a642cad706ca) (w 0x321e367853b0c3e 0xf92644c38f063d 0xb9c0564c8b85f2 0x323e385871a991b)) (q (w 0x16c4648c9b50985 0x325614d87349927 0x1cea64bc3651565 0xc8a4d6c5b1135a) (w 0x100264cc10315b2 0xfcc4b74c9b888a 0x25e44d986c90c52 0x23403c800887e7)))) (q (q (q (w 0x32124b7c0af0162 0x6c0564c858d92 0x9241984c9d815e 0x8b6145822c993f) (w 0x1bfa145c0c70971 0x21d225cc6f10a02 0x328e2d88ca19072 0x25fa652c0f5148d)) (q (w 0x1c0a653c1e30a82 0x3d450e4ca98ea6 0x2ba250ec6af0d3e 0x3d41914cab83d2) (w 0x71c15e809c995b 0x1d1c4e0409d8392 0x32be36c84d29383 0xc9a658c58d1345))) (q (q (w 0x32ce3a783278dc2 0x27022ddc5bb1455 0x32d62848a2b8de6 0x1cb265bc55b099d) (w 0x2fec1ef4cb98c66 0x32ee09583b90746 0xe145fd8c8117f1 0x1bcc5aa4bb7976e)) (q (w 0x32fe0b88008997b 0x2e4e34886971725 0x221426386930e41 0x176c42488471442) (w 0x1c860998162898f 0x5a40b380fb1495 0x29661b28a589093 0x1654660c0410819))))))))) (q (q (q (q (q (q (q (q (w 0x27b2661c4ef09e2 0x1d5465e46278c4e 0x33163798a50997b 0x592663c97b0b65) (w 0x292c664c335007e 0x2d943914ccb8012 0x333636883730c3e 0x333e2d889ab09bd)) (q (w 0x2b42668c13302c9 0x22415980ab0cea 0x2d5c11083c10856 0xc2419781c10b42) (w 0x2e04204804d008e 0x22625684f109de 0x16d2055c13309dd 0x2c3a568c6f91942))) (q (q (w 0x1be2669c5810e12 0x1a4c5594cd59942 0x26cc3698bff06f6 0x335e29d85b11066) (w 0x2eda66cc4850b6d 0x120c5684bb78e9a 0x1940b44ad18c0e 0x1b543a486fe99b7)) (q (w 0x337e07981a699bb 0x338636a87450dfd 0x338e0998a3709e1 0x13bc672c4670819) (w 0x33a6183800899cf 0x1bc425a8ce709e1 0x7f4094816699d7 0x3a40044ced80be)))) (q (q (q (w 0x33c61f684c899df 0x2ba2480c6011201 0x4c40b34cf399aa 0x33de2958cce99eb) (w 0x3f450a4cf98942 0x90267ec6e719f7 0x2267fc02d0bd6 0xf40b44d01807a)) (q (w 0x1a4c6674d0382c6 0x2fbc2fa4d059566 0xc9444582409a0f 0x342e15c82509a13) (w 0x115c325871113d9 0x261c26d87410e7e 0x1a0c4334d0d92ea 0x342e0228d0a90cf))) (q (q (w 0xc8a687c1cb065e 0xe4c1ed4d118dce 0x77c2be85b49a27 0x345e1df8b2c9a2b) (w 0x137a55cc6cf1571 0x184437e4d1992ea 0x3cc032815e9a37 0x24c15880a69a3b)) (q (w 0x3486377896a9a3f 0x13c240cc2bf1031 0x1fd45f04d23895a 0x346a3fac3030de6) (w 0x1a4c68c4d1b8e8a 0x1bbc2da88091062 0x1874237867a9013 0x30361f68c0c9a33))))) (q (q (q (q (w 0x52a692c39f0b61 0x1d246094d2780ae 0x34ae324873a9a53 0x1dba5accb5907b9) (w 0x12ac696c1150232 0x1172697c7ff084e 0x25d43248405100e 0x1b64286445d930e)) (q (w 0x201e37986fd0e06 0x346a698c6f30df9 0x265636b8633132a 0x33fa699c6ef1345) (w 0x180437c4cff9116 0x32c608b8cb09a6b 0x138a69bc11717d1 0x2e542624d398ab6))) (q (q (w 0x2ff610d8bfc9a77 0x203a1ccc39914f1 0x5046914d3d81fe 0x2a5654a84c49a7f) (w 0x333a6a0c3ed0981 0x14bc2ba8d438952 0xf7c1ae8a169a8b 0xac2684d4787ca)) (q (w 0x352e36c8d49899a 0x2bc26a6c06914c5 0x353e18f8323060e 0x14f42604d5189aa) (w 0x15ec6554d5381ae 0xb0616081ca9957 0x1da4d0c5051341 0x8d418f40778f06)))) (q (q (q (w 0x3556372884a8f07 0x58a6abc39709c5 0xe5c3984d5983fe 0x351e6a3831e9ab7) (w 0x357636f85690e69 0xf7a5edc6df17b5 0x119c2784d5f840e 0x13e42774d6189de)) (q (w 0x119c2d04d638de2 0x359e2778d6589e2 0x35a60fe806b02bd 0x35ae268844309a5) (w 0xc8a62ecc5d09a1 0x12c2774d6d8db6 0x7340d94d6f89d6 0x35ce20484ec9ae3))) (q (q (w 0x1bc425684f91add 0x35de31985f09aeb 0x9ba6bcc04909e1 0x3dc5844d7b80c6) (w 0x12b427d8b098dbe 0x35fe4cd83da9afb 0x32e26c0c1d90b61 0x8642e44cb98dba)) (q (w 0xbd433f4d838e9e 0xc1c25a80c89b0b 0x31aa6c3c12701d2 0x4c46b94c6b8c66) (w 0x190e15086429ae7 0x280251dc5911475 0x1b743db4a018e9e 0x3626359872c8f6f)))))) (q (q (q (q (q (w 0x1b7c21e8441099a 0x362e30b87028883 0x15444204d8d8ea2 0x26be4d787409b1f) (w 0x13aa6c8c57d0b61 0x3d40d04d93881a 0x12dc25f4d958416 0x3f427d8a06896f)) (q (w 0x346e36b8d1a940f 0x212e37280e91095 0x330a6cbc30b0669 0x1bcc5d64cc3896a) (w 0x33260978cc89b33 0x1bfa6cdc6c50df1 0x2b7a6cec6d90a0e 0x147c2d04adf8daa))) (q (q (w 0x36863758d9a9b3f 0x119c6d1c04d0819 0x156c36f84cc9b4b 0x3f437383249b4f) (w 0xfc0208ce29b53 0x10ac2d04ce38dea 0x2c5637a8b149b57 0x36a26d6c6f31b39)) (q (w 0x31226d7c303046a 0x2240b34db181fa 0x1b94192408999c6 0x8340af4db38606) (w 0x36de0be83629b6b 0xd8a6dcc2351b65 0x3cc0044dbb82ee 0x18442808bac9b7b)))) (q (q (q (w 0xc141904dbf8dea 0xb744ec4dc1846a 0x2a940ea8aae93b3 0x1c244bf4dc38a7a) (w 0x234a6e2c6cb0a76 0x40c1924dc7873a 0x26b26e4c6d90606 0x22726e5c53b0e12)) (q (w 0x29aa6e6c1f103be 0x1d342714a6b83de 0x38c3b74dcf872e 0x14ec3ba4dd181a6) (w 0x12c407887709ba7 0x15442598a3a9bab 0x375e1ae81889477 0x9ea6ecc60712ad))) (q (q (w 0x1cb414f8ddb86ae 0x4ac04d4ddd8e62 0x10e58d832f0086 0x26e014801d04d1) (w 0x294a58dcdd7038d 0x1c7a529c70906f6 0x7742da4dd786f2 0x142c0b14ddf890a)) (q (w 0x1ac41cb872e9bc3 0x261c12a4de38d46 0x100421e86789bcb 0x15041bb8ab29bcf) (w 0x37ae07c880e9bd3 0x26a6f6c4a30bc9 0xedc64f4def8522 0xd945df84d49be3))))) (q (q (q (q (w 0x2efe37380fd0646 0x37ce373810510f5 0x9b24f8c14113e1 0x287a6fac233003a) (w 0x271426f4df7876e 0x338e6718166938b 0x1cba6fcc6bb0649 0xf7a6fdc55f0c82)) (q (w 0x3e418f4dfd83fe 0x380636d84b89bff 0x1cea701c44507fd 0x135a702c7090af6) (w 0x21b46cd4e078a76 0x32161f68601190a 0x37026bfc1ff1afd 0x57a704c6e50702))) (q (q (w 0x38360978e0b80c6 0x1c0a6c8c1d91b21 0xa843204e0f8a12 0x15ec2d642a1889a) (w 0x1cc2709c4831c23 0x140c3814e158ac6 0x386623085cc9c2f 0x2f122a7c4310a9d)) (q (w 0x33942784e1b8612 0x387628089e099cb 0x209635286a71049 0x1b5425c4e1f8972) (w 0x388e03481689c43 0x19dc33f84630ca9 0x389e01683fe9c4b 0x38a60b383d3065d)))) (q (q (q (w 0x31ea321c44d0c85 0x12b46b14c7b8db2 0x281e3738a069ac7 0x11021ccc6e50731) (w 0x1b746354441887e 0x34fe37a8d3e98d7 0x28024cac7451329 0x1b9c6194a018dc2)) (q (w 0x27c637a89f09867 0x37026cac38f1b29 0x15544024dc18dca 0x1b463688826900b) (w 0x31a2279c5ff09e5 0x150c1f948278dce 0x31a60038cea87e7 0x1dd2529c6cd14a5))) (q (q (w 0x1b3c42147758d96 0x32663738c989087 0x2e4a3dac6ed0f69 0x1b8460a46858d0a) (w 0x30563738d509727 0x303a5fec74f17f9 0x1b846384c0f83c6 0x2b3e3648ace98e3)) (q (w 0x11724b7c1f712dd 0x1bbc4e2445d8b12 0x31e60f18c78938b 0x1ca404c57b1011) (w 0x1272038c0710006 0x442039c49f0852 0x240a085c10b000a 0x12c441341118692))))))) (q (q (q (q (q (q (w 0x127e3778e04893b 0x11723dac6c50f69 0x1bcc432445d88e6 0x21961178c4a904f) (w 0x33ae2968539084d 0x69a6a8c60d1205 0x381627182a18542 0xfb4715ca8f097d)) (q (w 0x158c4694e2d8946 0x38c630b8ade9c5f 0x138a719c5d10d79 0x33fc6d44e35888a) (w 0x1bfc35686af17be 0x389a67fc50701fa 0x26542f785f10886 0x374467549958c66))) (q (q (w 0x389e3698ab9098a 0x172271bc6171a61 0x3e45254e398a1e 0xb42f584009c77) (w 0x18c0044d6b9ad6 0x106c2508c049c7b 0x1fe4435897509b6 0x15ec26f4c0590ea)) (q (w 0x18e41cd84e29c7f 0x390e3e585ce9c83 0x3916031824d04d9 0x328637c8ca10b6d) (w 0x391e0038003021d 0x1a1c1f586210bb5 0x2b0425f4e498d2e 0x392e4bc89b30a86)))) (q (q (q (w 0x12fc38f801718c1 0x31864bc89b30986 0x1d7e3af878901c9 0x58a66dc0f919b5) (w 0x37ca726c12701d2 0x8640b44e4f8606 0x12146504e518a0a 0x39562b884d49ca7)) (q (w 0x2b4272bc40109a9 0x18044a84e5983aa 0x393c5254e5b8c0e 0x9a41258ad29cbb) (w 0x24031815f07aa 0x3f442582351cbf 0x397a730ce5d1c9e 0x3f43738325060e))) (q (q (w 0x92c1974e5f9c9e 0xf2c7278ad30012 0x398e07e8e5d02be 0x61c21585211cad) (w 0x398c72bc4b11baa 0x3f4373815f03fe 0x39741c783811c9e 0x1b9c72b4e639cc2)) (q (w 0x39562008e549caf 0xb02732c3910eb1 0x3994160c6790b3e 0x10a41f18449087e) (w 0x10f416087589ccb 0x10a473284d5088a 0x5fc4cd83e31caa 0x242588dd51cae))))) (q (q (q (q (w 0x398c0ae826700c6 0x398472f8ad313b2 0xe441c0838f1cba 0x393c07e86e7071a) (w 0x1b9c50a850709f6 0x92c134417f81fa 0xb06544882e8497 0x3f4031812f02c9)) (q (w 0x35ec0044a8982fe 0x9940b44dd59c9e 0x12746ea4e5587aa 0x3f40bf8e55046a) (w 0x2764125827a9bab 0xe04183800900c6 0x1b9c18f8325071a 0x22125ce4f01fa))) (q (q (w 0x12411a8e4f093a 0x3f4125825b02ca 0x2a245244e5582fe 0x33f46ea826702ca) (w 0x393c0bf824b1caa 0x79c466417f81fa 0x77444d424b913a 0x1722125c24b03aa)) (q (w 0x26ac4b64a899c32 0x33f629d85ad1357 0x34ae349868d1a55 0x18c26eac4f71b4d) (w 0x38663328669050a 0x376a72ac3750e3d 0x67c0d082bd053a 0x13b214ec1c913ba)))) (q (q (q (w 0x13b24eec049009a 0x27b26edc03d0082 0x177c2ee84370c46 0x1c3c2c1873a886f) (w 0x45c2c689c49caf 0x45c2c284de9cbb 0x210431e872c9cbf 0x1a8c35b84d49cc3)) (q (w 0x16d421885b09cc7 0x399e237867e9ccb 0x3382347c68f1471 0x185c5834a398de2) (w 0x232427d8940960f 0x13e428388be9cd3 0x36fc5c54e699cd2 0x250c49b895f098a))) (q (q (w 0x114c3824e6b9196 0xaa42da8e650cc2 0x1f0c67585b29cdb 0xaa416786610c92) (w 0x18c126826e8b67 0x39c630a894e9cdf 0x39ce4f086d512b5 0x20e43f38e6d0791)) (q (w 0x1d040ef87d10f9a 0x1f361d58581146a 0x39c44f683eb0bb5 0x1a0c51a86490cba) (w 0xaa439f87110d22 0x17ec2c083ab0e82 0x231403588aa87d7 0x240c19e82d70cbb)))))) (q (q (q (q (q (w 0x140445e47d18676 0x5bc5528e6d9256 0x6cc53380bb1cd2 0x1eb44d98975036a) (w 0x16d441e88331062 0x193423c845708b6 0x25ac3a089711ce6 0x160439f8711146a)) (q (w 0x24dc3a289328177 0x11e436c89e088f3 0x2ec16d4e758e06 0xcfc0ef82710fa2) (w 0xb1419d8903067a 0x1e7c3b988510f8e 0x1c443a082a904e6 0x2ee1d585810e7e))) (q (q (w 0x255a16dc5071189 0xfac4ab47c78c92 0x27b4732883312e6 0x9fc05d86170f8e) (w 0x1c4451a87410552 0x240c3e6831b044a 0x1a0c34781df0676 0x2ee1d585810e7e)) (q (w 0x120c4f686210cd5 0x255c3258e710452 0x1d042fd86170f8e 0x1f3418d8711146a) (w 0x1a0c347833b1206 0x1fa443185810e7e 0x77c1d580bb0792 0x1a3e24189ba84ff)))) (q (q (q (w 0x1f1e46385071265 0x232c3e6c7451c6d 0x34c23e8c6d90a0e 0x24dc23c87e98daa) (w 0x11e673a87c70fa2 0xcf44b5827f0d1e 0x77c2c0833b1206 0x34c213fc0bb0756)) (q (w 0x2b9a3e8c6d50e8a 0x12ec7358e758822 0x39d449f4e6b898a 0x39ac3e888c70a02) (w 0x25d419e89bb098a 0xf243f389b30fca 0x1f9e36a89e08fa3 0x25ac4b887d11ce5))) (q (q (w 0x1a3e347873f0d06 0x26ec3e8c48312ad 0x2ec13f868f0c2e 0x16040ef833b1206) (w 0x2ee19f89590756 0x6c40d980370edd 0x33e06e818f019e 0xde0d880370365)) (q (w 0x6ce6e8818f82de 0x20a4067854f01a6 0x114c21387bb0f46 0x1e9c2d885b51cca) (w 0x33e3f588390fca 0x240a13fc33f12b1 0x35946b1454f8676 0x6c2347c4ad0de2))))) (q (q (q (q (w 0x6ca05bc0b5016e 0x6c20d9c4270f46 0x1e743c6816f0242 0x39ca090c7650ec6) (w 0xeac2c0896b07d6 0x1e7630b895687d7 0x16d473284530365 0x208c4ba87ad1062)) (q (w 0x214a0d9c0d301c2 0x115c203864d0eca 0x114c67547e594ce 0x1e9c41885b10b6a) (w 0x34c0708dd10242 0xfb4307412181c6 0x1e7c210841d1002 0xdc0da816f0066))) (q (q (w 0x20f441a87ad14e2 0x115c22d84530b6a 0x10ec419441d8b02 0xa0c732847b07d2) (w 0x9cc3e48ceb050a 0x2552139c79f0f46 0x2c1c46589431b7e 0x12f4317846f0bc2)) (q (w 0x25cc41885b10b6a 0x5bc01b87a90f4e 0x1f94090841d04e6 0xb1437b864712e2) (w 0x38c06980e10552 0x255c2c087410366 0x1c44348868312d6 0x16040ef8a350e7e)))) (q (q (q (w 0x63c3b540378756 0x20f43e087ad0f42 0x38c01b85b3059e 0x28d40ef80e101a6) (w 0x1d04154873f0e22 0x137a01bc5810756 0x39a47364121823a 0x5c539418f8dee)) (q (w 0x63c0908765001a 0x25cc4ba80b707d6 0x20f441988310f5a 0x197c16785b50f7a) (w 0x1c444b881df0cc2 0xeac3a082a90e7e 0x1e7423c40b78b02 0x33c1e48037016e))) (q (q (w 0x77c19e833b0a9e 0x1c4451a896b0e82 0x2ec1d585810e7e 0xde05d831704fe) (w 0x15542068d4b0111 0x358c34784f108ce 0x24f46be8133095a 0x1c0430b875b118a)) (q (w 0x63c49886d90dfe 0xf0c19e854f12b2 0x1bbc37485a30352 0x22044c0370dd6) (w 0x1404031806918d2 0x121416b89ba816f 0x22ac739861712ae 0x59c065820918fe)))))))) (q (q (q (q (q (q (q (w 0x140409980b702ca 0x1bbc49e88dd118a 0x22419e89711b86 0x77c2c080370d02) (w 0x1bac4ac854f0756 0x1f442da4037806e 0x185c44a88390b02 0x2260ef80370a9e)) (q (w 0x256a05bc33d1189 0x1bcc241895715be 0x160444a88390b6a 0x2ee0ef80370112) (w 0x22b2067c4851161 0x2cca090c4850906 0x82413780af08d6 0x24cc451867900d6))) (q (q (w 0x235430e8663090a 0x1c24587853b0e3a 0x16d423780bb0d9a 0xf24162854f0b62) (w 0x223c4bc88951072 0x2dc52881a90b02 0xdc44b82d10112 0xde37981df0756)) (q (w 0x2562044c6550cf1 0x9ea01bc33f006e 0x1c5419a80bb8492 0x1f320d9c6a90d6a) (w 0x13f44e042738daa 0x15d42968c9284ff 0xa1603181668507 0x156421742a98012)))) (q (q (q (w 0x101420d42cf8ad6 0xe0c5bf43eb88e2 0xc6c2eb8684883b 0xf8221dc6cd0d32) (w 0x4e42774467841e 0x38d2235c4b50dea 0x1c4c2b744798886 0x23522a7c72f09c6)) (q (w 0x2c522acc0db01aa 0x103427645b38266 0xa7c14a83e08bc3 0x1cec2288664852b) (w 0x218c43589870c92 0x101426d460f90e6 0x1ff2317c6eb0b12 0x275232fc4071ba2))) (q (q (w 0x2d43af46638ec6 0x15e42ba87fe8d1f 0xccc1248aa08dd3 0x29da3cfc6f3065e) (w 0x1bcc67047a187d2 0x163408b84de8f4f 0x28c46cd47a98dde 0x1f4609983348f9b)) (q (w 0x131a3f2c13119c5 0x1b4c1bd85470c3e 0x1fae35284f4898f 0x1bc46ba84ad1b25) (w 0xcc45ea83328ffb 0x214e07d8e509003 0x57a44bc6f319b9 0x90c481494381e6))))) (q (q (q (q (w 0x275607581629377 0x592024c049170d 0x59a518c12701d6 0x2c140644a358266) (w 0x29c62568dd494a3 0x156c36f84ad1a91 0x2c1651b84ee95bf 0x1772583c12b065d)) (q (w 0x57a143c287051a 0xab44f645dd825a 0x2c566b78d92961f 0xc825bfc133065d) (w 0x5825c3c69f0d5e 0x9420b0c4f11982 0x35e212fc03f04be 0x8941384bd5809a))) (q (q (w 0x15ec2418a9898ff 0x13b40268b849533 0x2e1607b8162809b 0x1886311862113d9) (w 0x1c6c311cabd1571 0x338e23e866a99c3 0x130a6b2c05f02cd 0x11c2064d798942)) (q (w 0x364e1f684c4808f 0x31fa6e1c53b1909 0x31fe21185df00a2 0x8b62ef822d0bb5) (w 0x122a426c7691099 0x4d457f448b9016 0x19a2405c4b10616 0x1ed2334c4510c92)))) (q (q (q (w 0x2baa57fcbe5028e 0x14e42db4aeb8a82 0x38d6218866a9bab 0x39ae1d483a70f81) (w 0x392a736c3b907c5 0x158c6ab4e4b8946 0xdec5dd4d578e9e 0x39d607a8de09ce7)) (q (w 0x5924a1c0691285 0x841ff4e7781f6 0x39ee146866a9cf3 0x26c25c2c20b1709) (w 0xc2c57e49b187da 0x39fe02084f49cfb 0x16ca740c40d09e9 0x38c3b245b389f6))) (q (q (w 0x3a1601c868e9d07 0x3a1e3a5839d1c29 0x136c744c457137d 0x20ac2a64e8b8b12) (w 0xe446e3454d8f92 0x20ae387869c8f93 0x312462580290211 0xe443a78b929b8f)) (q (w 0x1d3c2b18e389d1b 0xd344814e398426 0x1c36386871c9d1f 0x1d841f2874f11dd) (w 0x300c47c4e918722 0x7e410988ee9d27 0x3a5e62489549d2b 0x109a74cc1730389)))))) (q (q (q (q (q (w 0x3a2637685331d12 0x2f241a982ad0761 0x3a267448bbd137e 0x16243848e4b084d) (w 0xe3c6054e9b8b06 0x101453b4e9d81ea 0x1d3c1f24e9f87de 0x32944694ea18722)) (q (w 0x32944664ea39252 0x3a761058e9c9d4b 0x226a753c3030e6d 0x22ea754c20b042a) (w 0x26cc6c94ea39d46 0x3ab637c886d1d57 0x3abe25186ed0d8a 0x2372758ce9d11b5))) (q (q (w 0x3a9c4714eb3994a 0x23147588eb30dca 0x14ec29e852b1d1e 0x14ec7578e8f1d46) (w 0x90c08889470a7a 0x1cc454f83de9d5f 0x1c1c62b8332953f 0x2d6c1994c578d52)) (q (w 0x1ed475789129d67 0x14d42a28a769d5f 0x1b9450a4eb581be 0x3ade62388e31d3a) (w 0x3ae622784570cc9 0x109a75dc243128d 0x1a7c4b34ebd87d2 0xd941d28113142a)))) (q (q (q (w 0x30de3888c369d7f 0x1cfc22b870f084d 0x115c2a64ec18e82 0x2fd65fa87410e1e) (w 0xfa474f865f1055 0x197e06984a307da 0x13a415cbb712a1 0x754331404f811a)) (q (w 0x3b0e05a8ae901be 0x22e2751cea31211 0x6ac2da4ec59892 0x1cfa763cec1089e) (w 0x33aa764c71106a6 0x33aa763c5391d8e 0x1cec08f84570f2a 0x3b2e01c8711186e))) (q (q (w 0xec40f982a70149 0x1db43c787e10f5e 0x113c22c811f0b6a 0xe46758ec71d82) (w 0x3b12052cecb0a72 0x3adc46541f39bc2 0xaac12c44599232 0x35c40f94259854e)) (q (w 0x1d0412c8ddf0116 0x3aa40f942598b46 0xb3405141f39d8a 0xebc0d581af0f82) (w 0xe408987cb04b2 0x77422785b48147 0x47c22c81f30146 0x1e143d1879502de))))) (q (q (q (q (w 0x14ec7518ecb014a 0x12fc612852b0a72 0x3400b8011002a 0x3b0c06580b50ebe) (w 0xe408883431d5e 0x25d44c3883909b6 0x2b1c3d687871366 0x21b443588750226)) (q (w 0x168c37c8be510ee 0x1b1425d86f71d76 0x3a3c25186ed09b2 0x28e2028e428023) (w 0x1ffa052c5cf0d39 0x247a0b7c5430a66 0x3af425f41af9c5e 0x966415892083e7))) (q (q (w 0x12fc26d80171d09 0x21b443589b312ea 0x1bb436286f917ca 0xe476142a78946) (w 0x21d44ba883909b6 0x1b1437c8be510d6 0xaae15384a30dda 0xb361f484071d3d)) (q (w 0x38d222cc2011199 0x19a428b854d0872 0x162c08f84e08873 0x4213879108aa) (w 0x34c07184a31ba2 0x247c625890e8003 0x15ec0084517929a 0x23404c80428b17)))) (q (q (q (w 0x23bc4d383b90396 0x3a4004858d025e 0x253448f890f1892 0x15cc747858b1182) (w 0x44412183430022 0x23044a2890f1bd6 0x10e12183431d1e 0x90c0218303121d)) (q (w 0x10e008857b0686 0x3ad22f7c6b10bdd 0x34211466981a2 0x94c2c5475f8862) (w 0x1e1e05a86628b17 0x223d1cad3063d 0x2eec46c47af8246 0xc0c50a873706ca))) (q (q (w 0x2514487891f0dca 0xd0c74782431182 0x1f062c580cb04a6 0x269c46082071169) (w 0x82c10c88d89057 0x30963ab8608958f 0x1f040214d7191be 0x26ec48f47c184a6)) (q (w 0x94c008857b1c5f 0x3a1629d87b49c6b 0x343a685cd0b0395 0x3a9c466812b0772) (w 0x343e2958eb10dca 0x2302751c13b065d 0x20ac1298d0f1376 0xf6c1498cde9a1f))))))) (q (q (q (q (q (q (w 0x1141c1827b0012 0x72c15c817302e2 0x4ac1dc832f0392 0x343c45c88d111ce) (w 0x1cda149c52b1056 0x21bc14947378dca 0x15cc1a18e8f0f6a 0x16342bd8e350f82)) (q (w 0x94c02182530022 0x395472589ec8087 0xa4e3628979188a 0x10e12981110085) (w 0x1c8e5b98ad50e45 0x3a6c3bf83011855 0x25e425f8c3f0e12 0x1be4436886b1366))) (q (q (w 0x4437686c50946 0x34402182530686 0x39405c869c8603 0x3a6c3bf878b0baa) (w 0x25e425f83f50e12 0x1be4436886b1366 0x4437686c50946 0x10c1298e8f0686)) (q (w 0x2362180c7b50602 0x2304487891f1d3a 0x1c6638c8c2a8f83 0x1f021bfc76906fd) (w 0x14ac29d85471376 0x94c74783430602 0x94c08880430ba6 0x2534624890e8603)))) (q (q (q (w 0x2b5406587b495ab 0xd0c121858b123e 0xa459a458b8602 0x312474685171d22) (w 0xee46858e9295ab 0x2b5446588f90256 0x1d3c65d4ad59056 0x243c45c891911ce)) (q (w 0x1634717882b15aa 0x15cc1a18e8f0af6 0x10c2e982530022 0x462c5852b0602) (w 0x42021c6690989 0x237a008c2530222 0x1c8a180c92503f2 0x187c37c886d12f2))) (q (q (w 0x1c8e4d98ab88b17 0x1d5c17a8b510f31 0x184c3728d0695ab 0x81c4664b51846a) (w 0x2b4a5b9ce9511b2 0x18d42f94c2b8492 0x9c2622c6130462 0xf6a65dc3ff00d2)) (q (w 0x341e4cd8cdf93b2 0x274a685c38513b1 0x1c546fd49d383fe 0x200c4ec8a111c12) (w 0xe4475089db05ba 0xecc4ec49db8dc2 0x2fe2687c3e507be 0x343c1c28bfb13b2))))) (q (q (q (q (w 0x26458d81ca97f3 0x36c4734b1b8252 0x36c4874dfb916a 0x18cc2f94e2f9182) (w 0x101c2704e358c26 0x237c1ce87829d1b 0x36c48a4e8f92a2 0x38445c4ea1918e)) (q (w 0x230a55dcabb1166 0x1902753c91101b6 0x69c39a807d00fe 0x28b422c88d89d53) (w 0x7d40fe889a88b3 0x2334104889c945b 0x187c2f14a2d945a 0x3ac604980a69d5f))) (q (q (w 0x9ea505c12f1415 0x23a275ac2e105da 0x2275bc9d303ea 0x23e44948ebd941a) (w 0xb5c21c4907920e 0x7ec10988e885af 0x3a3608e8e8c8873 0x3b0e37282351585)) (q (w 0xc7c4c6822f1d65 0xefc1de827a9d97 0x84c1cb8d0e9d9b 0x342e6858e6c9d9f) (w 0x3aa266fc17319bd 0xc8c18f86b5046a 0x31f2736c6e1073a 0x335637686c519aa)))) (q (q (q (w 0x3a1466a8aff0555 0x2bfe1748d128557 0x2f123c3c0e30f0d 0x7a41534bc58d4e) (w 0x1b1425184c30b62 0x33560e68de0854f 0x21d406588390b62 0x136425d86f90f6a)) (q (w 0x168c37686c50dee 0xa9a689cbe50226 0x20e443689b3067e 0x1bb436286f910ea) (w 0x3a161178ac2854f 0x3aa64878db91289 0x22ca768c1710539 0x1c2c28e4ed396d2))) (q (q (w 0x22a442580088a3b 0x1c2e031806b00d2 0xa740348063197d 0x2ae4478429d82be) (w 0x10141668042997f 0x10e29a86c50946 0x1a7276ac03d04d1 0x85c44d4ed78bb2)) (q (w 0x35c5eb4ed9841a 0x3b6e29d8d1297af 0xe8e68783a317f5 0xaae2bd853b0555) (w 0x232a76ec0111205 0x109a762c8bb1d8a 0x309c7328d2d089e 0x15ec0a380d90b6a)))))) (q (q (q (q (q (w 0x51c1558ec4828f 0x20e42bd8be50196 0x21ac4ba8a6710ea 0x128c37686c50df2) (w 0x24a452388d2828f 0x113e69788c48557 0x25d42bd862f07de 0x14b4262843510d6)) (q (w 0x26cc25181470986 0x1bb436286f910da 0x21435a89de828f 0x69c1918e6d045e) (w 0x277e4b486e1063e 0x2c441b284bd17cd 0x230c463861f105e 0x22d44158db915aa))) (q (q (w 0x2f9e06586c51182 0x16242c188790ffd 0x2f9c06c80cd1c96 0x3b74384897312f2) (w 0x1bb436286f910da 0x3a6a43cc58d028e 0x1384736c6c51a5a 0x128c5f380d910f2)) (q (w 0x1c242c681471dba 0x25d4436897912e6 0x1bb436286f910d6 0x27643b048799246) (w 0x23c25f3c38f02e6 0x6845f38edf87da 0x23742c6838f0f06 0x1314261852b1dba)))) (q (q (q (w 0x1be443689b30946 0x16345b986c50dda 0x3af476f4be790de 0xe3c07680ff1d86) (w 0x2f9c46e858d1dba 0x21b44d984a3098a 0x51c36286ed0df2 0x341a43cc87910de)) (q (w 0x21e44914be782e6 0x341e5f381a090f3 0x21243cc8791225 0x6741ed844b05e6) (w 0x2f9e5f3899b1a0e 0x2f9c4778e39174d 0x32cc4714d078ae6 0x8bc1198d0711b2))) (q (q (w 0x341e6238b73063e 0x2304465882b1965 0x32c25d8d0701ae 0x1ad474389de9a0f) (w 0x6bc46983230872 0x24a406b86e10f92 0x32c683891f1176 0x10e66248996835f)) (q (w 0x25324edc74f13b5 0x4d44834d079892 0x32cc47c83031d66 0xc7c4c6822f0466) (w 0x1a7c43d89069967 0xc0c7498331026a 0x2b4c47c83b70492 0x341c43dccb30722))))) (q (q (q (q (w 0x10e600884391967 0x266c60183630175 0x2f405f81b311e6 0x12ec18188651b8e) (w 0x2ee4cb83911d2a 0x244ec80bf139d 0xc0c74883910466 0x253428b8a0d0772)) (q (w 0x3ab44aa451791de 0x1bb436284a313b6 0x2f448349979d86 0x27641248e930136) (w 0x276c4cb838115a6 0x10e405d80110a2e 0x21e426c86f7035e 0x26e76e81470b1a))) (q (q (w 0xcba0d7c1350011 0x29fc12483bf1796 0x265e370888d142a 0x7224e7c24d1d45) (w 0x26c4914e39817e 0x81c6858d0e8137 0x24644738d0b8e9e 0x3b7404d890f1212)) (q (w 0x26e43c858d028e 0x259c1248ad31319 0x2f241d280cb065e 0x21ea43ccbe50226) (w 0x238a43dcd0716e6 0x45c5f24b739892 0x3b1406b887b1d0f 0x51c43c80cb0022)))) (q (q (q (w 0x29243ccedd0136 0x3b2438683550e32 0xb32052c709130e 0x1f8415683b10236) (w 0x261c39d84570f96 0x128c376897509b6 0x1cec22b87cb014a 0x25d44c384c509b6)) (q (w 0x150c29989b312f2 0x1ed45f2886d10d6 0x128c3848bc90df2 0x256a052c6ed0d8a) (w 0x2ec28b835593b6 0x29476e81470872 0x280a05dc09b10f2 0x10e637083911766))) (q (q (w 0x26c05d8e871189 0x92456d898c8177 0xe94089832f12ce 0x35c1558bc917ca) (w 0xd8c13d42ab8196 0xcbc0048249017e 0x8bc76681b3139e 0x1b841818ac3150e)) (q (w 0x3b3450f41b3932e 0x6cc1cd870d94fe 0x23a20d9cbe50226 0x29449481b31d0e) (w 0x3b7405d88bb0556 0x1f7c74440bb8136 0x25d44c3876509b6 0x46408b8d2d1c96)))))))))) (q (q (q (q (w 0x1be45f2886d10d6 0x1bb436284a30e12 0xaae3a78ece8367 0x33406c81b31232) (w 0x33645c89091576 0x24646858d3711cd 0x242445c80cd014a 0x51c04d80bb121e)) (q (w 0x2924759409b9dba 0x263411782330177 0x35c2066c303063e 0x1c7446c88db0c3e) (w 0x3341b2838f1776 0x16344d38e0d1b72 0x21b44bc87090af6 0x36637686c50df2))) (q (q (w 0x51e334876f03e5 0x4406580d91965 0x6ce2bd858d134e 0x2332051c0a30d39) (w 0x3a407c8009141a 0x163443780d901ea 0x4465940d98366 0x3642bd858d134e)) (q (w 0x145c4ed89068367 0x3640d980e901f2 0x4404d8edd134e 0x57a06cc58d0af6) (w 0x3b42094c0630252 0x3440a341b38246 0x364491414781be 0x57c124825e81b3)))) (q (q (q (w 0xee40958b0707b6 0x14ac095829c83e7 0xd945dd8bbd11a2 0x239c484857303e6) (w 0x26c5128edd0b1a 0x266a12fc0d90af6 0xa766fe83e505d2 0xe541c289d90f31)) (q (w 0x3af228bc74f053a 0x21bc46880f301ce 0x145c48c825f0196 0x243c512890911ce) (w 0x3b742bd858d01b2 0x14f45b940d98136 0x97e1058d131db6 0x2f245dd8ebf17d1))) (q (q (w 0x97c56389a71a0e 0x20e46ef425f8432 0x14f443a89d31136 0x1bb43628d130df2) (w 0x282a28bc20b042a 0x253438cc86516b6 0x29428b87df8012 0x97c06580e901f2)) (q (w 0x36404d8edd0432 0x3e438c800884bf 0x39d46f088e301d2 0x3b6c5f2853d0226) (w 0x136425d85a31a26 0x5178dee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,465525885987833413378274718258694285598726),(8,544992735355641897),(12,126033025614159698469126149),(27,436884902009806879),(33,6896318874841810428522547734790150),(35,13826056335),(36,972869339471618183),(38,67103352950441691359535254),(39,59847953106111429574983815),(56,92369178460297),(57,131956429430928),(59,14315015698960621871108),(68,72846488539933675269521582),(77,45943645725843942057443380),(78,549707643026093256057979797638),(81,562166743273937627155034248941752354922546),(82,309521583664734564788336066580),(85,9076798002144061571225),(91,10201079861),(93,74356059151247448072044676),(102,58337607587422024026456198),(103,1134986279256858705),(108,36573843393999663182381108),(133,954862087519273109),(136,11275280449),(144,131951059804241),(148,6235720160275651002503),(155,7932901679850289528979),(163,6896306494534649409525581432922118),(176,4990007617582793573196550827589780),(183,1783494178157273166),(188,9224371956933029240979),(191,8265100717857529208985),(199,1121515609998917656),(201,837758051981418645),(203,435803256654214220941869826184),(209,66497856896837421320347788),(215,87421308944516),(217,549711874266461908909560070291),(249,58337607533373881098379412),(278,59156568563266547544185103954687098884),(289,1843241),(291,954848893111279751),(293,711654512695975969),(295,67102393539577835217404049),(298,1720442133703827487),(299,864796144500588702),(300,9335079409980520824896),(303,3914953236462722519458190681702452),(313,139104932995241),(316,9076897068139441995924),(319,1139547611433017559),(321,287231408923033159851550441492),(322,7969754636150751019143),(323,107598678058756990325727277),(325,981902380739747991),(329,567611759686313077311048477859237300019246),(330,9445800424966601416864),(334,77378373745318368485040281),(336,594282856124500891624589729940),(339,2454429082889943008314411484454936),(340,65288229979346952348909700),(341,1139534413736255645),(352,63145550647122476797166260155119534116),(355,1819489987478298665),(357,1153027620096835743),(358,3320805793169309999122),(359,139103053660317),(360,3547457),(361,999895335282401430),(362,136351522684969),(363,61147003104702867452716371966286856209),(365,136903762026520),(375,106115355779217),(384,8855162322339282550812),(399,103366241058964),(403,9445872482560035258516),(406,140754200232117),(407,12752044182),(411,99517413433477),(412,609133602644441519251971555463),(426,8301904127414525755516),(429,9261116804849248575636),(431,8302034728504513470614),(447,19345063877848428137775132),(449,106115557081245),(453,139100905914525),(460,125906229502109),(463,1589837746590695486),(465,9445872482559229952150),(482,4612122915425703477313),(486,37783211921961261162004511),(488,76167972019519914704175189),(501,12101532540046865457220),(505,1878069770868924493),(526,9445746381770133455005),(531,224306412503116),(539,484581366593525060521805575663115454234660),(540,9445872497404247711892),(541,51177813389013529809865595747207389204),(544,9445872495206566863053),(547,15302434957),(551,6936960453887594112482747777384452),(556,725163659088871452),(558,227056735150159),(563,77378373754336014173970577),(565,122060287959187),(572,1153060606586691772),(576,1837530776884428881),(581,33853465129440271045066768),(590,1026939476591943827),(591,1720443784515035223),(597,119998505701174801837768708),(603,299617157098853708131344203844),(604,1153058410180829337),(608,1531274456545656852),(611,20771479603946580317128939724305834004),(612,287231408959917638049996210196),(615,990910679573102740),(619,12544308438262644121620),(622,1540282755446259734),(625,1153060608667254972),(630,999917878962077846),(633,13577366650332836798481),(651,262728064474492537590930449660214602555477),(654,126035128804232467466305562),(678,37480242601799905253621788),(679,5192923329947888899567644306800796),(684,954848886466486293),(709,30076785510776646253013871270965321820),(717,122609976574111),(729,122060220833945),(733,76473782561664169179316385),(743,27112800355),(750,7932820615056929751176),(752,8191327264457878585478),(754,4612077876679308206102),(759,9261364533069216522436),(761,1062977070777794724),(764,4422080338314117699579800034803847),(772,1153054008711487648),(773,131956697014313),(775,113945760035719670531948623),(784,34156176249234388490338350),(785,1715926989540073554),(787,309519165997544756920166334510),(791,1540297598853333071),(792,37480722248671019093557292),(801,138554573168781),(814,92917926658064),(815,562166078619303110433343023223985238351878),(817,1106912743459221716996),(820,3431477246561202905094),(834,309517654471344368206515503124),(839,15717068780757343856017412),(846,124826092412252981700476978),(872,107598382910851808959569961),(884,1783478785128718412),(897,140754200363224),(898,4132570621552836050990),(901,6678482547141717557264),(902,76471531775131259407425686),(912,972895727750684820),(913,1878056576125411410),(921,12618009843414641926169),(923,8449478080004806123673),(928,210014103650366),(929,117110941851805),(943,99135754550044025019342853),(944,869298093987987615),(945,216055242866692),(946,218254266122244),(947,11400650838089163833364),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,7748447747163028619411),(953,216057927548972),(954,15385147558010427047996),(955,15532680978203457241108),(956,73752887527039391577047177),(957,1153027620096827559),(958,3547445),(959,1711436585663037532),(961,1031427680908943508),(962,3350799),(963,25691629156803867679301638),(965,3350805),(967,3252503),(969,9445872510601272983731),(970,3350807),(971,2352969988615760482746069625782280),(972,9445746381770133438623),(973,3547417),(974,136904835407984),(975,1121500772364001430),(976,27203967239140392348729348),(977,869294245563105428),(978,3547421),(979,139104932995288),(980,1540278906819698713),(981,19608161693956502602497815978887585814),(982,3547423),(983,716156463525970052),(985,4612068869480053448724),(986,4464580490782332067860),(987,9445872513900143747260),(988,1769946542883889170),(989,213861052039244),(990,217707194990636),(991,216060075294796),(992,4624944053267299324217251208593432),(993,224854020571180),(995,9187559531922454118424),(996,1139514621720789020),(997,222657145061452),(998,1535794001306517589),(999,1153058410315186405),(1000,1108003717779865753),(1001,2140029502323630850052),(1002,3252537),(1004,3350841),(1005,623996742056093833370596147360),(1007,4543737650783267357940195529818208),(1009,136901815607429),(1010,972895727750684807),(1011,139104932921560),(1012,140754468937960),(1013,9076901588234025877654),(1014,8855301943827497287845),(1015,3285359),(1018,136901949825159),(1019,3481929),(1020,3514697),(1021,124826092304153396034289690),(1022,9187478466586318905550),(1023,217709342736460),(1024,1107989973884584104),(1025,1153060604975915181),(1026,9445872508950864920789),(1027,9445854489604888641688),(1028,29319661219447289413885974),(1029,117108659953811),(1031,1031423832416747653),(1032,67102393593621030745907350),(1034,117658348167263),(1036,135255970693295),(1038,135252078354582),(1040,3514711),(1042,1103500670391353497),(1043,75264044851098923214028950),(1045,869283245211238424),(1047,14020088513050473963580),(1051,3023201),(1052,3514721),(1053,1153027619291390109),(1055,5111776360371108715396042048372884),(1056,633901773896676373164203933900),(1057,126034501659974905484714052),(1058,3449189),(1059,3481957),(1060,972894628239057032),(1061,1031423831812808851),(1062,200664764760108),(1065,8301994206003068993669),(1066,117108257235078),(1067,125358553636981),(1068,1819515829558558766),(1069,4132570614954423861292),(1072,1139548706582134934),(1073,3481969),(1074,1139516820744937641),(1075,1860051525142560830),(1076,484581366410975945541715262895598315356196),(1079,37783396443445195127889940),(1080,4612231011162743357471),(1087,12101573074642400837702),(1088,1098977826223325317),(1093,1098977826827509908),(1094,1139510222869659781),(1099,139104932790465),(1150,10200981545),(1152,1026913082138239016),(1185,6235720159176139391109),(1201,689131017068421254),(1202,84122438606985),(1203,135252682383510),(1204,846776247090651269),(1205,1720443785051881534),(1206,12618104422856248696854),(1207,62870636590033325060661384),(1208,210013029818430),(1209,3416421),(1210,3383639),(1211,2810185),(1212,3416445),(1213,3121505),(1214,309521886338974382107604516944),(1215,309521886338974382107604516896),(1216,37783433323428041827393568),(1217,1026907584580100126),(1218,99516071190662),(1219,3383679),(1220,3137917),(1221,37783211921961260960677919),(1222,135802303979668),(1223,309520072839564499569741529136),(1224,134702322122872),(1225,1157562001754161216),(1226,626472924513770032804258398420),(1227,1139510222869749908),(1228,8302007698110253547656),(1229,106115691282591),(1230,7969862721992052097160),(1231,1724945185656176744),(1232,8302025742199402438809),(1233,292188911588520833979833827348),(1234,9150310206077084893214),(1235,869283249036984350),(1236,65287639638491247896166430),(1237,13023932792477858832406),(1238,36876591425296876916408352),(1239,4058720597062372016160),(1240,107598678058756989453492260),(1241,3416405),(1242,2892117),(1243,8597047495454515265576),(1244,292183169190877664491053039648),(1245,1843368),(1246,118210252128406),(1247,1720443785052012638),(1248,1139547611433017560),(1249,3449173),(1250,14094852763866106617878),(1251,1026937271394050132),(1252,1535780805421957152),(1253,12581116359116990316576),(1254,837769048171552933),(1255,104464947339399),(1256,65287861012938630558646300),(1257,869283249036443676),(1258,7969952794534355320979),(1259,689132662241525788),(1260,106115355779241),(1262,999917878961823879),(1263,5132043907440586469611377580548244),(1264,136905574121688),(1265,107598936367218867256721444),(1266,9445872508951536042172),(1267,1153060608666992819),(1268,139104663568468),(1269,139104663273524),(1270,3320765255823988736044),(1271,1720443782971269151),(1272,118209446748295),(1273,140754200461528),(1274,1098981675319402643),(1275,1098995419684708499),(1276,117110136283270),(1277,9445818439365111021737),(1278,846776247359185044),(1279,135251876823103),(1280,9335178524913699397813),(1281,9445872513898734166197),(1282,75264709114048806460637334),(1283,990910129817165977),(1284,115465034242424706859458622),(1285,104464947290247),(1286,106114214781063),(1287,7305671843998910709895),(1288,77380587606836832189685934),(1289,9335025395928627650708),(1290,134153036538004),(1291,105015844151461),(1292,2924885),(1293,2353017036080758018233946767392788),(1294,1139546507558756505),(1295,104465350074518),(1296,3514709),(1297,9297843613625530097688),(1299,8892375584755768656008),(1300,725165861937872960),(1301,139104932864216),(1302,725163654659670032),(1303,3449209),(1304,7969961830870668173448),(1305,8302007728899599098006),(1306,972895727750684808),(1307,14161330326),(1308,1139547611097399511),(1309,1139534415481462938),(1310,9445818439365110866080),(1311,115465033877619942432948246),(1312,7969862734086948462728),(1313,118207768879236),(1314,118209446723734),(1315,139100368904340),(1316,84122774061188),(1317,10268893316),(1318,9445872482559699689625),(1319,299617157098853709230990049302),(1320,4259781443474712086255924619149459),(1321,1711436584387518493),(1322,1711436585662906428),(1323,1711436585663037500),(1324,14020520895449146540148),(1325,309521886412797393246775394364),(1326,869298093920936096),(1327,707149264137011332),(1328,86321931657350),(1329,7969714102104837128325),(1330,1008928926440472731),(1331,1540284404713799750),(1332,83023128215684),(1333,711652310518341665),(1334,3449175),(1335,3137879),(1336,1139534415213011140),(1337,31435650401713008196976648),(1338,31435650401713008331194376),(1339,3320765255821304053764),(1340,1099004215777730733),(1341,623995533130310267332200071364),(1342,76171182140357687318487176),(1343,139100905971886),(1344,1139544858291454100),(1345,13023964333070359429180),(1346,309521886338924839761984585760),(1347,1098981675319574661),(1348,9445746396616225054880),(1349,136901345706132),(1350,1589824000614875206),(1351,1535784652907249672),(1352,1139531116677685405),(1353,12618117933655130808342),(1354,7221379653189542463486212480466964),(1355,9076897062090651648148),(1356,1932106369059225687),(1357,3121495),(1358,139100368904339),(1359,63475829722059680229620919628446220382),(1360,12013912236),(1361,139100368904325),(1362,12544222866021097578525),(1363,1153058410315186357),(1364,1585329197751713824),(1365,1153054008711315613),(1366,102767107247278954608328724),(1367,1535780805556273184),(1368,1585329197751697440),(1369,309521886338924840862301519904),(1370,1544788004811014176),(1371,12987016787982039646225),(1372,1531279404817883218),(1373,810733705034899477),(1374,3121493),(1375,940937193163764738970586939412),(1376,114852565098911131373248581),(1377,134153036538020),(1378,74357940935336641831592114),(1380,31435650392705808942235656),(1381,37783433354950489835978772),(1382,14020088509751603462227),(1383,940942028867007175288410374204),(1384,36574359997423613681319968),(1385,106115557138606),(1386,72846082535908822301802655),(1387,1032498818955718821412696924228),(1388,103915996954781),(1390,14429642884),(1391,9335065929974877429893),(1392,1139547611433074881),(1393,9335097462319832473764),(1394,864776896871931929),(1395,1540284404713824326),(1396,12986944728738130296861),(1397,12987070831177568067609),(1398,3579082729299630407712),(1399,136904768676053),(1400,108312969494662),(1401,136905640886422),(1402,9076770979996205498463),(1403,29319919505397767626555414),(1404,8449599696438547349637),(1405,9224480056518695886995),(1406,63475173286816934754680979),(1407,7121298991500185829533),(1408,959354142341644435),(1409,7674552683927042113669),(1410,9076798002144061210774),(1411,104464746012825),(1412,9335025395928627650713),(1413,29319661241973535297241117),(1414,7969709596305985249416),(1415,33551012259561783922475052),(1416,114852565098911132782731356),(1417,4612122915425703477301),(1418,9076798002144061571278),(1419,114852565098911132782338093),(1420,53199193175658590463164552),(1421,4503234736435614099234905578946695),(1422,96718234826099057001496593),(1423,1121531562716496053),(1424,129359674934286682879205468),(1425,623995531359238162279860240532),(1426,309521886338974382107604418589),(1427,9187586561774139646105),(1428,9002984003701568995476),(1429,138548934615101),(1430,1121500772766572697),(1431,12581242475301330190396),(1432,562997787881807901),(1433,113260906135695),(1434,1026918033095172228),(1435,12544240880419607183380),(1436,16712114228),(1437,4612077878328240087065),(1438,102763306875727298473205780),(1439,5192923331761572817436508843057330),(1440,7822122132367738052740),(1441,92919940923524),(1442,309521886338902317915691253780),(1443,309521886338870791067555569684),(1444,37783211890433314655543316),(1445,10201538601),(1446,62870636662092569238446216),(1447,12544348966810663755796),(1448,8892362075606959333524),(1449,10201079849),(1450,1153058410315129045),(1451,105565935476894),(1452,9445602263833949634732),(1453,12953575596),(1454,963857191877664901),(1455,16443228326),(1456,1121530462735098049),(1457,1121520016703365301),(1458,115154464449364470646194244),(1459,37783433377473435774976036),(1460,99516339626118),(1461,117112149426308),(1462,118761685827731),(1463,107606942200102011332231188),(1464,118207634522244),(1466,4612068869479717904409),(1467,123709689569425),(1468,68010120854394692944625800),(1469,87421309042820),(1470,9003038032051945513128),(1471,118210252030105),(1472,135253286338695),(1473,1098981675319353478),(1474,7969952812676565639318),(1475,135802303979684),(1476,125356406153333),(1477,1135032458745126981),(1478,73752444805181622010978437),(1479,1153027619291398301),(1480,103065538357668497993728060),(1481,77380587534779238151790760),(1482,103065206253218178899132484),(1483,59155838735741777242160202555335680068),(1484,9445818439364976574623),(1485,9076653866062714306713),(1486,1720443782971244575),(1487,1026919679208005684),(1488,77380440041902439904510120),(1489,125355601207437),(1490,136901815607460),(1491,1135024764445753439),(1492,1720439935486115902),(1493,972865490711134341),(1494,1121531562716602584),(1495,846776246755106969),(1496,1121520016770474165),(1498,6896653167013176940455133813817412),(1499,139104395731104),(1500,1085473625753395357),(1501,4612231011162609123357),(1502,563016480854868028),(1503,4320673239638349344212589275455592),(1504,6494006103054195196039),(1505,1153027620096704657),(1506,75566903486297736943493277),(1507,14130737436900431929366),(1508,563016480854884414),(1509,10671546500),(1510,9076811516241478590614),(1511,1107994921686679684),(1512,103366240837765),(1513,103366240018453),(1514,9076770979996205637767),(1515,102763306898245296610058265),(1516,1121520015226871961),(1517,9335065929974743187604),(1518,14363033683),(1519,7969952822025031950489),(1520,136901949825174),(1521,140754200363189),(1522,4464580491881843695638),(1523,3914970570949589658394512000712836),(1525,124807187701924),(1526,12101573076290526912520),(1527,124806717800596),(1528,968391031027835033),(1529,12101532530699741241361),(1530,63473152117131092933428896622275182620),(1531,1135032458745421929),(1532,1153060605781156000),(1533,139101174472878),(1534,139103321989265),(1535,12544348966810663952413),(1536,73752444949314401467441285),(1537,106114013454486),(1538,513186355233304162831604765156666373701702),(1539,64986330637898063820193927),(1540,77380587534764394274947232),(1541,564567155771003225575670390932),(1542,12544240884268098887705),(1543,35062427820024499074736153),(1544,5192923329948036491539579221205157),(1545,140754200223957),(1546,66498779337639292866560134),(1547,869298093987987519),(1548,9261373529272213880982),(1549,968373436358566035),(1550,37783285731459404239716384),(1551,4353868500592792944672),(1552,1108003718786597023),(1553,118210453479583),(1554,1085491218207908000),(1555,1585320401255964704),(1556,287231409033736142290602426388),(1557,869298644079419559),(1558,9445872510600199241915),(1559,887303695062114436),(1560,73752592536779443454517405),(1561,8117540287063797440645),(1562,435807185773826451725500874887),(1563,1720439935150284831),(1564,968379483134885918),(1565,1711436585461653564),(1566,14020088509750529458235),(1567,14020088509750529450013),(1568,1711436585461653596),(1569,1720442135784071215),(1570,1085493417432424617),(1571,869298644079050780),(1572,139101174407316),(1573,139101174407332),(1574,1720441584417775675),(1575,134702322122836),(1576,1585320401322639391),(1577,4612231011163414446111),(1578,118210252152982),(1579,14094442973687169597534),(1580,107600485893723258083909700),(1581,1783487032539594798),(1582,5111771402567281864138860839272596),(1583,33853944789827131569438764),(1584,4649875535350175317282579530438710212998348806),(1585,1711471770639171676),(1586,999917878962176132),(1587,73752887684684622807072900),(1588,1121515068900688019),(1589,9445872508951535780027),(1590,1134993975838253151),(1591,222657614962764),(1592,77380587633869974691815598),(1593,37783211944483109401493536),(1594,37783211944482007742152735),(1595,217709812637772),(1596,35062427860559644097486873),(1597,1121517267924459668),(1598,12987070831177568526368),(1599,484616593549198387545046481057912625692740),(1600,132504104681649),(1601,9445602263833278390417),(1602,54708505568580830419976277),(1603,1032479775865302696979031826500),(1604,869294244891959444),(1605,9445818439364976574609),(1606,72845455265533976401526924),(1607,14020088509751603462235),(1608,13023923784178958221332),(1609,287231409033736142291944603668),(1610,76473782561661418051313829),(1611,467979118283264725948107030560),(1612,959366238379032733),(1613,130307430326404),(1614,7674638256168252850309),(1615,1107989973884592297),(1616,299617157098853710880593018912),(1617,1697910392141611040),(1618,139100368904345),(1619,309521886338974382107604000793),(1620,1121528813937426625),(1621,12986944724889839869981),(1622,9002857884217955819673),(1623,9187451443338951557268),(1624,292188911514711338583723286548),(1626,139104932864153),(1627,9335065929974743072916),(1628,9445872513900143747292),(1629,574468258824014910867908100249),(1630,136904298897601),(1631,102767107094160415769903134),(1632,13826056329),(1633,74357239914028590622204041),(1634,136904768659609),(1635,14056855885013754445856),(1636,9076770959651415163015),(1637,74356907701464393015509124),(1638,2535581006341135292622127065735221),(1639,292183169190877664491052728342),(1640,972895727280881800),(1641,563003283292282909),(1642,614085967227608346375146864673),(1643,37782510954692559136620573),(1644,1585320401322639377),(1645,7969808679346279424133),(1646,1139547611432943809),(1647,477902286077325449020279333019),(1648,309521886338974384306493497426),(1649,13577312604388730708016),(1650,74357166127052299810553990),(1651,74356907868128918732193926),(1652,99517815898244),(1653,1837521980522930254),(1654,972864940955279495),(1655,815235655193903236),(1656,287232618070236221363242401812),(1657,2454463750953809599534917858099229),(1658,7969961801733609947271),(1659,547205164254908449564951576598),(1660,547233272554991255436573016086),(1661,1098995419684708505),(1662,309520676712115436784521445398),(1663,633900564749446275208052015257),(1664,83022926913668),(1665,972865490711117959),(1666,20771581045703950444968154482511970326),(1668,73752887527039391577047172),(1669,1139534413736255647),(1670,68623788886532374791831742695810252844),(1671,1153027620096778400),(1672,959370086871089300),(1674,12986944724889504325663),(1675,1121494175495479449),(1676,9445818464103182475345),(1677,1139547611433148645),(1678,5903665252851260727429),(1679,52896666541324006669254792),(1680,1720443783441211454),(1681,9076770979996407218326),(1682,36876591366748432358686752),(1683,10330320810210796666897),(1684,1139547609352544449),(1685,1720437186371412047),(1687,6936876266711220201467943093215236),(1688,140754200461544),(1689,35062317171089103640510484),(1690,1693419988264583269),(1692,9445872506202488479932),(1693,2353026940507877405000005461770260),(1694,1031423832416821381),(1695,972895731307823239),(1696,1531279404817883156),(1697,292183169190877666690411528214),(1698,37783285731457754636484630),(1699,77378373745324965554774164),(1700,9003002018649834406021),(1701,9187469459386929922181),(1702,7969754636151019479173),(1703,9002898420463094104198),(1704,11275280489),(1705,12544222866020157857817),(1706,1031423831812767891),(1707,1139540463197888669),(1708,7969862721992052097172),(1709,77380587633871626241056925),(1710,9335178530960543547549),(1711,9445746381771073093791),(1712,9076770979996205965462),(1713,1121518367436087446),(1714,7969714099905612619911),(1715,609134207218058826352623337622),(1716,6235715653377287422097),(1717,604185167070210948325298184340),(1718,1121499673456427156),(1719,9076798002144061571207),(1721,8191327264457945718919),(1722,1121518367436087431),(1723,76473561187228334476247204),(1724,12544736293421719396372),(1725,8560081976655523029127),(1726,1139528917520195737),(1727,7121289985950399848601),(1728,12986944728738600050713),(1729,76472860125378542650794137),(1730,77380144848956864553558185),(1731,968373436022988947),(1732,9445872510601273245907),(1733,1153058409979510953),(1734,1121528813467664553),(1735,5192923331761572848961158962176204),(1736,12986944727638752878617),(1737,12544308443210312204308),(1738,8117436686676624883865),(1739,135251071516819),(1740,136904768790744),(1741,1693419988264484949),(1742,1153058410315030681),(1743,1008928926910234782),(1744,206716307046485),(1745,13826056359),(1746,14966907047),(1747,9335065929974743187652),(1748,959366238378950809),(1749,1008928925903593630),(1750,140754200207513),(1751,1031441424804290713),(1752,1139527816666587289),(1753,125906229428372),(1754,8301741982433502462088),(1755,75564874335441879278280851),(1756,125906229469332),(1757,75564874335441879278264467),(1758,707149264137109638),(1759,1121528813736091801),(1760,1031427681311695017),(1761,54708505568580830420017237),(1762,4612172460519766794272),(1763,76472380379406792505098386),(1764,1121513417351659677),(1765,37783285790007848797380640),(1766,711647912471830561),(1767,9335137998564367016093),(1768,1842018980395655174),(1769,126035128903314407644758076),(1770,12986944723789992796192),(1771,114852565098911131373051949),(1772,16107118697),(1773,999917878961578119),(1774,77380587633871626241040558),(1775,1585320401456848913),(1776,614085967227608350223638904980),(1777,9445872506202622533789),(1778,1860053722152312863),(1779,596759038729728526199278665860),(1780,309521886338924840860489351197),(1781,1031423832416788613),(1782,4612077878328575647766),(1783,6973648475517619445893),(1784,1107991623152033961),(1785,959366238378991749),(1786,8560104494653659848837),(1787,106114617516182),(1788,1098994319703179412),(1789,6641539518845151330325),(1791,846776246755074181),(1792,1153058408234393753),(1793,130306356584580),(1794,5192923328738667914020240177209492),(1795,102763306875732796166021140),(1796,1031430430090764457),(1797,6235720156976914792583),(1798,761196308224704647),(1799,1153058409375604889),(1800,1585320401323090000),(1801,1585329197751697495),(1802,77380587633871626576560285),(1803,1153058409375604949),(1804,61147003104704681136616215439278194764),(1805,9224227824150619873437),(1806,1121530463204860057),(1807,9445854480808191262873),(1808,1153060609539629209),(1809,7969754636150751002757),(1810,9445818463007429492910),(1811,6896269358449091032442938132439046),(1812,77681453772965764817666184),(1813,287233524580101964751369175048),(1814,287233524912174886024647409672),(1815,8264952076524132671509),(1816,1139547611433148585),(1817,9224480056518830080178),(1818,9335137994714465509540),(1819,1153058410181042345),(1820,67102393472023290447044755),(1821,99516071207061),(1822,761192459464155268),(1823,12618104424505516113942),(1824,9445872508950931742893),(1825,450414394603061324),(1826,1044928033289609351),(1827,954862087519248519),(1828,13134590744420476936269),(1829,126035128930346450903801933),(1830,7969961813278951940243),(1831,117110136447109),(1832,8301994206003069091976),(1833,299617157098853710880592625681),(1834,114852565098911131373150253),(1835,1720439936224288855),(1836,299617157098894243277373169693),(1837,131956697145449),(1838,14094852763865636397081),(1839,103367511418527590241263641),(1840,633901773896676373163666931885),(1841,1022438075987951764),(1842,1585320401457225760),(1843,9445818463007429492817),(1844,977398225181523992),(1845,222105711403052),(1846,8458074326306079228431164420317188),(1847,1044931881915850887),(1848,136904835407972),(1849,4612231011162609066013),(1851,7969952790685863182469),(1852,116561924366473),(1853,111225344837124888237309997),(1854,7748348669620493910163),(1855,74357129229057799958372487),(1856,74357129229057803716575366),(1857,14647097629632178044934),(1858,1098981675319533737),(1861,115465033909158333964238927),(1862,12618104419007622012935),(1863,626470202106061841240699994140),(1867,8412584591855373484132),(1868,57430876234641815261855886),(1869,126045569801002969929015381),(1870,68916889154720540321357977),(1871,222855504344233872805989597190),(1872,8855247886883912065045),(1873,104464746012807),(1874,9334867739701273673756),(1875,8412526029114077519893),(1876,8264902534729476866100),(1877,15385107030561583153172),(1879,881451091183207301929778053156),(1880,53199193144132843315757192),(1881,1107991623152009366),(1882,132503634845865),(1883,5940558740992907526172),(1884,13577312604388730724423),(1885,786473),(1888,123324527444640928094543934),(1889,125906699329705),(1890,5608476799326570840088),(1891,555404300591470665759737387512196990492695),(1892,1720439935150301243),(1893,58337607587426972902539412),(1894,12819202207),(1897,6678405983748827086872),(1898,6494015113553259978887),(1899,8376937259345317296042598409322533),(1900,1013398437112283152),(1901,378847435417769814812422496341),(1902,756671264831758421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696085,get4 s2696085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99618f826507b5 0x12f43e58bed10b1 0x2eec5de889b0a66 0xab41328365071e) (w 0x26fc028806b08ae 0x261c3fc815f09b6 0x21d40898e4b12ea 0x2f941d2886d10d6)) (q (w 0x1c245e480a50df2 0x97c37686c50946 0x99676e809b01b2 0xc0c05dce0d0175) (w 0xc7c119822f131a 0xedc1e88a1e8e33 0x99438c839115a6 0x99676e809b04be))) (q (q (w 0x2941aa85170fbd 0x99406580e901f2 0x36404d8edd04be 0x6ca04dc9131246) (w 0x1e82052c2010ac6 0x1a7c64f40d987de 0xcdc1928ad91d9a 0x97e181823312d2)) (q (w 0x28544458bcb0e19 0xc0c46586e1111a 0x256c52388dc84cb 0x255452388da86ab) (w 0x99613288b48a2f 0x68418f81731399 0x23c40fd82d315b2 0x23120b9cdb911b6)))) (q (q (q (w 0x1c3604d81a18696 0x18b438cc64b0e79 0xa4c3bf83ed1cd6 0x25e437684bd1caa) (w 0x392c3e5884f130e 0x22149c7090d8a 0x2cc46e88f304be 0x1e860d980088e7b)) (q (w 0x39400588dd11e6 0x5142b98e0d0e7a 0x151c2bd858d08b2 0x128c14984bf0a56) (w 0x160c76e89b310d6 0x1c3474d878b0b12 0x1bb404d86f910da 0x4ac0b942938d8a))) (q (q (w 0xfb46dc8ea911e2 0x1ed4262886f0a56 0x21b44d984a30526 0x15cc37686c50df2) (w 0x1c3476e858d0af6 0xf440958ea482e7 0x1fe4211805102be 0x1bb436286f910ea)) (q (w 0xa4e22c854d0862 0x101c2708033083d 0x21d43fc886b12ea 0x12f414986690067) (w 0x1bb436286f90946 0x16242c1858d0af6 0x145a1e8c1730e1a 0x1ce470c8e8f16a2))))) (q (q (q (q (w 0x138434e895b0822 0x1e2407280b50172 0xfb43e587bb0b9e 0x218c435897507d2) (w 0x3b742c4858310e6 0xf9c0b9870d028a 0x26cc1e884bf002e 0x128c37686f910da)) (q (w 0xb4c54040178d8a 0x2e2c47886e10402 0x44c05ccdb91d52 0x25d41f682cd09c2) (w 0x16342bd857310d6 0x5cc3868edd0b06 0x21b44d983d1097e 0x1b1425186ed0df2))) (q (q (w 0x23c200bc01701a2 0xfb46dc80b90256 0x3967668b068173 0x5cc00b80b90989) (w 0x1be443689b30946 0x15ec2b986ed0d8a 0x5e76e870d0b1a 0x3b0a05cc86f11b9)) (q (w 0x5ce4a7895b14fe 0x5cc1e8c3bf143d 0xacc134441f8256 0x18c505824d14fe) (w 0x23c400482351d86 0x3e4074841f11f2 0x32c26283ed083f 0x1be443689b30946)))) (q (q (q (w 0x3d405c86c50dda 0x163400b80b98196 0x318200bc70d1dba 0x47c1d4878f02de) (w 0x21b44f787091792 0x136c01c8987189a 0x1be443589750946 0x19a65f286ed0d8a)) (q (w 0x173c326865b0bc5 0x395c34e8ec1055a 0x1ee43f784250a32 0x1db425f82930846) (w 0x543c687910f2a 0x47c1f780df001a 0x21b44b989b30cc6 0x261c62688750ff2))) (q (q (w 0x2d433484db0072 0x25d4251862f17ca 0x1bb436286f910d6 0xa4e04d8017028a) (w 0x12fc347875f17e9 0xeac38780d9028e 0x21b44d9829304aa 0xe443a87f9130e)) (q (w 0x2f9405a866909b6 0x21ac4ba84a30c5e 0x51437686c50df2 0x1c2a0a3c09b002e) (w 0x47c242825513c6 0x734006801514e6 0x1a3c25e879502ca 0xa9c675850b1bc2)))))) (q (q (q (q (q (w 0x2d40a385a31956 0x25cc37b84d90976 0x21d441c898710da 0x2f9426d80390226) (w 0x18bc76e8145002e 0x1be443589750946 0x5637686c50136 0x128c38485330145)) (q (w 0x22051c6ed0d8a 0x8040af812900d2 0x2d46dc88f0816b 0x51408986630166) (w 0x46c0218bf4816b 0x2d408fc9ef0756 0x16d205ac0391d52 0x104405a85a319aa))) (q (q (w 0x131421a83ef07da 0x136425d80150f6a 0x261c43689b30dee 0x128c26d88751072) (w 0x1b1437c886b12ea 0x5c5f281130dda 0x2e200acedd0136 0x136c01c8987023e)) (q (w 0x10d45f2886b12ea 0x21b44d984a3098a 0x1ed436286ed0df2 0x345420f40b58196) (w 0xfb420880b51db6 0x26cc00a80cb098a 0x136c43a883910da 0x21ac4ba84a3002e)))) (q (q (q (w 0x1bb4362809b0df2 0x56489870d1dba 0x57c00bc12b11e5 0x1164218842300a2) (w 0x131406580e10002 0xcc4d989750ff2 0x1be4436886b10ea 0x5437686c50946)) (q (w 0x5142c1858d0af6 0x2d612c89548137 0x2e64918d0b12b5 0x1d2c45d82d7118d) (w 0x232c211805d0e9e 0x150c21887810b92 0x37ec000876303f6 0x3840718abb1c5e))) (q (q (w 0x218c26280db01a6 0xcc4d989750ff2 0x21b4435887510e6 0x1bb436284a30df2) (w 0x15cc00a830f0022 0x14ac2c1858d0af6 0x12ec37b84d90a1e 0x1b1425184b70136)) (q (w 0x11640af40018dda 0x52019c0cb01c2 0x342c45d405d867e 0xd14460409b9196) (w 0x3b34408827a823f 0xee43ab8a3c828f 0xe0c66f81c88527 0x23741c18cde854f))))) (q (q (q (q (w 0x248c16983b90392 0x4ac00a8547067e 0x17405c42d78402 0x23ca16bc57305ae) (w 0x390a16bc2d70b1a 0x392c3bf84118baa 0x21b4435869d12f2 0x2ef437c87b50626)) (q (w 0x1bb436284a30e12 0x8043d0441f802a 0x5c476681c8884b 0x158c5c58009188a) (w 0x383409583e7084a 0x29400444258402 0x804706842512be 0x38d412d80e4814b))) (q (q (w 0x238c46d88df188a 0x29603483e7014a 0x108405284870cb9 0xcc3fc82cd00a2) (w 0x21d406580d301c2 0x1bb436286f90f6a 0xfb40958145002a 0x107c2c6857b0ae6)) (q (w 0x160c2c4800105ae 0x247a019c58d11e6 0x37845308a0d067e 0x26cc5ff845911b2) (w 0x136425d86f910da 0x1bb436286f70946 0xcc477812b002a 0x43a052c57b0b1a)))) (q (q (q (w 0x269c1dc80691c72 0x142c48f89a91ab2 0x1bdc26c84bb00ba 0x4ac2b98015061e) (w 0x6342bd858d11de 0x16242c184350a9a 0x11646f0425b8af6 0x96c3da80cb01c2)) (q (w 0xcc477812b014a 0x5437b84d90976 0xce000858d0af6 0xfb416682ff0145) (w 0xee416982a68147 0x39b445988bb03f6 0x28c19f84e10226 0x160c2b986ed07de))) (q (q (w 0x2ffc4ba87091c96 0x29636284a31366 0x21aa12dc3450029 0x1b1437c886d014a) (w 0x199a052c0150dda 0xcc05242a78c96 0xd1445a40a58002 0x54019858d014a)) (q (w 0x54019857b023e 0xc4c208869c814b 0x2945de87b50efe 0x25e400085890b06) (w 0x21b443587091c96 0x5437686c50df2 0x26c45a40018946 0x15ec02e825b1182))))))) (q (q (q (q (q (q (w 0x240c00080330b1a 0x1d940b740018022 0x131425f80d301c6 0x392c29980a28067) (w 0x26fc22b80330e12 0x25d426d8039130e 0x128c36286ed1366 0x34c07187d28067)) (q (w 0x2ef42618dd71d92 0x26fc01c82ad0066 0x25e44ba898709b6 0x2f94436886b1366) (w 0x128c3848bc90df2 0x400a86ed0d8a 0x248c155895a8067 0x38419f809b91ba))) (q (q (w 0x1be443689b3098a 0x5437686c50946 0xcfc51440a38066 0x198c3b78ec711b2) (w 0x38407180391bc2 0x131426d80cb01a6 0x26cc4ba89871072 0x21b443588750226)) (q (w 0x136425d86f917ca 0x1bb436286f70946 0x28c0a28001002a 0xaac19f88ba8147) (w 0x131406d8abb1196 0x128c37c886d1366 0x5418786ed0d8a 0x3b1a052c0a30066)))) (q (q (q (w 0x38c01c86630ede 0x131426d80db01a6 0x26cc4ba89871072 0x2f94436886b10ea) (w 0x1bb436284a30df2 0x47a0b7c001002a 0x54051816f014a 0x18cc36e85ee8147)) (q (w 0x20aa052ccb90c26 0x10c1d18d2f0236 0x248c3a7809b0a6a 0x10d41f7862f12b6) (w 0x136c01c81130b46 0x25d402e84a30dda 0x2f94436886b1366 0x437686c50df2))) (q (q (w 0xaa2019c0a30066 0x198c4e980b31756 0xb3408d8113028a 0x248c4a3852d0a7a) (w 0x12ec1f7850b00ba 0xcc05186f709b2 0x21ac4ba84db0072 0x128c37686c50df2)) (q (w 0x2eda021c00117ca 0x113a02ec8dd0416 0x128c31789470a5a 0x26e21a83ef0dda) (w 0x47e17a874d07b9 0x1be443589750135 0xcc02186c50dda 0x1f32019c0010146))))) (q (q (q (q (w 0x6b43fd40438dda 0x197c06c8ec10d2a 0x34c25f83e90c5e 0x136c01c8dd1130e) (w 0x1b1426186ed12ea 0x136c01c87870946 0x1be45f2886b12ea 0x130c37683450002)) (q (w 0xcc25186c50086 0x60088903002a 0x343c5c782dd0705 0x2e4200ac20b0023) (w 0xce5ff854706f6 0x5c450a86a50ee1 0x1a448b800915b2 0xb4c0b1815f0a12))) (q (q (w 0x10e1068e0d0256 0x2c9c545826702d1 0x23dc47386f30a12 0x254a021c20d0086) (w 0xddc6dc8a550c46 0x142447089170a8e 0x4ac10081628137 0x5be181883e8147)) (q (w 0x1b6c5938a8b04ba 0x28c47b88e70de6 0x10c38b83c30136 0x1b6c0958a968087) (w 0x252c48788ef0de6 0x3b3464f40438086 0x1b6c191888b15b2 0x259a04dc3030de6)))) (q (q (q (w 0xc7c117898d1d9a 0x97c5e582d315b2 0x97e0fd891304b7 0x2322154c0cb0ae6) (w 0x2f2a155c8e101ae 0x1b6c5458a970466 0xaa455d82ab0de6 0x15ec2c6804311e6)) (q (w 0x128c00080cb0ae6 0x26c06b88d88553 0x252c48788ef1182 0x32c25180430552) (w 0x16342bd85730002 0x239c52388f88087 0xb5e4cb894c8553 0x97e154825f121e))) (q (q (w 0xaac5e5835f14fd 0x32c4c8832312c2 0x6bc5f042ff8606 0x3b3411989cf05fe) (w 0x2644181888b064a 0x32d448c42ff8196 0x9921afc9171576 0x23e44668cb501ae)) (q (w 0x32c1af82ff11ee 0x243c16b88ee85ff 0x1634021825f05fe 0x15cc06580010af6) (w 0x97e6a68a4a8087 0xb5e106850902c5 0xbfe2f98643005d 0x177a1afc00112b1)))))) (q (q (q (q (q (w 0x255434883a39716 0xcc41d28d210e7e 0x1bbc5238ad90492 0x1b6c19186f31b72) (w 0x32c54582250606 0x23cc3fa81ae87df 0x128c38b85e51646 0x44c1818a8b0466)) (q (w 0xf0c37986db04f2 0xe8e1d18954835f 0x1af4145842b1b1d 0xe8c13987470ba2) (w 0xc0c25d87070d22 0x2332145c6db0de6 0x35c3fa8009026a 0x95439f8265074a))) (q (q (w 0x13640d78a4b0516 0x2a2c11982251b72 0x25cc410889507de 0x9e4089896d1036) (w 0xf0c06586f30db6 0x14ec46c41af8dde 0x2532132ca550a8e 0x23ba145c8e31956)) (q (w 0x23021d1c8cd1956 0xf22208c8d901ae 0x29ac68a88df0cc2 0xe8c52584111956) (w 0xcc41d283bf0e82 0xa2c1398a7f0492 0x22541f781af04ca 0xb444b989791062)))) (q (q (q (w 0x208c40d89751042 0x8cc1b2811312da 0x1b6c545832304f2 0x32c181835f0de6) (w 0x244c37780430786 0x1af406380088087 0x30ac06641af8ba2 0xee450682ab160e)) (q (w 0x269449388f704b6 0xe3c47440cd8196 0xc0c36d83230136 0x9745d8816e84b7) (w 0x1bcc65a8b270a12 0x3aca0b7ca8b0db6 0x99648f88ef1796 0xa2e46680d71169))) (q (q (w 0x5bc1458bcb152d 0x222c119825b04ca 0x33437986db1516 0x32c2b9857b0b1a) (w 0x36ec0a140cd8606 0xcc4124824d04f6 0x208444a8d21074a 0x44c5258bcb12da)) (q (w 0x25a4350822f1d66 0xe3c50a831f131a 0x258418186ef09b2 0x2af4588416f9892) (w 0x864612895d1572 0x31244b08db912a6 0x333c0ea88f684cb 0x1e8a145c1130256))))) (q (q (q (q (w 0xc0c759881d045e 0x73464b898c8747 0x252c1458de10746 0x2384155854704ca) (w 0x31244b0870902de 0x128c26c84bb124e 0x5be06686ef0196 0xe9441088950e7d)) (q (w 0x44c198826592da 0x24a413c82490e12 0x1bbc523838f15b2 0x9e2145c3030646) (w 0xe8e181888b1d66 0xfbe54582331495 0xe944698c2b0661 0x1c2438f8d210a8e))) (q (q (w 0x234a20fc3650606 0x107c76280d7188e 0x20844bc889507de 0xe8c089896d1036) (w 0x1bcc36d83230516 0x32c18180cd02de 0x1d5400840cd8dde 0xa341bf416f8426)) (q (w 0x337220fc2ad06ff 0x33448944258a1a 0x10c66f88ad2819b 0x10e00080430199) (w 0xefc7668ad91d09 0x32ac29e8c90819b 0x1a44434444f8946 0xddc5a3445988b6)))) (q (q (q (w 0x292c40e44878e12 0x32b45458ad90466 0x1b6c379830301ea 0x128c2f288f2896f) (w 0x1d0428d845889c3 0x6c40da8255186e 0x1eb44b988950792 0x208c40d882105a2)) (q (w 0xaa44d1896d03ae 0x13844658955174e 0xa941248331074a 0x26c112836515b2) (w 0x36e45238a8b0646 0x1b6c379830309b2 0x50a04dc6ef096e 0xcc406682b31daa))) (q (q (w 0x1bcc1818ad90492 0xa9618e80cd8db6 0x23ca154c0ed09b2 0x44c25185e516f6) (w 0x192c3248436863b 0x30dc3a086910e1e 0x20844b9889504aa 0x1634463896d1036)) (q (w 0x232c46188b504e6 0x28404544378dde 0x109c2a687851012 0x146c157845b086a) (w 0x6c40da84c50e82 0x1eb44d988950296 0x208c40d88210f36 0x16340eb89a312da)))))))) (q (q (q (q (q (q (q (w 0x1432045c6ef0946 0x22c47940a18e8e 0xc43fa83a5086e 0x89418e8b7b0286) (w 0x3fc1548ba51d86 0x1364089809b01da 0xd7c25b818d0086 0x9345b483a28137)) (q (w 0x1bcc181809b066a 0xa9204dc35f0db6 0x2f1c12a42a581da 0x1af438388f30b1a) (w 0x36e437786f30ba2 0x50c06383030db6 0x29da063c11309b2 0x1d04007816b08b6))) (q (q (w 0x52c0d881b5098a 0x1e6c3d689b3112a 0x14d4411881b1042 0x22c4d1896d0a8a) (w 0xc4479858d03ae 0x3b342708437018e 0x44c37784a3074a 0x1b6c181888b1b72)) (q (w 0xd7c1f78a8b044a 0xd6c0d7400f8086 0x3c3fa83310492 0x36e454583230466) (w 0xd7c36d86f30606 0xcac6f78ecc801f 0x128c24388dc8117 0x92453f80c792b6)))) (q (q (q (w 0x1f8c5ae808b0662 0x3c05e8e3b0212 0xc0c02184d90976 0x3e04d835f0de6) (w 0x1312045c7511c6d 0x218435e416b81b2 0x42411785d10186 0x29fc3f18ba51d86)) (q (w 0x9341d18985018e 0x12ec007881d066a 0x1b6c37983030086 0x422007c09b06be) (w 0x26e05e8003025e 0x31e1918a7f1645 0x16344b68eab1035 0x44c5e588f70dde))) (q (q (w 0x3b0c4a989690946 0x3b2a0d7c001071e 0x8bc5ad41b18606 0x93419a832f170e) (w 0x6bc0d880ed0012 0x4493838f12d2 0x163414541af8606 0x96e36d86f304b6)) (q (w 0x25b440d89b31559 0x2409d88e90b1a 0xa2e37781130946 0x2d6c3fa8b7b0285) (w 0x3b0c11784d90516 0x3d426c82a5174a 0xcd2145c0ff01da 0x3b407f828b1686))))) (q (q (q (q (w 0x10c0d786f304b6 0x6c20d7c00f0606 0x9ec0048363018a 0x2d6c1988249049a) (w 0x2634350822f0466 0x221c6318a15063e 0x25842a38b4f1442 0x254a0d8c3031892)) (q (w 0x2b54761895d1622 0x221c4a589a518c6 0x2d3c4d18a210af6 0x1bbc4b087090a8e) (w 0x3e45ae8dc70352 0x44c05e809b0012 0x23840d884d90976 0x96e2518001124e))) (q (q (w 0xe345698b5b143d 0x23dc4c38b9c8517 0x2d3c1d283b9101a 0x128c34f899112ce) (w 0xd8c05f8008854b 0x287c197827b049a 0x8bc7598b5b0d52 0xa2c1528a871586)) (q (w 0x249c47081b104b6 0x6c618180010946 0x222c5698b5b193d 0x1b6c37983031ada) (w 0xa2e181843084b7 0x26c14587e30011 0x12ec491825b017a 0x24a212dc1b10de6)))) (q (q (q (w 0x128c1b28a7f1692 0x30c562827a854b 0x3b0c004822f0ba2 0x31c15287e3174a) (w 0x20745f086db11a6 0x6c43798335049a 0x8bc5d240c38606 0x96c061828b1d66)) (q (w 0x3c0d781b10de6 0x3e48980430606 0x3852021c1f51c19 0x9f44f640c38e8e) (w 0x6c66dc8516835f 0x33611a80cd1d85 0x6c407684d9129e 0x9345b4425b831a))) (q (q (w 0x6c412d82a5866a 0x1bcc181818d096e 0x1d1c7388be284b7 0x9240b942a992aa) (w 0x2c9c05e81091bea 0x12ec15486151b72 0x7a466742a98de6 0x236c4a2857b0a7a)) (q (w 0xc7636786810946 0x36e4380814f0a19 0x44c154831d0c2a 0x256437986bf09b2) (w 0x12ec00086cb0d9e 0x5ce40e8172863b 0x2564379825b063a 0x96e00086cb0d9e)))))) (q (q (q (q (q (w 0x2da42bd82650fe9 0x136408980cd128a 0xa940c681b101da 0x1bcc181818d0362) (w 0x21941548eb28363 0x18544db895502de 0x42d1899317c6 0x996379830304a6)) (q (w 0x2f40a781b11b8d 0x25544908e9719ba 0x24a20d8c6f30976 0x37d4145824914fe) (w 0x2f40a780cd0212 0x18546dc8ec30e02 0x1bcc26c84bb0362 0x1afc12d826502e6))) (q (q (w 0x1b2c36789590de6 0x33600086810d06 0x244a0a7c23115c5 0x2f9a007c00f019a) (w 0x3361c7896913fa 0x19ea0b9c1f119b1 0x29fc39582e10c9e 0x2ae424189c88363)) (q (w 0x9960308c3484b7 0x17c2152c74b1971 0x2eba154c6330c26 0x18f413d431d873a) (w 0x2fac571827a86b7 0x9c41588a7f1b82 0x83c1ed43ef84da 0x10de311871e8863)))) (q (q (q (w 0x38f222cc7510e05 0x48c478445b80d2 0x23c409481630012 0x3d456c831e896f) (w 0x145e28489c089c3 0x96e29e81e904b5 0x1b3c5cb8a191769 0x32ac4da8ab88a37)) (q (w 0x128c46f89250a7a 0x15164da8e128a6b 0x14f4709454d9572 0x158e46e894712ae) (w 0x17c22e7ca8d1c25 0x174618f8bef0e4e 0x34ea1f7c23507dd 0x310c15345d58d9e))) (q (q (w 0x17c40158e028bdf 0x1abc19286238bea 0xc144e6462f8d56 0x992321c323063e) (w 0x764667426585d6 0x19767358d0c8c9f 0x10ba313c6250c4d 0x12fa2b0c5530ac2)) (q (w 0x1a445904661972a 0x1b2c25f86611442 0x15f432746678c3e 0x11743f883ea8c9f) (w 0xffe1ff8a7a8cd3 0x4233dc5091b19 0x12340d840118426 0x8d43178aa68363))))) (q (q (q (q (w 0x116c1f7468f8c2a 0x15ba35ec84b0c26 0x2fac31147078a3e 0x1b6c347470d8f06) (w 0x1c9e1f686608d1f 0x2322395c0570f2d 0x44c2f24739867a 0x28c46f88f505ae)) (q (w 0x142425180cb01c2 0x59c0738e3c8e7b 0x8346a6812b0146 0x954755888e8ebf) (w 0x121c46f875f11ea 0x142436984a30e7a 0x14240518cbe8e7b 0xc5c75784bd04aa))) (q (q (w 0x261c25186d30196 0x220c42289c310fa 0x1b4c6c98373105e 0x20bc44189c30946) (w 0xa9a3afc00f06e6 0x1d7c39e42a78592 0x231a164c709001e 0x1cf60078751067a)) (q (w 0x13123afc70916cd 0x1d7c18b83111dae 0x20bc43e88831386 0xdcc36984a30e12) (w 0xb2439e8311801e 0xd7c4ad86ef0ea2 0xb5c6818a48862f 0x236c284820d1a9a)))) (q (q (q (w 0xc3c06580e11d4e 0x39c71e89988e7b 0x353447884b70256 0x3a7c26d44b7841a) (w 0x14cc4d98a6d098a 0x47444788910a86 0x17941e6858d0236 0x1bbc28484b704aa)) (q (w 0x128c24388db0e12 0x121c19e88c2890f 0x3c369873d06e6 0x1d7e19e800e896f) (w 0xd7c18b84b712a9 0x12de6cb8008862f 0x2784284875f1189 0x1e7a3b1c6d70c2a))) (q (q (w 0x1d8c18b476d9d9a 0x1a24559431786be 0x295454d896c8d13 0x251c3b1c53b0af6) (w 0x1dda3b8c6d306e6 0x295401c88830f0e 0x1b4c25183c5006e 0x251c1e2c53b06e6)) (q (w 0x1dc600786ef0ee2 0xf143b14777828a 0x1d8e18b8776878b 0x23023bbc7f310fd) (w 0xc5e3b183170ebe 0xcf41b986d30789 0xc5e18b86ef001e 0x113a157c2af13d9))))))) (q (q (q (q (q (q (w 0x256a1e2c6d301c2 0x25dc4b64317862e 0x1d9467586e907d6 0x14e406980e31ba2) (w 0x1ba60fa894287d7 0x24222806914f9 0x1ae418585f50be2 0x1d5449145f19c8a)) (q (w 0x1d8e18b835f128e 0x17523c0c64913d9 0xc5c49147838c3e 0x1e2630a8bac8f0b) (w 0x1db23c5c37b16e9 0x305a3c6c3b915fe 0x1c7c4b5878f86ca 0x20844bc88950f23))) (q (q (w 0x25b417a81cd1036 0x1c242bd8759199e 0x168c36984a30dde 0x1e564b0853b124e) (w 0x1e52333c3ed0ccd 0x418b800f0226 0x221c3c847958ec6 0x130c4068a21130e)) (q (w 0x136425d8de10196 0x23823c8c7090946 0x1e440e6820b19ae 0x1b4c3ac857b05ea) (w 0x23244b0853b0b46 0xc5c4938763001e 0xf6a3c8c7950002 0x31f41d28365039a)))) (q (q (q (w 0x15ec4b582f50e3e 0x249c2d187590e12 0x26cc419880d130e 0x36c2618a21110e) (w 0x1b4c25189610a76 0x418b800f0f22 0x18b23c8c6ef0ec6 0x6ac4c5462d909a)) (q (w 0x1d4c4ab479598ea 0x15ec2418cfc8f2f 0x253a3d1c1130f43 0x128c3338e710be2) (w 0xba41ed82970a76 0x7fc579879f0666 0xa5e37987530772 0x3a343ca83130cbd))) (q (q (w 0x23cc26b84bf14ce 0x20cc41889b312ea 0x1b4c25184830b5a 0x196c56543138a76) (w 0x14ec2518709093e 0x26cc4c388330b5a 0xc4a26bc4c3101a 0x1e443c2800f052e)) (q (w 0x1e842bd88c50ec6 0x1e443c287970f46 0x128c26b42978ec6 0xa5c4ad43138a76) (w 0x237c089878c852f 0x15ec52989a30602 0x130c510888711ea 0x1b4c25180db0a76))))) (q (q (q (q (w 0xc4e2bd83128603 0x12260f684890b6d 0x20cc6c883130601 0x128c29d84c31366) (w 0x256c180c0db0da6 0x1e443c28753052e 0xa5e3b18317001e 0x2a9429e81e3155d)) (q (w 0xa5e3778296862f 0x16b226bc4851395 0x34622f8c4c3136a 0x127c38d85ad0c8e) (w 0x248a32fc7090af6 0x1e160078763867a 0xd7c6c68509118a 0x185436b8d308f1b))) (q (q (w 0xb2418888c68f23 0x230c39e84868593 0x3c36983730592 0x1e443c686ef1246) (w 0x1e0a164c29706be 0xc46738895707da 0x248c3af82c912b5 0xb243b889228593)) (q (w 0x18543e742c98f0a 0xb26164895a890f 0x3842a386850cc1 0x23741b283ed0c3e) (w 0x19ec0b78d0f12ae 0x1b4c4a388c50432 0x1a1426346618946 0x3a263c54706f6)))) (q (q (q (w 0xd7c16482970cc2 0x199e29d86668cc3 0x255c32fc2f50cbd 0x31fc30e8e668cf7) (w 0x3c369867a8e7b 0x20344c382c9052e 0x288444389b31066 0x1984333853b1572)) (q (w 0x10ec39e46618946 0x1df42a3837b0066 0x204c42387f7102e 0x10ee36983ed098a) (w 0x10ec0b7c16f11b9 0xbd406d84a30e12 0x136430b87030a1a 0x5ba21dc1450976))) (q (q (w 0xc4430f86910066 0x1b4c251894712ae 0xb24330843b01b6 0xc461af800f052e) (w 0x1434251878b02dd 0x51425d84d90e06 0xd7c16482970622 0x1952188c00f0cc2)) (q (w 0x19dc33f8819091a 0xb2414b865e8877 0x26cc419880d130e 0x14ec2618a21110e) (w 0x128c33080db0622 0xc02246c00f0da6 0xd7c16483c30dde 0x123400786610622)))))) (q (q (q (q (q (w 0xa5c3c8894e8593 0xa5e4ad82c906be 0x952164c9ab156d 0x9a212ac5df0d22) (w 0x1ac072823105d6 0xc46431866a8603 0x249c3a7857b1295 0x23dc1798760891b)) (q (w 0x7340f681d9115e 0x25d44188aa90bbf 0xe5c377895d12da 0x238419e89270e9a) (w 0xc6a18bc4a3062e 0x19563698a1b0d32 0xfac21180350835 0xfb455c848507d7))) (q (q (w 0xc5401b465f8946 0xa9435882a88cc3 0x1e6c69346678dba 0x36c377896d1046) (w 0x14f426b466b822e 0x7e445788e1154a 0x2fe40e684a30406 0x2d6c1ee44d78af6)) (q (w 0xb2233dc2f50c72 0x19ec27142c98dde 0x268c164852b12ba 0xe5c10788af0dde) (w 0xb262bd8bf9039a 0xb24470853d1a65 0x15ec26b88f7022e 0x2302164c0db0da6)))) (q (q (q (w 0x1d1c4a344d7867a 0x15ec39ec35f052e 0x35a432f88aa8ebf 0x32c39e800f0256) (w 0x207c3fb881b1366 0x1bbc462875f12da 0x1dc60f88ab68cbf 0x1e0e0958d691155)) (q (w 0x18543c2c50d13c1 0x12ec32f87831d4e 0x1b54007830f09b2 0x32c14b835f0e8e) (w 0xdc4ab877111e6 0xa5c1af8745062a 0x25d4418800f0e7a 0x197e377875f12da))) (q (q (w 0xfaa3c5c4070835 0x24942418e13097a 0x25d43fb88310cbe 0x1d143a4896d103e) (w 0x1d7c39e829706be 0x1dc21f5c00f0dde 0x136c4ba87831062 0x128c0d487870072)) (q (w 0x197e47980cb0dde 0x1d144ab8661118a 0x1d7c39e829706be 0x1d2449183eb001e) (w 0x255a1f5c29706be 0xa5c1af87878e8a 0x1d0423b82ae8f1b 0x202461b836f036a))))) (q (q (q (q (w 0x1bbc0ef80370756 0x247388e6e836b 0x1ba407383ed05d6 0x1e0c3b688dd1156) (w 0x6d4462801711e6 0x14f41af878d0ee2 0x1cf44d1852d0a72 0x25d441888230f5a)) (q (w 0x26cc2628821112a 0x1bbc3af896d1036 0xfac00786d30946 0xa5c1af87491246) (w 0xa0c1668a74836b 0x1440f880b314e6 0x10c0af88ab0012 0x3c36984a31ad2))) (q (q (w 0x1ba40fa875f0e7a 0x39bc1478e448167 0x2403181670df6 0x1ba424180b301ce) (w 0x1cf43b688dd03ea 0x3c39e83c506be 0xfd431882a68167 0x120423b876f0f86)) (q (w 0x20c442e84c50b6a 0xd9c29c8d0d101a 0x46c1418c2906de 0x77c01b83ab023a) (w 0x1c5c00786d30946 0x1bbc3af873d052e 0x231405988f2855f 0xd7c3a28957055e)))) (q (q (q (w 0x6d408983eb052e 0xa5c1af87491246 0x26cc22e816a8167 0x120c2da88331062) (w 0x5ae36984a30506 0x2ce007833d0165 0xa5c0dac7491245 0x251a059c35f0166)) (q (w 0xa5c1af8283996a 0x3c06d88c50af6 0xfae14188c4855f 0x3c06d835f052e) (w 0x11de3ce8d3087eb 0x2cc14b835f0daa 0x1fdc3c58e268903 0x128c40d881f1366))) (q (q (w 0x198432f463187da 0xfb4334863112da 0x3c06d8791129e 0x120c1af80b3055e) (w 0x2314377848107ea 0xfaa157c00f01b6 0x3c14b835f067a 0x1f2c13e865c852f)) (q (w 0x23cc29c852d0eda 0x25b468a8e130226 0x20344d986311066 0x253c1f684c50cd2) (w 0xd7c00786d30f22 0x120c2bd82af0166 0x128c3778481052e 0x199441b85b4852f))))))))) (q (q (q (q (q (q (q (q (w 0xfd628689f2855f 0x120c46e81cd1615 0x248c23b801517f2 0x136425d83f50daa) (w 0x2cc1f585a30daa 0xfb43954477801e 0x23cc73888ab022e 0x2e40b78d3117fa)) (q (w 0xfd438b84a31246 0x12ec26c86d5028a 0x3c05984770da6 0x2e61598a108167) (w 0x1aa446e83970185 0x1432061c6d50a2e 0x1bcc66e84bb0486 0x90c460416f89b2))) (q (q (w 0x5be0b788b687eb 0x26cc67588331c25 0x299c2038e271ba2 0x128c24186690c62) (w 0x164716440787da 0x2f0c29588ad090a 0x237c1cb820b1c0a 0x1b4c2e9805d080e)) (q (w 0xb32203c0e10196 0x1640ee8e2b183e 0x120c29588a90b9e 0x23c412c8e051786) (w 0xe9406586ef0946 0x9661cb83df0772 0x378c2fb83e71c55 0x22ac31e852b00b2)))) (q (q (q (w 0x2f0c5ad8a110906 0xecc50b825912ae 0x82c1ef82b300ba 0x101c46e8397149a) (w 0x38406986d50da6 0x240c25180b302de 0x38406189470166 0x2fca02cc0b302de)) (q (w 0x1ad462b40c3890a 0x18741b2872f04b3 0x1b5411386d10caa 0x20344c388170efa) (w 0xfb42628813108e 0x137c48181130da6 0xfb4262880d12ea 0x15ec37786d30946))) (q (q (w 0x128c2a284c2844f 0x224c30e8310859b 0xb342958a9f09c6 0x82c16289570906) (w 0x237402e8397149a 0x17636a857b0dde 0x255c188c611129d 0x89c02e853d059a)) (q (w 0xa0c36a8d310da6 0x248c059816f00b2 0x33742e0850c80b3 0xe441938439131a) (w 0x128c2a6405d9172 0x23441058e0482df 0x24540b7852b0a7a 0x35b20b7c90f1222))))) (q (q (q (q (w 0x5bc21c831f1822 0xfb428d416f8daa 0x128c0b783111226 0x5be28b86d50dfa) (w 0xc7c6b685e90f25 0x1bf40b789130daa 0xe44489416f8daa 0x174379816f044f)) (q (w 0x244a02ec4d90976 0xc1459f416f9812 0x244c401827b0e2a 0xf7c1f282b302de) (w 0x56411386d50dfa 0x17446286f319ba 0x16649180590166 0x2435c86b715f9))) (q (q (w 0x38429e82cc80bb 0x6d402c416f8da6 0x6d61a0890280b3 0x2f0c1f1838505dd) (w 0x1092141c3b90406 0x2cc26c84bb1376 0x1663798059028a 0x2ce198877b1001)) (q (w 0x175202cc0591245 0x17ec570431187da 0x266a02cc92300b2 0xece39783dd0c72) (w 0x6d2203c6d51329 0x1bcc02c41b584a6 0x109632589ec80b3 0x256223bc05906bd)))) (q (q (q (w 0xb741ee448180b2 0x23fc30189448a2f 0x15161a189028a37 0x9ba2a6c6dd1aed) (w 0x118c24c45c193b2 0x19dc10c8215087e 0x18cc4f283e50cfe 0x3764462894f05ea)) (q (w 0x173e3008d510bf6 0x17041f18151065d 0x18cc33b82bb057e 0x23144a782f517f6) (w 0x35442e783851bb2 0x120423b85fb0c02 0xe1641985ac8577 0xaec2e0c74d1bb1))) (q (q (w 0xb5215dc4770902 0x16415d82d5828a 0x173e4328b5a88ef 0x19aa2eac03d00d9) (w 0x7344d288af0b1a 0xb244a58bf917fa 0x16448b8477120a 0xd1448942c98576)) (q (w 0xb2615d82c908ef 0x46408a85df02d5 0xe5c16a8905062e 0x252c06d816f11c2) (w 0x16448b848d12ba 0xb243a7874d0576 0x4566ec800080b3 0x166164874d00b2)))))) (q (q (q (q (q (w 0x1c3208ccc6b1901 0x35444a7816b846a 0x18041c886e10976 0x16424080010bf6) (w 0x5be1a380599246 0x9ea15dc2e71699 0xcec02c42c99c36 0x59a16ac9031226)) (q (w 0x192c3c042e78256 0xd6e38a835a862f 0x1cd431e8ecd0591 0x120652581668593) (w 0xe2c398835b09c5 0xe861ab83a086b7 0xe2c13d863f09c5 0x177e293818a891b))) (q (q (w 0x9fa013c027185d 0xc0c6f5427f8de2 0x18c627b8ade8bef 0x392231ec18d1d6d) (w 0x13ec518463f8bfe 0x197637589be8cab 0xaa232fc6c10efd 0x1b346eb42a98dba)) (q (w 0x19a62548e5e8ccb 0x1ff2335c6d919fd 0x1bd458246b789f2 0x1c363668b168da3) (w 0xd6a395c6c91d5d 0x77c404435b8dba 0x1d7e3658dd28e7b 0xca3b8c0071635)))) (q (q (q (w 0x7fc14e40338d9a 0x18be34f862e853b 0x101a33dc74d0cf5 0x1b940b544078c22) (w 0x1dee3768a4e82d7 0x277a3bfc6cf1435 0x1d2c0d84781873a 0xb2636e82c88363)) (q (w 0x326a2c5c6c30b15 0x13542f68c150006 0xc8c35a87350d76 0x40c18f86e10ad2) (w 0x352c20045ed873a 0x133422287030bce 0x156c39685030d5a 0x1d1c36a8b550d52))) (q (q (w 0x9960fb82648bcf 0x7ca3b8c42d0ee1 0x81c56a41f383fe 0x6ce07381b28f07) (w 0x193a066c1f90199 0xe2c164464f822e 0x162e2fe858a8593 0x101a3c5c3ed166d)) (q (w 0x113a203cd1b0d56 0x251c4a788dd0d9e 0x1e9c286878d994a 0x12ec203805909b2) (w 0x14d629a89488f27 0x345c7668a7f14f1 0xa6c3974795965a 0x14d629a89508e5f))))) (q (q (q (q (w 0x1a4438786210621 0x261c3a0873f0c96 0x14d2188c78b101a 0x1dfc1888225063a) (w 0x1cfc20286910e22 0x20344ba898709b6 0x1bbc1e184a30f16 0x44c5f0431180b2)) (q (w 0x1e2c406897509be 0xc441d286ef0946 0xfac2bd894f07da 0x1e4c0b7860b118a) (w 0x219c22743119376 0x32942b188dd1062 0x113e02c86ef07d6 0x163447783030f29))) (q (q (w 0x23ca29ac6d50af6 0xe941d58303165a 0xc444628535089e 0x1640b789bb0f26) (w 0x9ea0b7c2d51206 0xb243588715029e 0x113e3a38d308623 0x5143c245358daa)) (q (w 0x14d436a84d90976 0x158e2fd82968a6b 0x34c229ac0590a6a 0x158c36a85ff0f0e) (w 0x9d4188460b80b2 0x101c4ab43118eda 0xc4447944078976 0x25b468a81130623)))) (q (q (q (w 0x20344d989751066 0x5c188470f80b2 0x2b9c4ba88311a2a 0x14ac38784c50826) (w 0x120c1e282cd11ba 0x1642b184a30af6 0x244c1f586d30dde 0x1f9c286894f080e)) (q (w 0x14d430584d90ac6 0x1b5422780590976 0x16414b80590ac6 0x56c05042cd82de) (w 0x1a3c31785d10e02 0x28636a83ef046a 0x253c02c860b052d 0x158c25d84d90142))) (q (q (w 0x25640b782cd00b2 0x5be1a388c882b7 0x93e766824f028d 0x233a0e4c1750391) (w 0x291c02c80d7068e 0x14f466742cd8196 0xb3445986ef0af6 0xb360658a470946)) (q (w 0xb340f481ef1165 0x291c13c81130822 0xf0c36a80cb0de6 0xb360ad82d500b2) (w 0x25d44188cab06a9 0x128c38b86ef09be 0x1641e182790226 0x136440a86d50de6))))))) (q (q (q (q (q (q (w 0x1641e182790256 0xc4606586d50de6 0x16341d587ab1289 0x23bc37781d30bee) (w 0x4ac18888d90012 0x9e40898125025e 0x16416a83c3194a 0x1bcc36a815b0196)) (q (w 0x5bc48242cd859a 0xb1c1e4416f80b2 0x198c3b583ab186e 0x333c16889870072) (w 0xd9441e883115da 0x34465581e90a7a 0xc0c470832301be 0x56c06584a3194a))) (q (q (w 0x1b840a280590af6 0x252c377816f05aa 0x253a0b7c2cd120a 0x128c2d888330e46) (w 0x1b841c48b7c858f 0xb5607088dc859b 0x26ec0b743559226 0x244c06d88c482df)) (q (w 0x158c3f443c582b6 0x53a1e4c16f00b2 0x10c3b686e900ba 0x32c1aa88f3002e) (w 0x1760b783c502b6 0x253c02e8661128d 0x56c02c89570bfe 0xa5c2fd83c90e8a)))) (q (q (q (w 0x176489805902de 0x1743a385631c1d 0x1760b783c500b2 0x16414b85fb0fcd) (w 0x5bc26c84bb0a1a 0x17fc1888948829f 0x253c3f48745052e 0x2840a7805902b6)) (q (w 0x5bc02e84bb09b2 0x7a429e82c680bb 0x172050c57b11ba 0x113c02c816f0ac6) (w 0x5bc02c85630daa 0x53e53f864280bb 0x23c202ec05d12b1 0x24020adc8e50c06))) (q (q (w 0x1ae4199416f8c1a 0x44402c42978d56 0xcfc02c42c780ba 0x53a188c91300ba) (w 0x1e34462414f8dc2 0xd5602e80590696 0xd540658a470141 0x1664a3831100b2)) (q (w 0xac08480bd1039 0x3b0c6dc839d14fe 0x8d41548e350d56 0xb1c25d80590d7a) (w 0x30b413d40598622 0x253a050c6e114fe 0x17400083558c02 0x1edc0d8842e878b))))) (q (q (q (q (w 0xaa42a8855f0d62 0x1d2c1e282350cce 0x454163831100b2 0x12c4509405980ba) (w 0xa4267405d81de 0x6c622b8b0e822b 0xaa603c8101034d 0x70e0ba81c316f1)) (q (w 0x2ba163c0950395 0xc4604a81cb08c2 0x2e61ef80b907c9 0xf162aa8565085d) (w 0x247a159c2b304f5 0xcfc48d43c9867a 0x1e40fd81c287d7 0x12a431f87fe8387))) (q (q (w 0x10020fdc4df0956 0x18402743ef887a 0x3be0778008809f 0x316a1fbc3f7085d) (w 0x13744e284ab08ae 0xab44b844078dde 0x1bbc20389c509be 0x10463778a3e880f)) (q (w 0x101e4ba8987080d 0x104e2c184a909bd 0x4763b2811d0955 0x29a227c08d0151) (w 0x1244217408f811e 0x156c2e68a89100a 0x1c0a262c74b0a0a 0x12bc26644df8cd6)))) (q (q (q (w 0x2eda29ac6df0aaa 0x1aec198455583fe 0x1214455455f8d5a 0x71453281ca8ac7) (w 0xc82188c0930622 0x266c35a85d1845e 0xe4417a89fb0766 0x180e02b88ae8767)) (q (w 0x27ca305c63b085d 0x15a46ad463f8a0e 0x1c4c1fb46618dbe 0x137a052ccb9014a) (w 0x86426244df8a0e 0x1aec6f98400898b 0x14144d080fd196e 0x17c04746638ab6))) (q (q (w 0x141410c8a88811f 0x19ae05e81068ccf 0xe442e886411a71 0x1b7c2ad88410d6a) (w 0xb8c04780088d1f 0x35245fd802701d6 0x1cc4730866109a2 0x10bc38984af0a6a)) (q (w 0x199c2e684410936 0x156c36f85050432 0x23142628922804f 0x182c6c48da6811f) (w 0xfde2ad86df07ee 0x2eda262c2e517f5 0x78c4624535842a 0xd3445d460b91ba)))))) (q (q (q (q (q (w 0x199e0f188cc8cc3 0xe7a358c545044d 0xe7e1ee85b1074a 0x300a14ac2950c81) (w 0x1ac449146e98256 0x23146d889128d63 0x1c3e2a28903069a 0xd344848cfb1175)) (q (w 0x1ac438788fb0a8a 0x1352358c1110dbe 0x69c6ae86b3088e 0x1b7c07b820b0542) (w 0x472223c3970ad2 0x236a08dc4ab0236 0x193208ec921088e 0x1a4c4b8873b055a))) (q (q (w 0x1c3e5fd83da8c9b 0x2fe215ec2bd17f5 0xc443874723839a 0xee4387c2f300d6) (w 0x292c0b2473b8256 0x1d2e0958d688e8f 0x220fdc40503f5 0x10c09589431602)) (q (w 0x10e47488d301ee 0x1d9644d874b1199 0x13e02783a51411 0x1c8a3b6c74d1b09) (w 0x36bc48447238e9a 0x1e165ad83da8eff 0x77445582f300fa 0x7cc4794787839a)))) (q (q (q (w 0x3ec0758b4283e7 0x233444d87650602 0x1b0c0bf89208603 0x14d42b1478d9712) (w 0x6420c84da8ac7 0x8ac06e80750c9a 0x214408d80b107e2 0x1ffc035821505e6)) (q (w 0x254448a88ad0f7e 0x25d42d1817f0ac6 0x1214238846f130e 0x21ac43685311246) (w 0x168c358878d0df2 0x111c46f40198dda 0x1cea03ac9230ac6 0x158c45688f5042a))) (q (q (w 0x248c24285a309b2 0x16c473280750032 0x2b4443a88390b6a 0x168c376878d0df2) (w 0xfc412a40198d62 0x8943ff811b129e 0x376361894e80eb 0x1be203ac6ed00ea)) (q (w 0x25cc43680dd81ba 0x244c1818da900ea 0xcfc3768975130e 0x16d42388e650032) (w 0x1d443580dc80eb 0x17b446d40758dda 0x21ac37c8b890d86 0x1d429885191bca))))) (q (q (q (q (w 0x1d62d880190dda 0x9d412480e511e5 0x1d448980fd029e 0x6600c833f0d62) (w 0x6441a8a2f01b9 0x1c8c49140198dda 0x237203ac0190d62 0x3960ea80dd888e)) (q (w 0x120c2b481fb1809 0x57c0898a4b0016 0x234c45080f700d6 0x1d408e80e5124a) (w 0x73436f81d503ba 0x25d443689730032 0x1ac43c686f910d6 0x22aa072c6ed0b46))) (q (q (w 0x13641dc812b0e1e 0x73408ec8f30b46 0x640f380e50d62 0x9340278a0a829f) (w 0x35a407d80eb0012 0x13e47488a10256 0x25d400c81e7029e 0x1e3437c886b130e)) (q (w 0x39437685a30d62 0x53c06e8042829f 0x73435880e500ea 0x1d2c44f40758032) (w 0x1d9406ec5ed11ce 0x7a40f8833f13ae 0x16400c807503be 0xf1405240198d62)))) (q (q (q (w 0xbd43b6867708c6 0x248c31986130e9a 0x244a03ac0190d62 0x5fc4ab8ad10d8e) (w 0x39635885a30dda 0x249456886c70efd 0x1ac4376807501ca 0x1af448940758032)) (q (w 0x53e19f891281cb 0x6435880751b5e 0xe5c3c381a680eb 0x23742b480f71246) (w 0x73435881df03aa 0x79c02741fb80ea 0x261c4ba81cd0086 0x7340f3811c8087))) (q (q (w 0x3dc1cb81f2809f 0x21ac021804f11ba 0x1ac437686c70df2 0x244a021c1fb00ea) (w 0x6435880431b5e 0x275c06e83008087 0x10c0f481f1067e 0x16400c807503f6)) (q (w 0xeca00cc57b0d62 0x6446240438e9a 0x13e36186f88033 0x1d648983450031) (w 0x3761c885cf023d 0x255a08ec2351895 0x1d4358892301ba 0x253c3618ad0823f)))))))) (q (q (q (q (q (q (w 0x1bb449183911d86 0xd2c3588075023e 0x27e208fc57b0032 0x285457288cd141a) (w 0x76403a87c90bda 0x6408f81ef03c6 0x104200cc6b10dbe 0x20c403ac975130e)) (q (w 0xd5400c411f874a 0x2942b2849883e7 0x1db429a867708c6 0x248c31982f50e9a) (w 0x17ec35885a303e6 0xd145cf40a58032 0x1ac449188c501ba 0x10ba0fdc0a50032))) (q (q (w 0x19dc402844108c6 0x18cc17a874d0eda 0x17ec37b85111246 0x168c26c80a503f6) (w 0x2960a780190d62 0x29fc75a824904d5 0x29411a8ec30712 0x642fd86b103e6)) (q (w 0x2fe05f8106814b 0x660528dd90031 0x327a052c9bb128e 0x1aec3568bfb0796) (w 0x23c3a78026829f 0x231400c89471246 0xfe46654027867e 0x127465b86ad0d76)))) (q (q (q (w 0x244c07e89a10cc6 0x14142ad80a5004e 0x23e00c8947118a 0x8d44d086bb1b51) (w 0x231404780271226 0x644a3855b014a 0x17444ec8b58804f 0xe4450086b50e2a)) (q (w 0x1b7c3a783451226 0x644a3855b014a 0xd2c4914019804e 0x660138019011f) (w 0x9e3a2874d124d 0x2960f481f11135 0x7ce2ff83ed190d 0x138416f8b1904d1))) (q (q (w 0x1ac10480790466 0x1bd42808a0483f7 0xc066d1832e84ab 0x203a1d9c4e5146d) (w 0x187c6e243f1820a 0x10461bd8ab287f3 0x13bc278859d0819 0x11063508bc48833)) (q (w 0x3141ac81950305 0x201424d4447836e 0x1c0a231c42b085a 0x10ac216849b0cde) (w 0x1c4c2a886d50e5a 0x8142e389590933 0x246a26dc5510b92 0x16400c88bd0696))))) (q (q (q (q (w 0x24741a588be89cb 0x368c161827a8a33 0x19b428c842d09da 0x6ec0dc849b0ce6) (w 0x10ac2168181036e 0x81c10084db09ca 0xa7c2e385c9040a 0x1c4c2a8872d0e62)) (q (w 0x60451d85188303 0x81c10084db09ca 0x14620c0c5510b92 0x1a9429481b709de) (w 0x136c27281810d3e 0x172438982070402 0xd1448641818aa2 0x13b4003840c836f))) (q (q (w 0x6e61ac84470306 0x6ee398869f1629 0x12cc51d81b98372 0x17241068181040b) (w 0x136e2a88713085a 0x924135897318b1 0x1bac6cd811110da 0x1cb430e86730cde)) (q (w 0x243472086e10142 0x24ec30083ed067e 0x126c15284db123a 0x10ac2168d83042e) (w 0x15442e485c70e26 0x6ea26dc6c500b2 0x10b42598a3b032a 0x6562a887130b92)))) (q (q (q (w 0x6540ddc0590a31 0x136c0c085c9043a 0x8762a885c7092a 0x6042168205117d) (w 0x874109871300b2 0x139626d85510b92 0x604389842d0409 0x6dc2a885c90426)) (q (w 0x1c4c10e8a0309ca 0x6ea10ec0590aa2 0x126c10d8211040a 0x10ac21684db043a) (w 0x15442e485c70e26 0x10b40dc41bb8302 0x6042a885c90e26 0x6560ca8a3b0966))) (q (q (w 0x26ea0dcc4950931 0xa7c0dc86410f22 0x250436a87310e5a 0x171c389842b032a) (w 0x6e60dd80590aa2 0x172410b84631261 0x6ee0dc85510b8e 0x32c48d84391215)) (q (w 0x1e6c0a5834b068a 0x215c4e386f910ee 0xa9408b80570dda 0x23ac45e88a31256) (w 0x10ac21684630936 0x2472102c5510e26 0x64a10bc91b0032 0x2f6c48685290712)))))) (w 0x15443898019095e 0x43b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(7,761165517469425716),(8,1153045212618367133),(10,1153027618821611673),(11,10268893214),(12,139102516093015),(19,1157564208629350464),(25,37783433354946641343717405),(27,436884902009806879),(33,76473561187206890777813151),(35,13826056335),(36,972869339471618183),(38,67103352950441691359535254),(39,1693419988264484965),(44,16979255381),(46,1139529467276009619),(56,92369178460297),(57,131956429430928),(58,1860038328989499414),(59,14315015698960621871108),(68,72846488539933675269521582),(69,1121530463808921769),(71,12885893145),(77,954848893044170887),(78,549707643026093256057979797638),(80,9445872497403442348204),(81,1013428674085724308),(82,702640713217089569),(85,9076798002144061571225),(89,77380329122719726585659560),(90,8412435941729172750400),(91,10201079861),(92,77380587606836832525320352),(93,4989950661157020495085797463195780),(95,6641530513299661299844),(97,12101532540045590077457),(99,604172774658078561908974387348),(102,7121258456903845126292),(103,1134986279256858705),(108,3320796782121629925382),(110,1139543209829376169),(114,9335137994712653439028),(119,959353042293014660),(133,954862087519273109),(136,11275280449),(138,8117540287062857785477),(140,77380587593330981445533873),(141,119998505701174801837842436),(142,1139536612759609513),(143,1589875678131183638),(144,131951059804241),(148,6235720160275651002503),(155,7932901679850289528979),(163,67101803230256677629698198),(167,9335002866933965332641),(173,8412471989218493407262),(176,4990007617582793573196550827589780),(181,8560320691076750287017),(183,125355600846953),(185,1585320401322909713),(188,9224371956933029240979),(191,8265100717857529208985),(192,77380587521269540861968543),(199,1121515609998917656),(201,837758051981418645),(202,77380587521269540861968599),(203,435803256654214220941869826184),(208,10201538625),(209,66497856896837421320347788),(215,6382978816356022435886),(216,33551012250551835888664620),(217,67103500276667713489936531),(218,3557105689),(219,963869284424663065),(220,77380587521269540861968469),(221,77380587521269540861968537),(225,557121078272726585324201902213),(228,67103463518288104782012566),(249,15385147569556373119061),(253,6678482549341814923397),(258,23386847547852583041845966678658791687338009985056),(267,9335016377178527531072),(270,2821350558634871937610782949338102361108717620),(275,139101174472756),(278,59156568563266547544185103954687098884),(289,1843241),(291,954848893111279751),(293,711654512695975969),(295,67101729389236637372956817),(298,9187523502031695454358),(299,864796144500588702),(300,1720513056432111710),(301,34155881083312062117453853),(303,7969754636151019479191),(306,6383334645262242160775),(313,139104932995241),(316,9076897068139441995924),(319,139104932864215),(321,1153060605781074065),(322,7969754636150751019143),(323,107598678058756990325727277),(325,1107991623890280617),(329,8892344059558377029791),(330,633897844408075202315341512864),(331,15235268758),(334,9445602263832808644761),(336,594282856124500891624589729940),(339,13577312604388730609711),(340,66498779238544706290983045),(341,9150287705672744869909),(343,279807698323500492044639010848),(345,105015844151468),(349,72845455265533977341075592),(350,1139516821416157327),(352,63145550647122476797166260155119534116),(355,67103020796430335752716433),(356,76473782494107422701117597),(357,1153027620096835743),(358,1139536062601142440),(359,139103053660317),(360,3547457),(361,999895335282401430),(362,85767611654165),(363,9187491944945446731924),(365,136903762026520),(371,972865491113812104),(375,106115355779217),(383,5111761501465224958596606862622853),(384,113263053881494),(392,37222724788103240020365959704943403144),(393,37783212016542352371523604),(395,4169464109700120789036),(398,1139510222534189209),(399,103366241058964),(403,9445872482560035258516),(406,140754200232117),(407,12752044182),(411,99517413433477),(412,609133602644441519251971555463),(426,15301812329),(429,9445872502353861918877),(431,136346421878869),(447,32945590042491546430193692),(449,106115557081245),(450,1873550777609060432),(453,139100905914525),(460,125906229502109),(463,42539210835689464714216706868010254368),(464,7084410015749225414812),(465,1108019660899664020),(473,119311441748134),(482,139103053717710),(484,1008911876090142745),(486,37783211921961261162004511),(488,96218610131094),(501,954868682239672373),(503,125358352932996),(504,1031441424804364421),(505,1878069770868924493),(506,83569326497816),(507,633901773121827541580049457358),(508,37783101282034715055530016),(511,5111771407403501709985383521550468),(515,15237515059725240287236),(520,2535603292888472296343973581291549),(521,1540295949854367766),(524,74356907868128916047839366),(526,9445746381770133455005),(527,274855634311405921422960656412),(530,34156249986664490223484972),(531,224306412503116),(536,7121298999746992775313),(539,309521886338942854160829792316),(540,9445872497404247711892),(541,633899657944414621041109123248),(544,9039760383413524357277),(547,103914654621847),(551,62870046294216368882516103),(556,1121528813937500376),(557,92919001399433),(558,227056735150159),(563,77378373754336014173970577),(565,122060287959187),(571,12080586777),(572,1153060606586691772),(576,972865490711019652),(579,1153058410315161769),(580,12987016787981905371153),(581,33853465129440271045066768),(582,77380587498742194661343389),(590,1026939476591943827),(591,1720443784515035223),(597,119998505701174801837768708),(603,1107976777865674884),(604,1153058410180829337),(608,1531274456545656852),(610,1139543209829441713),(611,20771479613851007436457157337637167124),(612,287231408959917638049996210196),(615,990910679573102740),(619,1008889885857685557),(622,1540282755446259734),(623,9445854479156642119833),(624,815247201072816281),(625,1153060608667254972),(630,999917878962077846),(633,13577366650332836798481),(651,9445602264933595472041),(653,8412724196295184293984),(654,126035128804232467466305562),(666,1139543209829146769),(674,11275280437),(678,9335137996365948010660),(679,5192923329947888899567644306800796),(682,1139543209829195929),(684,954848886466486293),(687,14161526950),(688,123709890871453),(709,448179029088864419654016999516),(717,122609976574111),(729,122060220833945),(733,76473782561664169179316385),(736,1157564205408133225),(743,1139516821416091817),(744,9002857884217955950761),(746,684630166153011332),(750,7932820615056929751176),(751,1004404982089474194),(752,8191327264457878585478),(754,4612077876679308206102),(755,139104932864213),(759,945897415690972116777819766831),(760,287231409033736142291944996884),(761,1062977070777794724),(763,125906229338245),(764,4422080338314117699579800034803847),(769,1116971880478351369),(772,1153054008711487648),(773,85772108308513),(775,113945760035719670531948623),(784,34156176249234388490338350),(785,73753035317191154599231637),(787,37783101318059662709833774),(790,33853944789819433645621292),(791,9113736533434378395812),(792,1139534415213011077),(798,725165861937610782),(799,1153058410180812953),(801,9002857884217687482516),(807,35666890761360860283920409),(810,968391028141875336),(814,1720443785253339230),(815,1711436585998581852),(816,864774699459543081),(818,14020088513049064284205),(819,5829873742162616893465),(820,12618104421206980812825),(821,6641530511650326749316),(829,9335137999112310849705),(834,309517654471344368206515503124),(836,309520979644560129890420490272),(839,42540427909027167736233862451151937705),(846,124826092412252981700476978),(859,1121518367436087502),(872,999917878961815702),(884,106114013454489),(897,140754200363224),(898,4132570621552836050990),(899,8265145769249046364316),(901,6678482547141717557264),(902,14020088513050473570349),(908,14093861976347406483503),(912,972895727750684820),(915,287234733948715503540509515858),(917,107599010140684363212816420),(919,77380587633871624093409445),(921,12618009843414641926169),(923,8449478080004806123673),(924,1116976278525190197),(926,3579060207452061687830),(928,210014103650366),(929,117110941851805),(931,972861642084778116),(943,15385147560759206117436),(944,869298093987987615),(945,12885336089),(946,51082871952001188873076752),(947,11400650838089163833364),(948,213858904293420),(949,222652312633348),(951,224851335888900),(952,67103020661321796974485639),(953,216057927548972),(954,15385147558010427047996),(955,15348200031615281922118),(956,73752887527039391577047177),(957,36574286156393677283016726),(958,3547445),(960,626470203544961933733667250324),(961,8892344059559182409887),(962,869298093988085920),(964,1121531562515169449),(965,1531279404348096532),(967,869291495843684413),(972,9445746381770133438623),(973,3547417),(978,3547421),(980,1540278906819698713),(983,716156463525970052),(985,4612068869480053448724),(989,213861052039244),(990,217707194990636),(992,4624944053267299324217251208593432),(993,224854020571180),(995,9187559531922454118424),(997,222657145061452),(999,1153058410315186405),(1000,1108003717779865753),(1001,2140029502323630850052),(1002,3252537),(1004,3350841),(1005,623996742056093833370596147360),(1009,136901815607429),(1010,972895727750684807),(1013,9076901588234025877654),(1014,8855301943827497287845),(1018,136901949825159),(1020,3514697),(1021,124826092304153396034289690),(1027,9445854489604888641688),(1029,117108659953811),(1031,1031423832416747653),(1034,117658348167263),(1036,135255970693295),(1038,135252078354582),(1042,1103500670391353497),(1043,75264044851098923214028950),(1047,14020088513050473963580),(1052,3514721),(1053,1153027619291390109),(1056,633901773896676373164203933900),(1057,126034501659974905484714052),(1059,3481957),(1060,972894628239057032),(1061,1031423831812808851),(1065,8301994206003068993669),(1066,117108257235078),(1067,125358553636981),(1069,4132570614954423861292),(1072,1139548706582134934),(1073,3481969),(1074,1139516820744937641),(1080,4612231011162743357471),(1088,1098977826223325317),(1093,1098977826827509908),(1099,139104932790465),(1150,10200981545),(1201,689131017068421254),(1202,84122438606985),(1203,135252682383510),(1204,846776247090651269),(1205,1720443785051881534),(1207,62870636590033325060661384),(1208,210013029818430),(1209,3416421),(1210,3383639),(1212,3416445),(1213,3121505),(1214,309521886338974382107604516944),(1215,309521886338974382107604516896),(1216,37783433323428041827393568),(1217,1026907584580100126),(1218,99516071190662),(1219,3383679),(1220,3137917),(1222,135802303979668),(1223,309520072839564499569741529136),(1224,134702322122872),(1229,106115691282591),(1230,7969862721992052097160),(1231,1724945185656176744),(1232,8302025742199402438809),(1238,36876591425296876916408352),(1239,4058720597062372016160),(1240,107598678058756989453492260),(1241,3416405),(1244,292183169190877664491053039648),(1245,1843368),(1246,118210252128406),(1247,1720443785052012638),(1248,1139547611433017560),(1249,3449173),(1250,14094852763866106617878),(1251,1026937271394050132),(1255,104464947339399),(1256,65287861012938630558646300),(1257,869283249036443676),(1258,7969952794534355320979),(1259,689132662241525788),(1260,106115355779241),(1262,999917878961823879),(1266,9445872508951536042172),(1267,1153060608666992819),(1268,139104663568468),(1269,139104663273524),(1270,3320765255823988736044),(1271,1720443782971269151),(1272,118209446748295),(1273,140754200461528),(1274,1098981675319402643),(1275,1098995419684708499),(1276,117110136283270),(1277,9445818439365111021737),(1279,135251876823103),(1281,9445872513898734166197),(1283,990910129817165977),(1287,7305671843998910709895),(1288,77380587606836832189685934),(1290,134153036538004),(1291,105015844151461),(1294,1139546507558756505),(1295,104465350074518),(1297,9297843613625530097688),(1299,8892375584755768656008),(1301,139104932864216),(1302,725163654659670032),(1303,3449209),(1305,8302007728899599098006),(1306,972895727750684808),(1308,1139547611097399511),(1309,1139534415481462938),(1312,7969862734086948462728),(1313,118207768879236),(1314,118209446723734),(1316,84122774061188),(1317,10268893316),(1318,9445872482559699689625),(1320,4259781443474712086255924619149459),(1321,1711436584387518493),(1322,1711436585662906428),(1323,1711436585663037500),(1324,14020520895449146540148),(1325,309521886412797393246775394364),(1326,869298093920936096),(1327,707149264137011332),(1328,86321931657350),(1329,7969714102104837128325),(1332,83023128215684),(1333,711652310518341665),(1335,3137879),(1336,1139534415213011140),(1337,31435650401713008196976648),(1338,31435650401713008331194376),(1340,1099004215777730733),(1343,139100905971886),(1345,13023964333070359429180),(1346,309521886338924839761984585760),(1347,1098981675319574661),(1349,136901345706132),(1351,1535784652907249672),(1352,1139531116677685405),(1353,12618117933655130808342),(1354,7221379653189542463486212480466964),(1356,1932106369059225687),(1358,139100368904339),(1360,12013912236),(1361,139100368904325),(1362,12544222866021097578525),(1363,1153058410315186357),(1365,1153054008711315613),(1366,102767107247278954608328724),(1368,1585329197751697440),(1369,309521886338924840862301519904),(1370,1544788004811014176),(1371,12987016787982039646225),(1372,1531279404817883218),(1373,810733705034899477),(1374,3121493),(1375,940937193163764738970586939412),(1376,114852565098911131373248581),(1377,134153036538020),(1380,31435650392705808942235656),(1381,37783433354950489835978772),(1382,14020088509751603462227),(1383,940942028867007175288410374204),(1384,36574359997423613681319968),(1385,106115557138606),(1387,1032498818955718821412696924228),(1388,103915996954781),(1390,14429642884),(1392,1139547611433074881),(1394,864776896871931929),(1396,12986944728738130296861),(1397,12987070831177568067609),(1398,3579082729299630407712),(1399,136904768676053),(1400,108312969494662),(1402,9076770979996205498463),(1403,29319919505397767626555414),(1404,8449599696438547349637),(1405,9224480056518695886995),(1409,7674552683927042113669),(1412,9335025395928627650713),(1414,7969709596305985249416),(1417,4612122915425703477301),(1422,96718234826099057001496593),(1423,1121531562716496053),(1426,309521886338974382107604418589),(1428,9002984003701568995476),(1429,138548934615101),(1430,1121500772766572697),(1431,12581242475301330190396),(1432,562997787881807901),(1433,113260906135695),(1434,1026918033095172228),(1436,16712114228),(1437,4612077878328240087065),(1438,102763306875727298473205780),(1440,7822122132367738052740),(1442,309521886338902317915691253780),(1445,10201538601),(1449,10201079849),(1450,1153058410315129045),(1451,105565935476894),(1453,12953575596),(1454,963857191877664901),(1455,16443228326),(1456,1121530462735098049),(1457,1121520016703365301),(1458,115154464449364470646194244),(1459,37783433377473435774976036),(1460,99516339626118),(1461,117112149426308),(1462,118761685827731),(1463,107606942200102011332231188),(1464,118207634522244),(1467,123709689569425),(1469,87421309042820),(1470,9003038032051945513128),(1471,118210252030105),(1472,135253286338695),(1473,1098981675319353478),(1474,7969952812676565639318),(1477,1135032458745126981),(1478,73752444805181622010978437),(1479,1153027619291398301),(1481,77380587534779238151790760),(1484,9445818439364976574623),(1485,9076653866062714306713),(1486,1720443782971244575),(1488,77380440041902439904510120),(1489,125355601207437),(1490,136901815607460),(1492,1720439935486115902),(1493,972865490711134341),(1499,139104395731104),(1500,1085473625753395357),(1502,563016480854868028),(1503,4320673239638349344212589275455592),(1504,6494006103054195196039),(1505,1153027620096704657),(1508,563016480854884414),(1509,10671546500),(1510,9076811516241478590614),(1511,1107994921686679684),(1512,103366240837765),(1513,103366240018453),(1514,9076770979996205637767),(1515,102763306898245296610058265),(1516,1121520015226871961),(1517,9335065929974743187604),(1518,14363033683),(1519,7969952822025031950489),(1520,136901949825174),(1521,140754200363189),(1525,124807187701924),(1528,968391031027835033),(1531,1135032458745421929),(1532,1153060605781156000),(1533,139101174472878),(1534,139103321989265),(1536,73752444949314401467441285),(1538,513186355233304162831604765156666373701702),(1539,64986330637898063820193927),(1541,564567155771003225575670390932),(1542,12544240884268098887705),(1543,35062427820024499074736153),(1545,140754200223957),(1548,9261373529272213880982),(1549,968373436358566035),(1550,37783285731459404239716384),(1552,1108003718786597023),(1553,118210453479583),(1554,1085491218207908000),(1555,1585320401255964704),(1556,287231409033736142290602426388),(1557,869298644079419559),(1560,73752592536779443454517405),(1561,8117540287063797440645),(1563,1720439935150284831),(1564,968379483134885918),(1565,1711436585461653564),(1566,14020088509750529458235),(1567,14020088509750529450013),(1568,1711436585461653596),(1570,1085493417432424617),(1572,139101174407316),(1573,139101174407332),(1575,134702322122836),(1576,1585320401322639391),(1577,4612231011163414446111),(1578,118210252152982),(1582,5111771402567281864138860839272596),(1583,33853944789827131569438764),(1586,999917878962176132),(1587,73752887684684622807072900),(1588,1121515068900688019),(1590,1134993975838253151),(1591,222657614962764),(1592,77380587633869974691815598),(1593,37783211944483109401493536),(1594,37783211944482007742152735),(1595,217709812637772),(1596,35062427860559644097486873),(1597,1121517267924459668),(1598,12987070831177568526368),(1600,132504104681649),(1601,9445602263833278390417),(1602,54708505568580830419976277),(1604,869294244891959444),(1605,9445818439364976574609),(1606,72845455265533976401526924),(1607,14020088509751603462235),(1609,287231409033736142291944603668),(1610,76473782561661418051313829),(1612,959366238379032733),(1614,7674638256168252850309),(1616,299617157098853710880593018912),(1617,1697910392141611040),(1618,139100368904345),(1619,309521886338974382107604000793),(1620,1121528813937426625),(1623,9187451443338951557268),(1624,292188911514711338583723286548),(1629,574468258824014910867908100249),(1630,136904298897601),(1632,13826056329),(1633,74357239914028590622204041),(1634,136904768659609),(1635,14056855885013754445856),(1636,9076770959651415163015),(1638,2535581006341135292622127065735221),(1639,292183169190877664491052728342),(1640,972895727280881800),(1641,563003283292282909),(1645,7969808679346279424133),(1646,1139547611432943809),(1648,309521886338974384306493497426),(1649,13577312604388730708016),(1650,74357166127052299810553990),(1651,74356907868128918732193926),(1652,99517815898244),(1654,972864940955279495),(1655,815235655193903236),(1656,287232618070236221363242401812),(1657,2454463750953809599534917858099229),(1658,7969961801733609947271),(1659,547205164254908449564951576598),(1660,547233272554991255436573016086),(1664,83022926913668),(1665,972865490711117959),(1666,20771581045703950444968154482511970326),(1668,73752887527039391577047172),(1672,959370086871089300),(1677,1139547611433148645),(1678,5903665252851260727429),(1679,52896666541324006669254792),(1680,1720443783441211454),(1681,9076770979996407218326),(1682,36876591366748432358686752),(1684,1139547609352544449),(1685,1720437186371412047),(1687,6936876266711220201467943093215236),(1688,140754200461544),(1689,35062317171089103640510484),(1690,1693419988264583269),(1694,1031423832416821381),(1695,972895731307823239),(1696,1531279404817883156),(1697,292183169190877666690411528214),(1698,37783285731457754636484630),(1699,77378373745324965554774164),(1700,9003002018649834406021),(1701,9187469459386929922181),(1702,7969754636151019479173),(1703,9002898420463094104198),(1704,11275280489),(1705,12544222866020157857817),(1706,1031423831812767891),(1707,1139540463197888669),(1708,7969862721992052097172),(1711,9445746381771073093791),(1712,9076770979996205965462),(1713,1121518367436087446),(1714,7969714099905612619911),(1715,609134207218058826352623337622),(1716,6235715653377287422097),(1717,604185167070210948325298184340),(1718,1121499673456427156),(1719,9076798002144061571207),(1721,8191327264457945718919),(1722,1121518367436087431),(1724,12544736293421719396372),(1725,8560081976655523029127),(1726,1139528917520195737),(1727,7121289985950399848601),(1728,12986944728738600050713),(1731,968373436022988947),(1733,1153058409979510953),(1734,1121528813467664553),(1738,8117436686676624883865),(1740,136904768790744),(1741,1693419988264484949),(1742,1153058410315030681),(1743,1008928926910234782),(1744,206716307046485),(1746,14966907047),(1748,959366238378950809),(1749,1008928925903593630),(1750,140754200207513),(1753,125906229428372),(1754,8301741982433502462088),(1755,75564874335441879278280851),(1756,125906229469332),(1758,707149264137109638),(1759,1121528813736091801),(1761,54708505568580830420017237),(1762,4612172460519766794272),(1763,76472380379406792505098386),(1764,1121513417351659677),(1765,37783285790007848797380640),(1766,711647912471830561),(1767,9335137998564367016093),(1770,12986944723789992796192),(1772,16107118697),(1773,999917878961578119),(1774,77380587633871626241040558),(1775,1585320401456848913),(1776,614085967227608350223638904980),(1779,596759038729728526199278665860),(1780,309521886338924840860489351197),(1782,4612077878328575647766),(1784,1107991623152033961),(1787,106114617516182),(1788,1098994319703179412),(1791,846776246755074181),(1792,1153058408234393753),(1794,5192923328738667914020240177209492),(1795,102763306875732796166021140),(1796,1031430430090764457),(1797,6235720156976914792583),(1800,1585320401323090000),(1803,1153058409375604949),(1806,1121530463204860057),(1807,9445854480808191262873),(1808,1153060609539629209),(1809,7969754636150751002757),(1810,9445818463007429492910),(1812,77681453772965764817666184),(1816,1139547611433148585),(1817,9224480056518830080178),(1822,761192459464155268),(1823,12618104424505516113942),(1826,1044928033289609351),(1827,954862087519248519),(1830,7969961813278951940243),(1831,117110136447109),(1832,8301994206003069091976),(1833,299617157098853710880592625681),(1836,299617157098894243277373169693),(1837,131956697145449),(1838,14094852763865636397081),(1841,1022438075987951764),(1842,1585320401457225760),(1844,977398225181523992),(1845,222105711403052),(1848,136904835407972),(1849,4612231011162609066013),(1851,7969952790685863182469),(1852,116561924366473),(1853,111225344837124888237309997),(1854,7748348669620493910163),(1855,74357129229057799958372487),(1856,74357129229057803716575366),(1857,14647097629632178044934),(1861,115465033909158333964238927),(1868,57430876234641815261855886),(1870,68916889154720540321357977),(1872,8855247886883912065045),(1873,104464746012807),(1880,53199193144132843315757192),(1881,1107991623152009366),(1884,13577312604388730724423),(1885,786473),(1888,123324527444640928094543934),(1889,125906699329705),(1892,1720439935150301243),(1894,12819202207),(1897,6678405983748827086872),(1900,1013398437112283152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc410e834b1179 0x86c10b871313d6 0x7340c081bb040a 0x6542a885c90b8e) (w 0xd1445e421d8372 0x352405f8528854b 0xa9436f84af17b6 0x814108821d061e)) (q (w 0x7342e387130376 0x6e40c085510b92 0xd640c940bf832a 0x1c4c2578bdb0a52) (w 0x28ac49a41938aa2 0x2fc4f487310326 0x6042a885c90e26 0xd1448540bf8372))) (q (q (w 0x64e04f80a68303 0xf2c5fd8447143d 0x6e60628e80832b 0x27c432082770306) (w 0x138c33d86a70dba 0x6ee37a81950e62 0xbc00481410671 0x1cc436e83fd047e)) (q (w 0xd741ac8361010e 0x1c4c215818304ee 0x138a017c4b30dea 0x6e2043c639072a) (w 0x10b4038802f000e 0x280c08584b30dea 0x13fc51d8bfd0e26 0x16442a880bf09ee)))) (q (q (q (w 0x13d2017c74f17f2 0xee409f81cb008e 0x1c625986f5085a 0x320431c8b5b07c1) (w 0xedc00181928217 0x1f4177810d003a 0x126c15082950c82 0x5ec39886dd0216)) (q (w 0xbc0bc83971aae 0x280c215842d00e2 0x13dc27f8a3b0e26 0x15443a785cb017e) (w 0x6ec4dd402f8b22 0x164401782070426 0x10b43a78a3b0966 0xbe2a887130856))) (q (q (w 0x1cc436a86df0a1d 0x1d3c29380bf032a 0x86401785510e26 0x53c39840719376) (w 0x16448640bf8d4a 0xd144a0410b9216 0xa9449a410d917e 0x1b7c085810d00b2)) (q (w 0xbc50185bb0daa 0x26ec05f85290432 0x1c42a887130e9e 0x9a42f4824480e3) (w 0x2d7c39685d504de 0x2fec1248a1f16ba 0x1c41ca83cb07aa 0x1d3c38985511406))))) (q (q (q (q (w 0x86410d8207005e 0x2fe44dd402f9376 0xbe01780718e9e 0x2fe02c80191261) (w 0x179c085c01912b1 0x41c5ed414f9262 0x5e625684f70c62 0x18c4632859507ed)) (q (w 0x25040bdc4ad09ee 0x22fc08e81b68307 0xbc3a7818302f6 0x4762f389bb029e) (w 0x24342f3814f0219 0x145c050410d829e 0x4341c888650b9e 0x2862ad89bb0e9e))) (q (q (w 0xe4406e84790d1d 0x11e4217410d8e9e 0x11ac19985950796 0x2fe40bc830b0272) (w 0x13dc538810d0022 0x1d3c08e80a10dea 0x24d2017c9bb005e 0x3aca050c27f0302)) (q (w 0xc0c4328dc70272 0x1bd400880a1021b 0x26ec017892b117a 0x432017c74f029e) (w 0x11dc4ac40a18dea 0x1d3c00880a104fe 0x46462802f0976 0xbc050c0591279)))) (q (q (q (w 0xebc38c40118022 0x4600889ba805f 0x46008821900e1 0x1682038c6a91831) (w 0x43627684f10a46 0x4762bf86490e81 0x26f20a7c4e9081d 0x448e41798772)) (q (w 0x275c191417b842e 0x606187836506ee 0x60e0a981590745 0x2aaa0c9c371006d) (w 0xdcc01b41958ea6 0x6561058194836f 0xf7a0dcc3091901 0x50a0ddc2130706))) (q (q (w 0x1d4c4f94205817a 0x85e19e88bc8423 0x3632103c2070525 0x10f4044421d89fa) (w 0x6449640898852 0x17445ad423f80b2 0xa4e62a83030516 0x16ca14ac6110f9d)) (q (w 0x12b437a813319ca 0x34c74142a189f6 0x6260c481c68673 0xe121acc99f0cb9) (w 0xd86241853b03e6 0x133a1c2c52f191d 0x4b451943898aba 0x1b3c678439589fe)))))) (q (q (q (q (q (w 0xfde37a84f487c3 0xf921fec4f9195d 0x1332207c3df142e 0x135221ec6d90aba) (w 0x111e373852b13f2 0x1dda231c6cb19c1 0x27b20f9c48303e6 0x14dc1b6837d0bde)) (q (w 0x14141c444778a92 0x166410087708713 0x164365896088f3 0x189c1be871c8933) (w 0x1a0c39344af8f86 0x20ba26ac6930d22 0x1c2432f860f08ee 0x261c43689790c3e))) (q (q (w 0x11de439886310d6 0x344226dc4d50e35 0x3d46da44e381fa 0x13a62a38c8489cb) (w 0xc6c34a869b1689 0xc8a27bc6cb0ece 0x143e37086b50e4a 0x26cc4b989b1097d)) (q (w 0x14fc2db44bf8d9e 0xa6c712451788f6 0x134a14dc275051e 0xb408a44d39ad6) (w 0x2c423280a6822b 0xa5228cc20f08cb 0x149e37985238ea6 0x2bda2a8c2e30705)))) (q (q (q (w 0xff22adc57908e2 0xa6256802d0052 0x10ba016caa11d65 0xff62b385570a32) (w 0x27ea149c6f50525 0x3140ce45198eae 0x14840c540c5817a 0x1b042a08e528aaf)) (q (w 0x6ce0fa81b28ac7 0x2c7a2b1c1e70ac5 0x3dc1c445658a02 0x159e28381628713) (w 0x256a2c8c5970bc1 0x18c4dd45958bce 0x845b5459982ce 0xe24681816909a2))) (q (q (w 0x31ca010c20d0aba 0x135423143898af6 0x171e15f827a8b77 0x322a083c003020d) (w 0x2af460645c9841e 0x1d5424389ba8b97 0x8744dd44878de2 0x19f414f85c6843b)) (q (w 0x2f3214fc3570cfe 0x16ba2e3c6f5027e 0x1fcc41984230292 0x15ec3658d328293) (w 0x1b2c2518c928b5f 0x2a0c2d645cf8a76 0xf722e8c6cb0a76 0x1bcc61041b98372))))) (q (q (q (q (w 0x17863a98d8a8bab 0x2d922f4cbb91731 0x15445e145ed8d2e 0x2fec08c4551971e) (w 0xc34064411985ca 0xfde09f83f68bdf 0x13aa055c6f50155 0x15b437884f9095a)) (q (w 0x10fe21f842d08be 0x267208cc74d0231 0x7642da445f825a 0xca427a46118b02) (w 0x10a46d543298d76 0x119e17c84668c63 0x28bc55c868d1b35 0x16c441988351366))) (q (q (w 0x11c42d646338c02 0x107c32e464d8afe 0xd4c4bc89870e36 0x2f245de886d10d6) (w 0x107e37587090df2 0x1bd418581390669 0x14ec251864e8cc7 0x19be07d8c008cdb)) (q (w 0xbe610a82f90161 0x19ce37585811cb1 0x3ba33bc75b1825 0x29a46b140ef8202) (w 0x5f409b467d9aea 0x5f60f1841e826f 0x5f220fc5811b01 0x21d441c85b103de)))) (q (q (q (w 0x5f637586c10df2 0x3b244f683750761 0x1c2439f89bf055a 0x1be233fc7cb0fc2) (w 0x1c083468f88ee 0x1a461c183da820f 0x68a34ac6c114ad 0x68e17182ef0706)) (q (w 0x13e46a5867d18f5 0x1b3420842e3895a 0x2b3a208c7090a82 0x378234dc97312f2) (w 0x187c54a46b183fe 0x1af64b989b307da 0x2f605e801d1a01 0xa461ab82910565))) (q (q (w 0x13c2159c6ed0df1 0x3a62278cd611982 0xed60fb82ef076a 0xe1236ec1e91bd1) (w 0xddc46a43858d92 0x2b4c53c46df9236 0x23ba387c6e516b6 0x147238ac8a703b6)) (q (w 0x285a38cc4a50a66 0xd4c1bf471d8612 0x8f4674832286ff 0x26fa391c31f0dca) (w 0xb9a392cd21055a 0x1262393c2010a12 0x1d2471044998d8a 0x12e025814e8e5b))))))) (q (q (q (q (q (q (w 0x27da0a7c6f10ac9 0x165c2e345658dce 0x4de18681368b2f 0x952094c1ff0251) (w 0x4fc0bc42558266 0xc36281843c82f3 0x123221ec3b70e1d 0x17f4027448d8ad6)) (q (w 0xa7e148829e809f 0x93a21fc461087d 0x1114044424f83ee 0x1116202855a8113) (w 0x68a25fc3ed097d 0x35840b041a3841e 0x11de2fe847682c3 0x27a26dc6cf09b5))) (q (q (w 0xad605880a9056a 0x17dc11a8e450011 0x17ec48983551096 0x26ec000833f0342) (w 0x2f4406080088ab7 0x30ac372831f0642 0x27641358271007e 0x26ec11a85fb1c12)) (q (w 0x151c5978bd68183 0x248a24cc6f70932 0x3062ad80010182 0x12622b5c38f11b9) (w 0xd942b58bf70e12 0x2a4a24cc0590002 0x163408b8b9d14de 0x1e0c28c8983074a)))) (q (q (q (w 0x16424c8bf71cb6 0x231406080011376 0x2312060c55b1246 0x3044898499868a) (w 0x14662ad89228183 0x2d6c1188cbb1889 0xf8c1f2829f0922 0x17ec10c875705ea)) (q (w 0x14646ec83551376 0x30600084bb0182 0x10ba14fc649137d 0x152c32f449182ea) (w 0x1c243608627095e 0x12be3dd8829084e 0x185c28cc753154d 0x15ae23d8dd48ab7))) (q (q (w 0x24722e3cb5b0661 0x1c3e493891b0182 0xab432d845310b5 0x196e5e4865d0b5a) (w 0x8040b380410b21 0xe56096839509fe 0x194a2c8c4951919 0x10240e5846d057e)) (q (w 0x115c32e413d827a 0x114432e445588aa 0x398c2fa445188a6 0x7260fa81c888a7) (w 0x2dba2fac4a30f15 0x14a2329c9b312e6 0x3842294c1750aa6 0x349220bc833082e))))) (q (q (q (q (w 0xee459645538d06 0x1a0e1a088ca8cbb 0x2e3239dc1450a19 0x37e23a5c66f0d76) (w 0x1b9c07e866f003e 0x317428f85b28e9f 0x12ae25587bc8ecf 0xc0c07c80e9179d)) (q (w 0x1dc63528df88edb 0x130c25284a701b1 0xc0c52240d98982 0x1a1c3408e3e894f) (w 0x14cc2a1848a8eef 0x18ac14386948917 0x1c92143c97912e6 0x1bbc745462b8af6))) (q (q (w 0x18a42a184628eff 0x77c2c08d2488c7 0x112c0ce45438756 0x10a4216856c8c53) (w 0x1e0e419856a8adb 0x1e1e238840514e9 0x1c7a1f9c3f30f05 0x1c24360865f06fe)) (q (w 0x1e0e23885b486ff 0x21c23c5c6a70e69 0x10cc38d478d8756 0x1372219c53f0b5a) (w 0x11a40234791822e 0xc1c0748d6c808f 0x4645be8c8088d3 0x46617a83910dc2)))) (q (q (q (w 0x154a3c9c9e51725 0x2b4c48945538d02 0x1e5670489128d03 0xc7a21ac4351581) (w 0xeec4cd8ad30476 0x1e5e29e89368777 0x1e7635286ad04f1 0x68e1c181a31d61)) (q (w 0x1b9c0aa81510e95 0x1e7e1818da88e97 0xdec55286931509 0x16dc41989b30d96) (w 0x1b6c0c147a18a76 0x60e37987530c12 0x259a2f4c5e91075 0xf4c1eb8d6d029a))) (q (q (w 0x1b6e379832d0606 0xf923d1ccef1a11 0x130a3d3c3910232 0x20cc20f47ab8a76) (w 0x1c2452d47ad9366 0x1ede2bd85ce8f6b 0xdac15680390fa5 0x34c0718d2506f2)) (q (w 0x1c241c48dcb199e 0x15ec3db86ef15da 0xe629d84a30da6 0x38e1c48687199d) (w 0x15ec66786931a49 0x14a62c9852886f3 0x164e00c80591265 0x1eba343cd030011)))))) (q (q (q (q (q (w 0xc7c11986b10252 0x1b9c6a78b288d63 0x164e2c9895e8f5f 0x2ca3dcc24916bd) (w 0x112432240b38372 0x1126376893c8373 0x1efe46b80c111a9 0xcba304c6091225)) (q (w 0x24c23e4c03f007a 0x1f3e49e87cd8182 0x196a103c2071375 0x21ac4c385811d92) (w 0x197c14688751072 0x1b1437c886d12f2 0x244a3e9c53b0dd6 0x31c448947438e86))) (q (q (w 0x13be6bc84ee8fbf 0x1d3406e83910f25 0x12c40a183a281bb 0x197a0a1c6e70d5a) (w 0x25e44c388390cb6 0xdb4436886b10ea 0x1bac5de86f906fa 0x37fa32dc5410d82)) (q (w 0x1e3c5de42398472 0x150446a478f9792 0x2fc49e47938a76 0x8fe11f8938817f) (w 0xec63b987dd0761 0x13723b9c0591271 0x2af426d44dd956a 0x187c2ff85ba89b7)))) (q (q (q (w 0x1f7629d84a30b77 0x100c2b984a109d5 0x14ec0f983610b76 0xd861ba87c283e7) (w 0x30321bac8271225 0x136e30f854709b6 0xd941c88c7512b5 0x340c09289628723)) (q (w 0x141c104856702d2 0xee4751456781ee 0x1f9e4428c3a8fc3 0xc4a3f4c1e70821) (w 0x25e416043138d96 0xb0630f86c912e6 0x22ea3f7c1b51165 0x1b2449747f1836a))) (q (q (w 0x115c42d47f78d96 0x1ffe5b488d48ffb 0x1644ad86cb1c0d 0x12b427c84cc9003) (w 0x40c64448038db2 0x176434248059226 0x21f43be869d0636 0x3841bd871f1112)) (q (w 0xca18dc6cb0a8e 0x17fc30f854709aa 0x10de365843689ab 0x1a6a2ecc7731259) (w 0x2234dc61f07da 0x1ebc489469d9756 0x30c25f87f28ee7 0x39345e886868efb))))) (q (q (q (q (w 0x82c52080f5071e 0x1ebe6b689128d0f 0x14ec56b83650ebd 0x151c06b8aca9013) (w 0x204e1bb8b3a9023 0x30cc08281151bf1 0x31042f685ba9037 0x106a2ddc61f0d9e)) (q (w 0x217c3f984731d72 0x67c03c849a88e7 0x19244d7419f8922 0x246c02c891c8923) (w 0x1cac1b28bd28937 0x1b3c4b9869b0d7a 0x24722f6c5ff07da 0x136a35ec91f09fa))) (q (q (w 0x17fc2dd44db8bfe 0xb0441945bb87da 0x15d42988d428583 0x15d63678c0e8a63) (w 0x17a240fc6490c4d 0x320a2f4c1f90ea6 0x2e84381482185e6 0x16459e895a9047)) (q (w 0xe3e1c78912904f 0x20a611d838d0641 0x244a2f8c4a10be1 0x1a4c4d644df89be) (w 0x20be0968d589057 0x244a223c4471225 0x1f4c5de4837950e 0x1c644f647d38a76)))) (q (q (q (w 0xf8c26283de8e33 0x40e0818912898b 0x4cc055804d0da1 0x1b462bc8782809b) (w 0x244a07ac0f51225 0xc1c489478397c2 0x1f8e3f18912860f 0x108a043c74d010d)) (q (w 0x230223ec43508fa 0x26ec49c892d0b66 0x222455f483f84a6 0x64240bc6cb102e) (w 0x21162a388170f4a 0x244a117c22f1225 0xc9448943218642 0xcde19b8912864b))) (q (q (w 0x244a425c9671225 0xe0448943238646 0xe361c689128703 0x244a07ec0fd1225) (w 0x25a4489431f863e 0x3fe07f8912909b 0x244a087c30f021d 0x3a448940ed81da)) (q (w 0x3c6078891281d3 0x244a07cc0f91225 0x1b844894105820a 0x1b9e37389128dc3) (w 0x244a372c6e51225 0xc0c48942338466 0xc1618289128607 0x244a1c3c3871225)))))))) (q (q (q (q (q (q (q (w 0x8ec4894235846a 0x8f611e89128477 0x244a122c30f0489 0xe6c489439d873a) (w 0x213e4c889128737 0x244a428ca411225 0x2e9448948599586 0x2196551891290bb)) (q (w 0x244a433cad91225 0x2f8c48948699516 0x21c658f891290df 0x244a43bcbd11225) (w 0x2fc4489487997be 0x21f6445891290f7 0x244a43fca7f1225 0x2e0c489427984f2))) (q (q (w 0x207640e8912910b 0x244a445cb8d1225 0x2fac489480f901e 0x224660d8912911b) (w 0x244a193c3271225 0x3554489489395ae 0x1de63bc8912912b 0x244a44fcc4f1225)) (q (w 0x312448948a998aa 0x22e66258912916f 0x244a45fca151225 0x308c489449d893a) (w 0x234664c8912919f 0x244a472c9f91225 0x302c48947f58fea 0xe661cc891291cf)))) (q (q (q (w 0x244a47dcd4f1225 0x280c48948ff9a8e 0x24164d089129203 0x244a483cd871225) (w 0x380448949099a7a 0x24364c289129217 0x244a487cbbf1225 0x36e448949119b2a)) (q (w 0x245e6d98912922b 0x244a48cca071225 0x3724489492b931a 0x5fe0bf89129277) (w 0x244a4a1ce4d1225 0x3214489496399b6 0x25a61878e4692cf 0x244a4b6ce4f1225))) (q (q (w 0x370c48945f78bee 0x2186430891292ef 0x244a4c2cca51225 0x162c489498b9d3a) (w 0xe8e1d189128b17 0x244a145c28b1225 0xc3c55d47378e6e 0x26467698912931b)) (q (w 0x3a82063c0c71225 0x3b0c4894993861e 0x265e6128912932b 0x244a3c0c7811225) (w 0x10e4489470b8e16 0x33606689128873 0x244a270c4e11225 0xc74489462f8c5e))))) (q (q (q (q (w 0x26664fa8912863b 0x244a321c6431225 0x2874489416b82d6 0x267e54e8912933b) (w 0x244a166c2cd1225 0xc3c1d044e389c6 0x10e02189128743 0x244a0fdc1fb1225)) (q (w 0xa4c48941818302 0xcb619689128527 0x244a335c30f0cd5 0x53c48944e589ca) (w 0x26865b18912829f 0x244a287c50f1225 0x10f448945658aca 0x156e2ad8912887b))) (q (q (w 0x41a4d1cb691225 0x1c8c4894107861e 0xfc61f88912861f 0x244a391cbd91225) (w 0x1dc448944a7894e 0x26966ff89128ee3 0x244a440c8811225 0x1d3c489476d8eda)) (q (w 0x13a627489128e9f 0x244a3cfc79f1225 0x1b6c48946b18d62 0x1e9e3d389128db7) (w 0x244a28cc5191225 0xeec489479d8f3a 0x8e611c89128777 0x244a3a5c74b1225)))) (q (q (q (w 0x1ffc48947a38f46 0x46608c89128fff 0x244a06ec0dd1225 0x60c489446988d2) (w 0xe461c889128307 0x244a0a1c1431225 0x202448946878d0e 0x206e40d89129013)) (q (w 0x244a2f6c5ed1225 0x20a448949a79862 0x244e22d89ba9053 0xcd4024826304a1) (w 0x1bac1ac49a982ce 0x6402c88ea86b3 0x28605089309357 0x82290c521030d))) (q (q (w 0xda41b040218a0a 0x15046638a5286c3 0x3ee07d8af886d3 0x256a4d8c6c31a69) (w 0xc2419949b580b2 0x1abc19249b784f6 0x1bac01749bd8d3e 0x1efe3df88e0805f)) (q (w 0xa4a2e8c3150ba1 0xa2c18189f1110a 0x8bc3c2428b8dea 0x221610c89968f0b) (w 0x13124e4c1d518a1 0x18345de44c58e9a 0x27362588c669397 0x1b6a4edc5f71495)))))) (q (q (q (q (q (w 0x3d419141838306 0xc1c191439d873a 0x2786078832493bf 0x22a24f1c43d065d) (w 0x2b3432749eb95ba 0x39944bd853f0c4a 0x15ec4e2453f8afa 0x196a327c98712ea)) (q (w 0xd43b7465b8af6 0x1dbe2c08c36806b 0x2172438c6f310e1 0x207443f827b0476) (w 0x161c2c7842692f7 0x163e40989b48b0f 0x1bd425a813909e9 0x1b4c19c80d89027))) (q (q (w 0x15644c688bc8673 0x17ec0b589c68ab3 0xc8a0b5c60d1206 0xc1c4e2c6e1044e) (w 0x27d6119831e93e7 0x241408a8a4b0f39 0x2c0a08ac79f01fa 0x5c42cf800908c2)) (q (w 0x5d60e281cb02ea 0x219c4cc88370011 0xc0c42583d10d3e 0x1ee443341c5939e) (w 0x2f2c07f884d1102 0x26244f741c5838a 0x265448141cb9876 0x106c006803487a3)))) (q (q (q (w 0x1e5c471400d8846 0x86471140358f26 0x37b449a442389fe 0x167e27f85051282) (w 0x15ba139c2731205 0x324a2b7c429085a 0x4d410247979056 0x1ee63fa87830012)) (q (w 0x20fa163c1fd058d 0x214411385710a3e 0xc33788fb1ca2 0x1b9c25d814518ce) (w 0x110c25684fb01fa 0x20ae49e891910f6 0xe3c1c08521120d 0x246437388fb0012))) (q (q (w 0x3f427d882f10f6 0x24ac11385708a43 0x1046ed8d230a3e 0x340c0b28b850432) (w 0x110c27d80fd0262 0x240a221c91910f6 0xfec728882b02fe 0x12b422185210cde)) (q (w 0x1b9c07e887b09f6 0x3e4668451f927a 0x15c613889028a43 0x151c4e588691295) (w 0x89c1c7895b11b2 0x7c43b890306ca 0x3e4002852108b6 0x3e445b445b925a))))) (q (q (q (q (w 0x13a429587c08a43 0x27d411e894512ce 0x3e41e18145063e 0x1a416e82708f83) (w 0x251448185fb047a 0x151c27489cb177a 0xd941c7868111b2 0x1bac290895b0f82)) (q (w 0x24b422d85011296 0x26ea22dc51f127a 0x24f407c845b0846 0x8644a180088847) (w 0x1d34193445b89fe 0x14861c7831e8a3f 0x24f4211845b128d 0x116e21e89ea8847))) (q (q (w 0x1c431887071201 0xf4c454407189da 0x1a8c35c83228f83 0x1ae611a89028d47) (w 0xb963ab82e507c9 0x251c10c84ff0b31 0x108e49e84230262 0xc92290c0f50a41)) (q (w 0x9422ccc0e9060e 0x4cc25388a9076e 0x4c401f84a69057 0x8e2415c93d1056) (w 0x1eac4984239871a 0x26cc51786f90d1a 0x20d63608833106a 0x24c4018847101b1)))) (q (q (q (w 0x1be443689b30012 0x354441a85ad0dd6 0x3a407c80cb0d82 0x108c07a80fd0f26) (w 0x26cc3d5483f8ae6 0x13d437c84a110da 0x1b0437a876d0dd6 0x183448681310196)) (q (w 0x27223d5c423127a 0x183446788eb106a 0x1e4c41f87ab13ae 0x24f406580f501fa) (w 0x314a3d5c9030846 0x22a44758835874a 0x1d9a41fc8cf0266 0x246427d84ad10a2))) (q (q (w 0x168c306883f0dce 0x57a3b3c9030e2e 0x48410a884d8266 0x17760ff85dc920b) (w 0x1bac3e9897711e1 0x177409988a9087a 0x20ac3d587670c1a 0x1d9e4818423127a)) (q (w 0x22a40ac83d300e1 0x89c45f876d0266 0x236a038c6f50dc2 0x3284436853d0ca6) (w 0x2edc09086eb0df2 0x2164065822500e2 0x1b842d1893d117e 0x12ec3b3895b044e))))))) (q (q (q (q (q (q (w 0xf4e211824b0d8a 0x236c478853d1391 0x24f446783d28f57 0x21dc73f806e87a7) (w 0x155c09685dd0b3a 0x1aec5d182cf033a 0xe7418e899d1316 0xf4c07a820b133e)) (q (w 0x89c370893d059a 0x212167c76712b6 0x14ac39a81a70c76 0x10427a85730b5a) (w 0x4c443a815f1072 0x8ec09080090df2 0x147c28786bb047a 0xc744ce86eb064e))) (q (q (w 0x3d4105899f073a 0x10636282270dc2 0xc7611d8b5b1151 0xc74446861b0c45) (w 0x3e407480090262 0xb3c25d82270dc2 0x1bdc49e876712b6 0xc763b3895b116e)) (q (w 0x1e9c193c1ff00e1 0xb3c020831d0e9a 0x256c21185a3127a 0x1e9a020c4bb0ece) (w 0x3a44f942cf8e9a 0xe7611e89a4863b 0x4c41e9c43d1151 0x89c49e839d0012)))) (q (q (q (w 0x143e3b3895b063a 0x20dc5d18c070f45 0xb34177830310b2 0x89c370893d0a1e) (w 0x1d9c4ad8041042a 0x10422189308083 0x19cc47542cd927a 0x177442b893311aa)) (q (w 0xc7c43b823d10f6 0xb34486800911f6 0x1b84211893d130a 0x1d9c4ad831d044e) (w 0x168c03842cd8082 0x110c3b9407183fe 0x1c2177c0fd09f6 0x1d3408c82cf149a))) (q (q (w 0xbbc211816b059a 0x24f43b3895b044e 0xb36105832680e3 0x240c038860d0081) (w 0x17ec3c98bbc8083 0x27d4513852106ca 0x168c0bf80f90466 0x24c44b3894e80e3)) (q (w 0x289c30986eb0f26 0x108c2d1804102fe 0x20fc4b387aa85df 0x20e45de83651afe) (w 0x1e4c36086f910ea 0x8bc11a86eb064f 0x168c0bf82f505de 0xbbe2118041127a))))) (q (q (q (q (w 0x17ec138823506a9 0x9c602082f505de 0x3d41058a4302bd 0x104211807104e2) (w 0x12fc4514071927a 0x34d4650886d090a 0xd5467942718c02 0x24bc46d88f10b02)) (q (w 0x293442b827110ae 0x1b84021874d05ea 0x1bac2d1817f01ca 0x256c1678215039a) (w 0x1c4c6b340e5844a 0x5640a686a90d66 0x1f7a0a6c4391202 0xc8415b86b5060a))) (q (q (w 0x53429580e504d2 0x1d3402182cf07ba 0x1c44ad86e1044e 0xbd421185a3127a) (w 0xc7400440718082 0xe442c0839e81cb 0x23342b1889c84e3 0x1bac38482711306)) (q (w 0x24543e082718d82 0x55c0a880e512b6 0xbd40e6820b03fe 0x396035806900c6) (w 0xc7c1178355064d 0x22542d1817f05ea 0xe444c1415781d2 0xbd40ab838d064e)))) (q (q (q (w 0x225436085a302fe 0x69a177c6eb01d2 0x19e40dc8645089a 0xd543758ca108de) (w 0x8bc133827b057e 0xe3c290817707b6 0x3a4483889505de 0x1a403182f50012)) (q (w 0x24f4020807101ca 0x69e4ad86c10846 0x69a066c0f50199 0x1c2a0d3c93d119e) (w 0x271c4b388db03ce 0x22540ab838d064e 0x334375800901d2 0x18c2d1817f05ea))) (q (q (w 0x1e14290415780d2 0x69c0ab824b071e 0x39403582f512b6 0x24f4211804100e2) (w 0x108c49e80e5059e 0xb3a038c0710082 0x1b843a68043029a 0x23ac41a83da8087)) (q (w 0xe3c10580cd02d6 0x10c4ad80350a76 0x24f417a80710a56 0x108c2d1804102fe) (w 0x82c47f89108087 0x1d6401a80f5071e 0x1e02038c52b0b46 0x4c470540cd81ea)))))) (q (q (q (q (q (w 0xc7411389f50012 0x24098829281cb 0x1b84072c0e501f2 0x168c0bf8071063a) (w 0x1bdc03882cd0dee 0xb320a6c5a302fe 0xc7407285a302fe 0x1f4c47840e58dc2)) (q (w 0x396c375893112ce 0x27641c08795053a 0x256c37b8759029a 0x55e2d1817f01ca) (w 0x734105821504e1 0x2ef41b2829d07ca 0x37645de416b9cb6 0x55c0b5899506ca))) (q (q (w 0x1bdc2d18759029a 0x10402180e512b6 0x24c2020c423127a 0x168c0bf894f03e6) (w 0x254a021c6f10a02 0x5fc02189350b76 0x24f421180410b46 0x3965d58e3c8087)) (q (w 0x7fc096845f1286 0x237c41989c911ea 0xfb434385fb1012 0x24cc4a88501029e) (w 0x10449e804312ba 0x10e21185a302fe 0x53628086f10f11 0x24f402186e50515)))) (q (q (q (w 0x10c427828a8087 0x332021c93d0082 0x24d429e88e10416 0x14ac2d1817f0e5a) (w 0xd42808686819b 0x24f402180cd00e2 0x108c2d1817f0082 0x2564378855a8087)) (q (w 0x10e020893d0086 0xf941ef8305142d 0x82c290873700e3 0x55e09983d2819b) (w 0x22ba0b5c0e913bd 0x4cc40e41a792c6 0x10602089588373 0x1322138c8b712b5))) (q (q (w 0xa2e36783ed090a 0xa4e30283ed0ef9 0x1d4c0a781570c31 0x24f402180411216) (w 0x10e10a8d648083 0x6b422b82ad0e31 0x23dc419828d075a 0x333c4dc83891302)) (q (w 0x31f46e28d25135a 0x1b2c29d81cd03fe 0x15ec38486ef0946 0x55e2bd8bc8829f) (w 0xc7c59a81ff0ec1 0x13640bf86b0835b 0x142c681428d8082 0x32043ac80090032))))) (q (q (q (q (w 0xc8c6bf83df060a 0x6b4372823b0776 0xc7c02084d903fe 0x2cd43b041ad851a) (w 0x7fc0d6816b0dca 0x57a0b5c28d063e 0x7fc0b588770256 0x1ad4191416b92b2)) (q (w 0xd42c541ad8d42 0x8ee496892f1266 0x1bb411d8e5b0001 0x6742ab898a8477) (w 0x24b42be88ea851b 0xafe3c48902853b 0x254c2bd81d507f1 0x257447b88e1126a))) (q (q (w 0x1ebc27186e51296 0x9c40208303117e 0x138c372823a859b 0xb340208303117e) (w 0x21211dc2710e2e 0x945d1844b1042 0x23fc13b8911033a 0x82c18f80cd081e)) (q (w 0x340c37d8d7a804b 0x190c4ec800914ba 0x2ce4012820b13ea 0x2163d7830508d2) (w 0x82c18f8ba30519 0x62c3148910819b 0x141c37d83ff0856 0x3341ce80091a06)))) (q (q (q (w 0x1ebc2348305010a 0x82c35187591672 0x21645b823b004a 0x8bc4fa83030175) (w 0x86418f892b0177 0xc0c39b40cd810a 0x9410c85bf11ce 0x31439b8ba2804b)) (q (w 0x58c00f80090606 0x33401288511a06 0x960428219063e 0x5a40b1801f1491) (w 0x21410c831f1a06 0xad42168184818b 0x171413d82fd06c6 0x171c1ef83db14ba))) (q (q (w 0x494004823916b6 0xc0c10c812f02aa 0x61c216809e819b 0x1bc06485c5015a) (w 0xa3c01f8009081e 0x207419a801f04ee 0x2e8c066815f1d66 0xc0c45f86a50dca)) (q (w 0xc7c0d6892b018a 0x2ec01280850432 0xc7c49580850432 0x27641838db6804b) (w 0x4a44cd8d7f0012 0xc7c0d6822f13ea 0x26ec0b54085804a 0x9604280250f5e))))))))) (q (q (q (q (q (q (q (q (w 0x340c0b4801f0011 0x961818024810b 0x55404fc6e70745 0x10449584d90a16) (w 0x340c52481628177 0x2ee18f801f0176 0x1c63d7875300e1 0x5a428586e7117d)) (q (w 0x10426c80710176 0x254a038c025063e 0x2ee4a58935029e 0x4435829d080d) (w 0x2c4fa816f0df2 0x2ec66481250012 0x1afc37281650226 0x138c191895b0a16))) (q (q (w 0x24ac26c8303138a 0x1c40ff80250cae 0x1ba05dc0410dde 0xc0c6648eb3045e) (w 0x54418f801f1256 0x1c410a80bb02ba 0x221401280710306 0x7444534025804a)) (q (w 0x1be12588ef11b2 0x3012038c17f09bd 0x21ac4c3858908a2 0x3160a986da8177) (w 0x314053806f0711 0x171c5cd8ba30572 0x1bcc43487830ef2 0x1e4c1b28b390cba)))) (q (q (q (w 0x1a041c68b5b071e 0x89c4ad86cb0606 0x25644a38041004a 0x1e0c3fa8a4880df) (w 0x2d6c03785f712b2 0x292a037c025071a 0x37c46fb869f1102 0x94340893100de)) (q (w 0xd545de406f8606 0x89c4ad8365122a 0x183400040c5804a 0x1bc06289031262) (w 0xe3c02089470f26 0x1be012822712b6 0xd945de854111b9 0x3544113895b071e))) (q (q (w 0x251c012806f02fe 0xf5c0928084818b 0x1e7c03887830a0e 0x941c6806f16b6) (w 0x2562012c0c512b2 0x3942037c0250e46 0x49409780090e96 0x8642828163004a)) (q (w 0x1bc0608931004a 0x253a012c041004a 0x37640318a27046a 0x180430680091206) (w 0x17ec01280e901f2 0x18e031890280df 0x1041af806f12b1 0x1be01280fd1262))))) (q (q (q (q (w 0xc0c32e40718e46 0x20cc2a389c911e6 0x1b2c06588271366 0x3f4050895b1262) (w 0x9407a88dd09b2 0x1bc03889470082 0x1bcc00a8822804b 0x251c28488dd032a)) (q (w 0x15ec2e88312802b 0x10624180250e12 0x54020819512ad 0x1044ab401591ba) (w 0x251a020c0150ea6 0x2cc400a80410eaa 0x31a434e4015804a 0x10628081330fca))) (q (q (w 0x14043a985e11c3d 0x1c02037c015127a 0x14041298619104a 0x1bc00a893d0de2) (w 0x31a407240718ba6 0x14040ff812d08be 0x14040938c68810b 0x3260988284818b)) (q (w 0x353446e82d5098d 0x9410c80c90012 0x5449e80c50a02 0x187c038890307da) (w 0x14040f989470bfe 0x255c00a893d0de2 0x1bc4ab407180de 0x13c406585f080df)))) (q (q (q (w 0x23cc096845f105e 0x1bc428080250da6 0x120c29d8015127a 0x1404026406f80de) (w 0x53404288f0809b 0x24f40378573009a 0x102026c071002a 0x13466988dd0416)) (q (w 0x10600a893d004a 0x1044a38487129d 0x5600a893d00e2 0x26d449e872d12b5) (w 0x2f547144015802a 0x10625681330542 0x24c44ad87491b59 0x54498404d802a))) (q (q (w 0x1be2d9893c802b 0x141c09984f10081 0x12b436c84b90de2 0x33e407d4041802a) (w 0x23cc004866f03ba 0x49409781691156 0x3dc2b381130256 0x141c36c820b170a)) (q (w 0x1c600a8cbd128e 0x294c2a08a99110d 0x186449e807111ba 0x13432b80250082) (w 0x5465e8947198a 0x943668b2480e3 0x251c241804d0e12 0x2e12042c015197a)))))) (q (q (q (q (q (w 0x21446e820b04be 0x141c0268e710c3e 0x24f2026c015198a 0x13402080710dde) (w 0x15cc2bd806e8083 0x5465e89470082 0x1b6410889568083 0x5602080150a0e)) (q (w 0x9a2010c0f70041 0x2d6c1e785450462 0x1060b38025065e 0xda41db8ddd12c1) (w 0x252c2428e29065e 0x100402088e1115e 0x16846cf8525099a 0x2f546b085730c62))) (q (q (w 0x10c00a80251ade 0x59c0e68219170a 0x117c32a80090262 0x2f3c69140418dea) (w 0x4c4020869f0d4e 0x226a020c6550012 0x9b448140439bbe 0x1be17882a2809b)) (q (w 0x21c33d8b5b0165 0x15040f18a8480e3 0x2ce06088bc810b 0x32646681fb0011) (w 0x8cc46c88690f7d 0x2272066c96d03f6 0x23da072c1e503a6 0x3ee47688eb0182)))) (q (q (q (w 0x2302094c1a70011 0x53653588ef03ae 0x53e0f481df1199 0x54647580c111d9) (w 0x13fc3df81d301f5 0x227207dc5050a12 0x233400481e500ca 0x24032889a82a7)) (q (w 0x4940a981d303b6 0x7340b18d0302d2 0x1bcc07287be82a7 0x59c19a84a700be) (w 0x3f4486809b0092 0x73418180fb02a6 0x22bc06088a28093 0x1efc0f2809b914a))) (q (q (w 0x1a7c37980c701fa 0x1f2401f83bf066a 0xe54095830300be 0x31e02484790786) (w 0x26ea072c4a30f65 0x79404d808d141e 0x57c39380fd0f7e 0x11e41ca840b018e)) (q (w 0x236024812b039a 0x79404d8d691375 0x141428484ff0f7e 0x4ac046890d0146) (w 0x244c27240498092 0x3d41e1879d1cfa 0x21f2046c0490256 0xfc76683350d3e))))) (q (q (q (q (w 0x3a063c3030f92 0x23dc47588ed1306 0x2454035809b03b6 0x13fc28282d7011a) (w 0x73402480f502c6 0x76c094400f9376 0x2207dc1cd11ee 0x4a61818b391116)) (q (w 0x1d2c04d81db02a1 0x4a407d8a4b00ca 0x4cc097812502aa 0x3e04681cd001e) (w 0x30447589c70f19 0x2344c2895b127a 0x14140af89db0266 0x3d40e6800f02d2))) (q (q (w 0x167c47b409b8092 0x5a408985090136 0x256c046800f02be 0x734024898501ea) (w 0x1794251892c801f 0x252c4c2895b0a0e 0x3c0e981df11b2 0x24f4095811311e6)) (q (w 0x373438a40498266 0x146c5e4895a811b 0x33411f858d0756 0x4cc0e981df1272) (w 0x258c02485f701f2 0x4bc0928009011a 0x26e0e6800f0256 0x12843cf8af1121d)))) (q (q (q (w 0x56c000877b11d6 0x26ac36180c912b6 0x23b447881e9102a 0x258c024809b11de) (w 0x49400485f7011a 0x44c099812b025e 0x12600781cd0606 0x29445381e511b1)) (q (w 0x7c4de881d09c2 0x73407c815f00ca 0x22032c049001e 0x1e7404dc0c71cfa) (w 0xe8a052c0f502be 0x252c064cb390de6 0x7944538d690222 0x12403280a511b2))) (q (q (w 0x33600783c3039a 0x176449c80e512b5 0x4444a540fb925a 0x3ec4f885010253) (w 0x3f4074800919da 0x79445380cd0196 0xc0c47780a511b2 0x12400783c3039a)) (q (w 0x3d446e40a580ca 0x44447040cd83d2 0x3240f881e90eca 0x3ee02480a5019a) (w 0x7c4455806b0221 0x33402481cd02be 0x24c0ba4111814a 0x23dc45780c7077e))))))) (q (q (q (q (q (q (w 0xc0c27d88d10222 0x58c0af81f1001e 0x29406680c9039a 0x22063c0fb0092) (w 0x1bd440e884b14a2 0x57c181805f1bc2 0x23202fc0c90f3a 0x3ec063805f0136)) (q (w 0x294066815f0f3a 0x12400783c3039a 0x1ac094405f80ca 0x236407a815f0192) (w 0x6a40e981df011a 0x734007804900be 0x21dc0e1819c801f 0xfc227404980f2))) (q (q (w 0x19600781a080bf 0x23644c81ef114d 0x26e0f581f11181 0x2442e8a171781) (w 0x3fc076886700fa 0xcd440e8ecd077a 0x252c37987830192 0x2cd442e40a58606)) (q (w 0xe6403e82651782 0x3b3407f899110ce 0x1e0c0648335103a 0x2940f788c90de6) (w 0x1940c681cd0606 0x3c04d808d029a 0x7c68f8330814b 0xc9403c8ecd10ce)))) (q (q (q (w 0x1bcc063c87d0646 0x23244c880091672 0x31a066c18d0606 0x2f2c59c86f301fe) (w 0x4d406681ef1296 0x26c04680a50276 0x3c0e68303029a 0x15840cf408d80ca)) (q (w 0x32742c8848f0926 0x2404980ff00f2 0x26e09a813b0562 0x203c03c87790151) (w 0x2f2c5bb81c501fe 0x2d7c2af86a90a52 0xefc049809b0662 0x3fc024409b8606))) (q (q (w 0x12604d88671796 0x23402481d711e5 0x12600788c5039a 0x264400488811375) (w 0x76c45a813b026a 0x3c46488991672 0x1240468065031a 0x2960f588aa8137)) (q (w 0x26ea024c0490136 0x32419a8991049a 0x29404dc8c90de6 0x1940c6800f0606) (w 0x26a052c049011a 0x1940c6800f0606 0x23ca04dc049011a 0x1fb4053807d1d9a))))) (q (q (q (q (w 0x2401f8045049a 0x3b407f81cd0786 0x17a054c86710ba 0xa5412883751746) (w 0x2a424a87510116 0xcd440e886710ba 0x2ce437987830192 0x2340e683c30606)) (q (w 0x26c0eb80a50092 0x2312024c06512b2 0x78446e400f801e 0x240a007c049001e) (w 0x23943ff40499c62 0x196357832880bf 0x26d2045c2091a39 0x943ce408d8f6e))) (q (q (w 0x29637389a68137 0x206a054c6e51051 0x1bb44d840c78dce 0x33658989b48193) (w 0x154207dcb3b1369 0x173c4da40ff841e 0x4a62d789b48223 0x26d209dc6ef0e49)) (q (w 0xc0c2e3414d8cda 0x54e377862a82a3 0x27220adc6f31991 0x1b041ac416b8a82) (w 0x5d61b9818082df 0xff20bfc6c3050d 0x15e43c3418180f2 0x6162ff869a8307)))) (q (q (q (w 0x4520c3c64b103d 0x1bac23b4115804a 0x65629d848a8317 0xde201cc0391369) (w 0x80c0d1419d8dde 0x68e1858a50833f 0x4f20d3c1d90a7d 0x12b40a1413d8132)) (q (w 0x6b630b89028287 0x240a0e1c2e91205 0xbb448141c585d6 0x74e117890283a3) (w 0x240a0ebc2dd1205 0xbd448141db85e6 0x79630a890283c3 0x240a0f5c6131205))) (q (q (w 0xb8448141f385ee 0x83e16f890283f7 0x240a117c2611205 0x1a4481406b80d6) (w 0x19e033890280d3 0x240a030c0611205 0x98c48142338466 0x8e61248902846b)) (q (w 0x240a118c2311205 0x99c4814237846e 0x8fe12e89028477 0x240a124c24d1205) (w 0x9a4481424d84d6 0x97e137890284bb 0x902128c25304a1 0x94c17d424184a6)))))) (q (q (q (q (q (w 0x94e129861884c3 0x212a05dc6ed0175 0x1b5c70e4263887a 0x99e124800884cb) (w 0x3502134cb5b0d21 0x26cc25f875f0632 0x1162135c3ed0a76 0x2bba136c1ad0a12)) (q (w 0x9c61a0826f835a 0xf6c142c2390705 0xa1e09f83b9065e 0x22146c1ad0e05) (w 0x1f42147c0690cc6 0x19c05842958dea 0x99a03dc07b038a 0x1bcc14b832f15f6))) (q (q (w 0x5449142978db2 0x9ea15ac8c5053b 0x12da15cc1d103f6 0x8d60348063046a) (w 0x1b8c00f801d08a5 0x2c401d80ac803f 0xb643128ce28077 0x1da441687c50a96)) (q (w 0x1a442940ad8f86 0xb3e09289d4859b 0xb5624087c90011 0x1ef416a800b0235) (w 0x16345ce8c37074a 0xb5610c8505059e 0x2c411c807d04d1 0x22f2134c1db04ba)))) (q (q (q (w 0x2b216bc8cb0032 0x10cc23e837b00aa 0x189c4f686950e36 0x181c1a1833f0d8e) (w 0x2202ac7090e1a 0xb6624080ad80c6 0x6ac56882d5128d 0x1ef408d80550826)) (q (w 0xebc1d6870d1246 0x1fe441c88630756 0x25e44ba898708ba 0x21cc49887091792) (w 0x1634436886b10ea 0x23cc159800112b6 0x1bac3638dd9017e 0x15624c84d90cae))) (q (q (w 0x1c845d587e514bd 0x10603180408237 0x6ae1248141065d 0x12b46918d610601) (w 0x5dc2f742b38dea 0x9960f2826482ef 0xaca16ac1010cf9 0x56c00442b38266)) (q (w 0x1e7a16ec6bb0962 0x1a473b42df8466 0xba66738d2285c3 0x1b9c2688a590645) (w 0xc256804085d7 0x97c18482b88007 0x369412a4041852a 0x366212ac0ab052a))))) (q (q (q (q (w 0x8cc18f42b983ca 0xb7426942ed81f2 0x21c459c80fd0f3e 0x2f3c69f800885bb) (w 0x414014886885df 0xba625682e88053 0x198c19982b704a1 0xb7215bc30b0272)) (q (w 0x1c7412f42f38bee 0x1e7a17ac32f066a 0x1ae448b42f78d72 0xbf611b800885f7) (w 0x22180c06b02bd 0x18c034823b0b32 0xc6642387e68477 0x93217ac2f50099))) (q (q (w 0xa6a18ec3310522 0x10343f5423f847e 0xa842b7854f0e0e 0x279c22583350492) (w 0x2d6c043863900de 0x4cc37a81e107ba 0x21e0f08a4c80df 0xe34340823902a1)) (q (w 0x2db46d2846a864f 0x1a40ae828f0012 0x8fc037415d80c6 0x21c11c8bfb005a) (w 0x1cba016c6f50266 0x1ad43538b5b0796 0xb419a8b7f04ba 0x2edc09986f502ba)))) (q (q (q (w 0x4448d402d83c2 0x7ac35c85f280df 0xb3c16682d8847f 0x22166c5050432) (w 0x29a167c06300d2 0x97c14c84651666 0x29e03581c50ae2 0xb3a11ac23502cd)) (q (w 0x74c42c42d98616 0x49407482788653 0x924030825c86b3 0x9240a084a686bf) (w 0x1b841cd83288283 0x34c25e800c8653 0x34e1408e7a801b 0x2bc03f8091085d))) (q (q (w 0x17c18f403b8076 0x2461058a6280bf 0x972140c3151001 0x227218ac32b0522) (w 0x10c2195c1ed03b2 0x39cc465436383b6 0x30449e43699166 0xf8c0eb81ba86eb)) (q (w 0x48c16741bb8426 0xc14190412382d2 0x1f40e280b08643 0x268c18741c583ee) (w 0x4cc42541f7871e 0xe0601288c286f3 0x24821c6c36b1879 0x19c00443818702)))))))) (q (q (q (q (q (q (q (w 0x13ec159406180c2 0x234c0ea88e88567 0xcfc491414f829e 0xe562c088f28723) (w 0xee40e4439b9522 0x15cc1cd8c6d0266 0x72636386eb15a2 0xd8c058829916b5)) (q (w 0x22b403581db04d2 0x2a4447a85811bbe 0x82c0e4895f072e 0x1be443a88390722) (w 0x24c20e4c6c70dd6 0x120c2db82698a76 0x1bac37c88751072 0x197c3328c5e8533))) (q (q (w 0x14ec384864d0723 0x145c14c893304d6 0x21d44bc88390392 0x1b1c37586f910da) (w 0x325412e41c98a2a 0x237214cc6a7059e 0xe76498839b8a7a 0x1b1c37584831942)) (q (w 0xede20683f6873f 0x3642b988f50062 0x38457489c90c9a 0x10b449988df0a7a) (w 0x20e443689b30966 0x1b1c37586f910ea 0x22ca0e4c1c9073e 0x14f445a88cb1522)))) (q (q (q (w 0x2b4465085810a76 0x22f446386eb0906 0x168c21684970392 0xecc27a41c98d8e) (w 0xece37a84090492 0xb3c21084031025 0xe54568405180a2 0x71a1cac6c70dd6)) (q (w 0x26403983b5032e 0x17740798009027a 0x4b40d982cf0133 0xcfc31e8923072a) (w 0x160429585730b46 0x1bac56884831942 0x249209ec8c50d8e 0x6cc167833f0132))) (q (q (w 0x1b1c2d18ca10a56 0x4b40fa85730dd6 0x93a04cc58111ea 0x11bc090806b038a) (w 0x160447a812d0132 0x39c0bb40998ae6 0x1e400484b5024e 0x2c404b807d04f6)) (q (w 0x24940ed803b015e 0x4840358209067e 0x20e404c85b508de 0x24cc4638da110ea) (w 0x76c057403b827a 0x1ac0fe8095124a 0x11bc09088f5067e 0x237c29e8ca11392))))) (q (q (q (q (w 0x20e41cf8933118e 0xec37586f910ea 0xee36381c9085e 0x25e07983b30011) (w 0x6aa01dc3450075 0x298449180998772 0x6cc16789230bba 0xcfc2958573072a)) (q (w 0x1bac56884831942 0x298209ec8c50d8e 0xcfc49285dd0132 0x6cc16788f5118e) (w 0x231c3638ca10a56 0x160447a85730dd6 0x76c19f892482ef 0x1ac03f81978162))) (q (q (w 0x7d40bb846f0242 0x5de463858111ea 0x1ac03f8209032d 0x5dc2da846f0242) (w 0x231c6d088751072 0xd1401d813d1266 0x24c5fd8d7e80ff 0x76c05880af0102)) (q (w 0xcfc03581fd124a 0x257c237812111ea 0x14f47398ca11392 0xe7c49988c711be) (w 0x1bac37c88751072 0xd1403f803b0d8e 0x274404b815e8077 0x6cc217812d031a)))) (q (q (q (w 0x15cc47489291522 0x160431e853b0a56 0x2063a6808680ff 0x89411886530169) (w 0x51c0e880830546 0x30e431b82d30716 0x195c474892900fe 0x1b1c37586f910da)) (q (w 0x160429d863d0ae6 0x2041438c6c80ff 0x14403f408383c2 0x3419f863d0106) (w 0x15ac61387f9084e 0x15cc37c88751072 0x328429d85810afe 0x4da03fc6eb0d8e))) (q (q (w 0x25bc15d827b01ce 0x228403581f3038a 0x21e0c68a2d11d2 0x130c34983910105) (w 0x25e44d986571a82 0x1b1c37586f910da 0x1e417c40838afe 0x17740af889d1486)) (q (w 0x272049c18d145a 0x290c0d981710ada 0x1ac03482cf113a 0x20404180cb0126) (w 0xce4018833f010e 0x21b44d985a318ee 0x21d441c856b184e 0x15cc36386eb0df2)))))) (q (q (q (q (q (w 0x28b42d2846f0afe 0x16040c6807f090a 0x1fe0fc828680d3 0x22d419f88bb03c2) (w 0x1a601d858100d2 0xd7c02081eb0489 0x2134073800904ce 0x1060f9820900d6)) (q (w 0x7cc058807900fa 0x20e450806b0412 0x57c0cd8b5b06c5 0xbe403c807d1486) (w 0x82c04088b100d6 0x16d4237808300fb 0x1bac37c88751072 0x2ea42ed40838d8e))) (q (q (w 0x187446183a507da 0xe5c6e789e508ce 0x22ec44c88cb0e9a 0x14ac0ca833f0106) (w 0x16d42d8848508e2 0x25cc01d865700d2 0x20e4435898710da 0x1b1c37586f910ea)) (q (w 0x20e0f0828680d3 0x23ac0fa833f1236 0x57a049c8bd0b02 0xe9409983630336) (w 0x246c040893712d6 0x8240f980b1067e 0x11bc24288a300d6 0x1a445e80930b6a)))) (q (q (q (w 0x21ac43a89871072 0xec36386eb0df2 0x15544664069868a 0xd429e88d31166) (w 0x20e42c085b7067e 0xeda049cda110ea 0x7f405784a1012a 0x23a4552806b03e6)) (q (w 0x227204bc8d31142 0x26cc04b85550a6a 0x294c466409790da 0x1945bf409d91f2) (w 0xee40bc8095081a 0x7fc458806b015e 0x1c24135839080cb 0x15fc6d0886d12f2))) (q (q (w 0x78403240958aee 0x25e404b809d1252 0x1962c0857310da 0x22ec44c874d0505) (w 0x25403288cb116a 0x169419c8031067e 0x31dc049846f090a 0x15ac43689b30cae)) (q (w 0x15fc6d088751072 0x19601d80690b02 0x2bc26282bd07c9 0x7cc049c2150e9a) (w 0x226c46988e300d6 0x121423881951166 0x2ba42d8833f08de 0x21d441c80650b6a))))) (q (q (q (q (w 0x1a401d86571b42 0x15541f54065868a 0x294c49b858111d6 0x1bac37c886d12f2) (w 0x246a04ac8d50d8e 0x1ac0f9833f0126 0x16d423784851146 0x24dc43a8839012a)) (q (w 0x1be4436897914a6 0xa9446a86c70dd6 0xee034803b00ca 0x1ac0458a5f1099) (w 0x24079884c80cb 0x6ac199830b059e 0x19445540698dea 0xc400440658492))) (q (q (w 0x32c07380f301b2 0x198c14c40318d8e 0xe4c3ed8065052a 0x7744918b5b0386) (w 0x96429585a30dee 0x169c0e6813300d2 0x24e375886b130e 0x47432581af16b5)) (q (w 0x1c4404988f511d2 0x1a41d2873f0e82 0x14e429681cd0266 0x261c375803b0b4e) (w 0xc5a049cda110d6 0x1d04492827d0e22 0xe941dc8ecd0e7e 0x734049812d00d2)))) (q (q (q (w 0x169c29c852d067e 0x368443589870dd6 0x22c02040938076 0x4cc03488a116ae) (w 0x1060e688e903ba 0x22c45ad8675014d 0x4cc0348aab00fa 0x10404088f903ba)) (q (w 0x2ab2045c53b039a 0xe941df82c912e2 0x4b4494806904b2 0xe94760841a812b) (w 0x254034800d097a 0x734045812d0106 0x261c43689b30dd6 0x368443a87f910d6))) (q (q (w 0x169c2d5852b067e 0x24c29c853b0076 0x146028884c801b 0x20e0e685730b52) (w 0x484492806b1209 0x1040d480868117 0x7843c7807c8083 0x1214241808b0082)) (q (w 0xc404185ad08de 0x1fe443689b3039a 0x368443a88390c9a 0x3619f803b001a) (w 0x2312018c13f1169 0x364988345001a 0xf6c020c23917f5 0xb1c206407d96fe))))))) (q (q (q (q (q (w 0x14c49183b91156 0x12841fb84030842 0x32c4b484c301b2 0x1fe443689b300a2) (w 0x4fc36386f910ea 0x144c4c684ee80a3 0x1bdc479813f00a2 0x21b44d981cd0b46)) (q (w 0x15cc36386eb0df2 0x16a437a85810afe 0x3401d833f0b4e 0x25c418589fe80a3) (w 0x32c01184c3021e 0x4cc035884d0162 0x2edc46340238dea 0x76c01183690107))) (q (q (w 0x26cc0e6824b029e 0x11bc435898710da 0x1be443a88390b5a 0x8a043c6c70dd6) (w 0x8e450892503e6 0x1e3c1ed8bfb019d 0x2413d81c300f6 0x2dfc18583090472)) (q (w 0x8c1dc81790132 0x21ac4c3886d1366 0x120c043848508de 0x20e40e6839b0b5a) (w 0x1b1c37586f910ea 0xec006833f00a2 0xda404188ba8047 0xe6c2d684830046)))) (q (q (q (w 0x21d441c81cd067e 0xec00686eb0df2 0x1062011c0510d8e 0x26437a813f0d76) (w 0x2b9428988cd02f2 0x8c0a281d903c6 0x3401d85a30dee 0x24dc1dc807c8047)) (q (w 0x21b40ed897914a6 0x22f4475891b1146 0x7540f481e70df2 0x8c46a86eb03c6) (w 0x1b1c01d81cd001a 0x21341248a60801b 0x256a011c6f505ea 0x2d6c0e18b8f0b82))) (q (q (w 0x4cc491820b00d2 0x256a01dc00d0a76 0x16046ec8c1d0102 0x1a41d283b911e6) (w 0xec09989230416 0xcfc46286eb001a 0x23cc0ee80648077 0x1a4031828f0772)) (q (w 0xcfc09989230046 0xec0e6800d0bf6 0xb2011c345118a 0xb642b8402d8e9a) (w 0x13dc479822502f2 0xb44ad8cd306f6 0x168c46e853d01c2 0x23146ec81e10bf6))))) (q (q (w 0x34011833f1246 0x82c1ed400d868a 0x3600689308047 0x27b2016c2ad0761) (w 0xee2c0876f053e 0x27b46378649055d 0x1cd413e861d1cd6 0xc2411c838b04f6)) (q (w 0xe94199832f0d6a 0x1242028c3a9074e 0x4cc01840638afe 0x29841d98d728063) (w 0x1234702859b085e 0xefc1de838b06b6 0x19654881f500d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,65289927318514504312086568),(6,7933054781343073214504),(7,4362502177),(8,16980385985),(10,16711688345),(11,10268893214),(12,139102516093015),(15,70126147137343280271925381),(16,1099002018432000153),(17,7121298999746992775321),(18,12953264180),(19,1157564208629350464),(20,1121514519010517044),(22,4095465449378181120030),(23,14093861977996673802271),(24,118207633670168),(25,37783433354946641343717405),(26,1135023664799686749),(27,436884902009806879),(28,436896998315434016),(29,63473172392118194394787354735821553695),(32,1139516821281759272),(33,106391228158810043718033436),(35,1630351),(36,1139547611433148456),(37,14564253847),(38,1044926384022028328),(39,1693419988264558693),(40,12706362070637427847441288368783803115377294014172314485456928),(42,711635269162033205),(44,16979255381),(46,1139529467276009619),(47,6936714435726596800540),(48,80274080735272),(49,4169401053807980822560),(50,42540427909024749515416531497525624872),(51,79723788017704),(53,84122371432488),(55,1139534415010627648),(56,633901773749088908125840875708),(57,131956429430928),(58,1860038328989499414),(59,14315015698960621871108),(63,7932969243190884540456),(66,309521886338924833163572387865),(68,8892375591354717569198),(70,436896998315261972),(71,12885893145),(72,7969862720892540354693),(76,968380033428152360),(77,950343644082241588),(79,1108002616389042228),(80,16980295892),(81,1013428674085724308),(82,8117540287063797243956),(84,1031430429486719028),(85,999917878962176153),(86,689131016531509288),(89,8301989679861305368600),(91,10201079861),(92,77380587606836832525320352),(93,513186355233304162831863096140389530853446),(94,10134659209),(95,16980295801),(96,123703179010133),(97,12101532540045590077457),(98,136903627317395),(99,990910679572586548),(100,206716307021911),(102,436896998315573301),(105,13577312602188096708653),(110,1139543211641413684),(113,2535593383625649680657895987085334),(114,4612077878328575631380),(116,84122639949876),(118,86321663205428),(119,117108525670534),(120,117107988783156),(122,86321931657268),(124,84122639835188),(125,391859900852183065),(126,117108257234996),(127,140750441652369),(129,117108525670452),(130,117107988668468),(131,702645114753835061),(133,139104865656919),(134,609134207144267341509550129302),(135,7822122130718134927413),(136,3579091736499086163988),(138,8302025743848870977588),(140,1139543209829343284),(141,7969961801733878522006),(143,1589875678131183638),(144,131951059804241),(145,65287897933450026016735272),(148,3579082729299831341076),(157,1720443783441211439),(160,118206560108584),(161,64383085132130422925344820),(164,1029997548335838108322143698969),(166,4353868498393769435161),(168,1107991622749306932),(169,1720443783642538031),(171,4612231011163414650942),(173,9187451424093672472711),(174,968362440839471144),(176,609131789255712080813857357972),(181,1585335794820964381),(183,563016481257619550),(185,1585320401322909713),(186,73751042726502088359551037),(188,118210453455007),(189,9335016377178527694912),(190,309521583664748079435978539033),(191,126035128925836255146295341),(192,547233879785268492816664821893),(193,3837359664329499344904),(194,15385147569556373020732),(195,4612194986215491715130),(196,4503234730088753546258102210412686),(197,13909408048058460839965),(199,1121515609998917656),(201,436884901539864605),(206,3579082729298287919126),(207,544751954929949145337651363976),(208,10201538625),(209,519992851986641166471959576723),(211,2535593389368748322620184807596057),(214,136905372803112),(216,33551012250551835888664620),(218,3557105689),(219,563003284097769503),(220,1108003717578432564),(221,9445746381771072839720),(225,106114751766568),(229,37783101282029215551029279),(232,132503030833192),(233,95118829191208),(235,106114751782952),(237,106114751537192),(240,132504104607784),(242,136904835899432),(245,132506789388328),(249,132503030603816),(251,1031430428077113396),(253,132503030849576),(258,7895918115861831000198),(259,132506252222623),(263,97318524297256),(264,1121530463808848065),(267,954846689523933237),(270,136905372737751),(275,139101174472756),(278,59156568563266547544185103954687098884),(279,128104984272936),(280,125905692565544),(281,90718635196456),(282,74357535061903533606617128),(283,125905155432488),(284,11745419304),(285,9003060530805272379432),(286,125905155432500),(287,8892393618947298459688),(288,1026915284114505769),(289,1843241),(291,954848893111279751),(292,11208286248),(294,1044931881714614312),(296,95668719894569),(297,131957033566249),(298,75264192533156598463742105),(299,864796144500588702),(300,1720513056432111710),(301,34155881083312062117453853),(302,792724804889280552),(303,1044931881714384936),(304,8855301943827497320489),(305,1108011415367761972),(306,1121522215726293032),(308,116556621946973),(310,1121528813467148328),(311,1121528812796551208),(312,9187564034429347602457),(313,139104932995112),(316,9076897068137361604660),(319,139104932864215),(320,12544222867120810598453),(322,869298643139797032),(325,30528956027997583424258065),(326,1153058409979510824),(328,12819341489),(329,30528956027997584028368913),(330,118209446723737),(331,75567051163834215077806120),(333,1153054011328667813),(334,16711360576),(336,118211795427462),(339,13577312604388730609711),(340,66498779238544706290983045),(341,9150287705672744869909),(345,118211795730585),(346,16710631448),(347,1108003715699228713),(348,136904567357480),(351,1121531562515169320),(352,106692315775973391331721252),(357,1153027620096835743),(358,1013427027099983912),(359,84122438541352),(360,3547457),(362,9187478466036428415125),(363,5608368711287790272536),(365,136903762026520),(366,9187451443335125827636),(367,959350842195345448),(368,7969952790685863157800),(369,1121518367771648213),(370,8892344059559652221088),(371,972865491113812104),(372,9076770979996406825094),(373,63142711327683824632551664821409316916),(374,846760851511083048),(375,74356907868130566590316676),(377,9187509991783575789620),(378,9076843010648181899304),(379,1031441422924283944),(381,125904013918248),(382,1031415034176127016),(383,5111761501465224958596606862622853),(384,5903647236803349585960),(385,1466420),(386,12550823988),(387,12013690932),(390,9187491975735597891741),(391,1031427678694064180),(392,37222724788103240020365959704943403144),(393,4612194978517433884692),(394,7047507506656709771304),(396,1607853794032132156),(397,20771662180297450013018200686637498397),(398,74357498046828092725690408),(399,103365100077108),(400,1098981675722113076),(401,1098981675118002228),(402,1098976176620339252),(403,1107991623889223720),(404,139099831173160),(405,711647912471568409),(406,140754200231988),(407,12752044182),(411,95118292983860),(426,15301812329),(428,9076897068137562923060),(431,792723704102576168),(432,1842040971433844782),(442,123709420413013),(444,1108003718585065524),(447,7707625170970856638685789620125724),(448,1026875694917255192),(449,106115557081245),(450,14020088505353087230043),(451,103916399468596),(452,37783211944482009554321440),(454,14020088509750529450037),(455,106115556941876),(460,125905692500020),(462,116558702321757),(464,7084410015748688412725),(465,1108019658819272756),(472,2361467000100271521822),(482,139103053717710),(484,1008911876090142745),(486,37783211921961261162004511),(488,125906698272808),(496,30528956027997586645581844),(503,125358352932996),(504,1031441424602669108),(505,4612140935321771155488),(506,83569326497816),(520,4612122919271846379549),(523,15348164000619709521991),(526,9445746381770133455005),(527,1585320401322631193),(530,34156249986664490223484972),(531,224306412503116),(537,940940819941250617650820399181),(538,14020088513050675093573),(539,37783433323425292444385340),(541,633899657944414621041109123248),(542,125907034955828),(543,76171514123198172359172303),(544,9039760383413524357277),(546,436896997912608790),(547,7859258839083149664308),(548,14362288247),(554,1720443785253085255),(556,1121528813937500376),(557,1031442525120921652),(561,4612235513112969232461),(569,15348200035464847679556),(580,12987016787981905371153),(589,1139528367697559616),(590,1026939476591665204),(591,1720443784515035223),(595,118208641286196),(597,6936876266711109390381517308608516),(599,517249969361711969283114605550971835072558),(607,15385052987366524493860),(608,1531274456545656852),(612,287231408959917638049996210196),(615,990910679573102740),(618,37783101282028117180194845),(619,1008889885857685557),(621,4612194980716322463769),(622,29319919527919614054105110),(624,783716505653289012),(628,37783396506503286492659741),(630,999917878962077846),(633,13577366650332836798481),(635,37782326446705681499455508),(652,9187586566722411831348),(654,126035128804232467466305562),(657,1121531563320582337),(659,136905372770497),(664,35666890756857257301090326),(673,4501537032073648807967),(678,9335137996365948010660),(681,4316975014095111045152),(684,954848893110493205),(690,117110606028852),(696,1044931881580167208),(698,30528955996469639669587993),(707,224306748031007),(709,366468035024979071254777266228),(711,391859901187727385),(713,1080932088410931287),(714,136904298897532),(715,123709488275615),(716,1098968479300739124),(729,122060220833945),(733,563012082607030357),(740,9445818439364976550033),(741,14056873898312282120217),(746,1121514517668708511),(748,1139533865390080096),(751,1004404982089474194),(754,4612077876679308206102),(755,139104932864213),(756,1121528811319713949),(758,15385147569556373020724),(761,1062977070777794724),(762,1531279404482338836),(763,125904350126132),(764,4422080338314117699579800034803847),(769,1116971880478351369),(772,1153054008711315508),(773,85772108308513),(775,113945760035719670531948623),(776,1585320400517324825),(784,34156176249234388490338350),(790,33853944789819433645621292),(791,9113736533434378256436),(792,123160269267102),(793,36573732722546268940443680),(799,1153058410180812953),(807,1860047125753815062),(813,4612231011163414650909),(815,1711436585998581852),(816,864774699459543081),(819,5829873742162616893465),(820,12618104421206980812825),(821,5756068781163868618805),(827,76171514195257415664574656),(831,7748189989271539518900845339451422),(832,106115557081140),(833,1134990677303009321),(834,309517654471344368206515503124),(836,309520979644560129890420490272),(839,309521584181342492338932195357),(859,1121518367436087502),(860,125905154768936),(862,9187455935386055524416),(872,1585320400987480096),(878,37783433390982036237852701),(879,7822284264151601283133),(880,16980549684),(882,16443547700),(883,16443416628),(884,106114013454489),(897,140754200363224),(898,4132570621552836050990),(902,14020088513050473570349),(903,9150598488138068787264),(912,972895727750684820),(917,107599010140684363212816420),(921,12618009843414641926169),(924,1116976278525190197),(925,1008925627905638425),(926,3579060207452061687830),(929,117110941655092),(931,972861642084778116),(935,7969952790684990742580),(944,869298093987987615),(945,12885336089),(949,222652312633348),(950,1107994920008982580),(951,1720439935351611423),(952,116009483796532),(954,15385147558010427047996),(955,1540295400501207062),(959,14094852772111974023247),(961,136901949571124),(965,9335178530961013309619),(967,477898053803740949862660423772),(968,12617996332615759814681),(969,954848891298914397),(971,2393611568569050449391102418223124),(972,9445746381770133438623),(973,3547417),(975,117108995465268),(976,37782510914157413711216669),(978,3547421),(980,1540278906819698713),(982,1535780805421555737),(983,1121499673254854708),(985,4612068869480053448724),(986,37783285817035493875367996),(988,75263528333241715897958452),(989,213861052039244),(991,9150598488138068492316),(995,9187559531922454118424),(996,12751806599),(997,222657145061452),(998,123709286195287),(999,123709421158521),(1002,3252537),(1004,3350841),(1006,4612194980717128245333),(1008,106114013454471),(1009,136901815214132),(1012,4612122919271846354961),(1015,702645108310614044),(1016,864774695634247721),(1018,136901949448244),(1019,125358553669749),(1021,124826092304153396034289690),(1022,4132570611106133164076),(1025,1121517267924459716),(1026,959372834509135924),(1027,9445854489604888641688),(1028,1032479775533247790653549084724),(1029,117108659953811),(1031,1031422181135917108),(1032,37783433354946641343520793),(1034,117658348167263),(1035,15938549880221713530900),(1036,135255970693295),(1038,135251675496500),(1051,1098981675117879348),(1052,3514721),(1053,1153027619291390109),(1056,633901773896676373164203933900),(1057,126034501659974905484714052),(1058,37782068079683264107937804),(1060,972894628239057032),(1063,134698496884788),(1066,117108257235078),(1068,134153036398644),(1069,4132570614954423861292),(1072,1139548705977974836),(1073,3481969),(1074,139098758094900),(1075,103915527053364),(1076,136900204724276),(1079,140754200363060),(1080,136904768684084),(1084,7969952822025031721012),(1086,1098976177224319028),(1087,139100905914420),(1096,968361341596360756),(1097,1032498816114906718314271637556),(1099,139104932790465),(1103,134698496589876),(1115,139101174136884),(1116,139101174267956),(1119,134153036267572),(1127,118210453299252),(1128,959364588843016244),(1138,117107988676660),(1150,10200981545),(1155,968358592548855860),(1156,1031422181739896884),(1157,1153058408234164276),(1158,84122639843380),(1181,1121513416210751540),(1185,7969961801733610037300),(1202,84122438606985),(1205,1720443785051881534),(1208,210013029818430),(1209,3416421),(1210,3383639),(1211,37783396506503287298236468),(1212,3416445),(1213,76473745677185417554870324),(1214,309521886338974382107604516944),(1215,309521886338974382107604516896),(1216,37783433323428041827393568),(1218,139098758258740),(1219,3383679),(1223,309520072839564499569741529136),(1224,5608481308422950846488),(1225,8855121764102300934165),(1227,1085491218207735860),(1229,106115691282591),(1231,139098758209588),(1232,1121520016703365172),(1233,86321663098932),(1236,609136927227194823644244287638),(1238,36876591425296876916408352),(1239,4058720597062372016160),(1240,206716307161189),(1241,3416405),(1242,8322211925),(1243,1107989973616132246),(1247,1720443785052012638),(1248,1139547611433017560),(1249,3449173),(1251,1026937271394050132),(1254,73752887684684618646315140),(1257,869283249036443676),(1262,999917878961823879),(1264,9002970472558433034292),(1265,1031430428681224244),(1268,139104663568468),(1270,3320765255823988736044),(1271,1720443782971269151),(1288,77380587606836832189685934),(1297,9297843613625530097688),(1306,972895727750684808),(1308,1139547611097399511),(1313,118207768879236),(1317,10268893316),(1321,1711436584387518493),(1322,1711436585662906428),(1337,31435650401713008196976648),(1346,309521886338924839761984585760),(1351,1535784652907249672),(1368,1585329197751697440),(1369,309521886338924840862301519904),(1371,12987016787982039646225),(1380,31435650392705808942235656),(1384,36574359997423613681319968),(1390,14429642884),(1392,1139547611433074881),(1394,864776896871931929),(1397,12987070831177568067609),(1399,136904768676053),(1400,108312969494662),(1402,9076770979996205498463),(1403,29319919505397767626555414),(1412,9335025395928627650713),(1414,7969709596305985249416),(1422,96718234826099057001496593),(1429,138548934615101),(1430,1121500772766572697),(1436,16712114228),(1440,7822122132367738052740),(1445,10201538601),(1449,10201079849),(1450,1153058410315129045),(1451,105565935476894),(1453,12953575596),(1455,16443228326),(1456,1121530462735098049),(1459,37783433377473435774976036),(1464,118207634522244),(1469,87421309042820),(1472,135253286338695),(1477,1135032458745126981),(1479,1153027619291398301),(1486,1720443782971244575),(1493,972865490711134341),(1499,139104395731104),(1502,563016480854868028),(1508,563016480854884414),(1518,14363033683),(1533,139101174472878),(1542,12544240884268098887705),(1545,140754200223957),(1550,37783285731459404239716384),(1556,287231409033736142290602426388),(1563,1720439935150284831),(1565,1711436585461653564),(1567,14020088509750529450013),(1568,1711436585461653596),(1587,73752887684684622807072900),(1594,37783211944482007742152735),(1595,217709812637772),(1596,35062427860559644097486873),(1597,1121517267924459668),(1600,132504104681649),(1614,7674638256168252850309),(1617,1697910392141611040),(1619,309521886338974382107604000793),(1620,1121528813937426625),(1624,292188911514711338583723286548),(1630,136904298897601),(1633,74357239914028590622204041),(1634,136904768659609),(1638,2535581006341135292622127065735221),(1639,292183169190877664491052728342),(1641,563003283292282909),(1646,1139547611432943809),(1658,7969961801733609947271),(1659,547205164254908449564951576598),(1666,20771581045703950444968154482511970326),(1677,1139547611433148645),(1680,1720443783441211454),(1681,9076770979996407218326),(1682,36876591366748432358686752),(1684,1139547609352544449),(1685,1720437186371412047),(1687,6936876266711220201467943093215236),(1688,140754200461544),(1696,1531279404817883156),(1698,37783285731457754636484630),(1700,9003002018649834406021),(1701,9187469459386929922181),(1705,12544222866020157857817),(1711,9445746381771073093791),(1712,9076770979996205965462),(1722,1121518367436087431),(1726,1139528917520195737),(1742,1153058410315030681),(1743,1008928926910234782),(1758,707149264137109638),(1759,1121528813736091801),(1767,9335137998564367016093),(1772,16107118697),(1775,1585320401456848913),(1779,596759038729728526199278665860),(1803,1153058409375604949),(1806,1121530463204860057),(1817,9224480056518830080178),(1837,131956697145449),(1838,14094852763865636397081),(1844,977398225181523992),(1852,116561924366473),(1873,104464746012807),(1881,1107991623152009366),(1885,786473),(1892,1720439935150301243),(1894,12819202207),(1900,1013398437112283152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3140fa82cf05cd 0xcf4462850100d3 0x18c212407b91e6 0x26bc1b7836700c7) (w 0x1ec2c0803703be 0x1ee24185390a5a 0xf1c1d5803100a1 0x14b429586d500f6)) (q (w 0x120c19e86f50a72 0x196099806480a3 0xd9c1d58063135d 0x160401b81df06de) (w 0x23243ae806511ee 0xf0c295848300a2 0xcf429c852d0b46 0x1bc4024403792ae))) (q (q (w 0x18e35a878a80a3 0xde01b805112b1 0x1b542fd8e1d016d 0xde498803712b2) (w 0xde01b8d7d016d 0x14626c833d1cd1 0x19615981c11469 0x16ca028c0511269)) (q (w 0x23dc07582cf00ca 0x14426887390326 0x24d425689e911c2 0xdc29588e10a7a) (w 0x19601b839c80a3 0x1ee335810705d1 0x18c40b381c10565 0xb3c00484010262)))) (q (q (q (w 0x352c03d826501d6 0xb8c40184f918f6 0x1443788065095a 0xde2d1852b006e) (w 0x7d4268869f02c1 0x232473480f7025a 0x23dc19e84ad09b2 0x1504470852b036e)) (q (w 0xdc4b0853b126a 0xf0c2d1867680a3 0x1f60f286fc80cb 0x19413440818dae) (w 0xdc4ad803700a2 0x22f40c7806880cb 0x9bc01a88eb067a 0x14401b84d9036e))) (q (q (w 0x26da034c53b00ca 0x1a9c12a40839d9a 0x22e38080878d4a 0x1bc419e88cb0a02) (w 0x1440328069035a 0x231201bc33b006e 0x1ea028c8dd01ee 0x12b427c8c7b1a96)) (q (w 0x1c15b40658de2 0x21c70e40078de2 0xdc4a340698a02 0x5a40988dbc80f7) (w 0x83406282cf02ce 0x1ec27e833b016e 0x21e032821680f7 0x24e26b827f12b5))))) (q (q (q (q (w 0x24c04ac54711b9 0x1ec01b852b010e 0x16f41678cf4810f 0x352c6ce80eb0012) (w 0x1bc425682e318f6 0xcec49880938a02 0x2544ad4097928e 0x21c04b894704fe)) (q (w 0xde01b852b00f6 0x13fc10681330235 0x21e5ab83a080f7 0x230201bc03712b1) (w 0x9c445d4097836a 0x2743a98c12813b 0x32a41a081ac813b 0xdc04e891b117a))) (q (q (w 0x247c29d8928813b 0x2be3a9828c814f 0x2bc341853b012d 0xdc51c809d014e) (w 0x1bc43f88048813b 0x2d61a0818e8163 0x1bc41cb80711b9d 0x2d429e87ee80e3)) (q (w 0x136401b802700e2 0x2c402480970a56 0x9e04e86f1006e 0x2d2038c0a71235) (w 0x14ec34140a789b2 0x2740138097014e 0x142ef81a4812f 0x15c4036801d0036)))) (q (q (q (w 0x9dc1c9829b0492 0x1607f8eb3066a 0x78429580350bd2 0x1bc40d686fd0d4e) (w 0x784002401b8ea6 0x256c2a388d90bd2 0x1bf4353801b125a 0x1c43a98097035a)) (q (w 0x27427c84e7004e 0x1637880370a56 0x24c44a3853b12b5 0x1417180270037) (w 0x337449140058a56 0x9e378803709f2 0x1b54378834100f9 0x1b601b89230e92))) (q (q (w 0x1ad419780410e61 0x1b542ea83b9027e 0x15c539407d8e92 0x23cc455858107da) (w 0x2e424181cd129e 0x1bf42fd839701fe 0x255c46e86d50e92 0x14f4378852b00fa)) (q (w 0x248c03683411262 0x231401b8005004e 0x19dc0384027928e 0x264318406d806e) (w 0x3bc47e82bf0802 0x13e463d8d4b00ca 0x14ac25682e31006 0x14013806d0de2)))))) (q (q (q (q (q (w 0x257c29d8932800b 0x1b6134895a80cb 0x6a038ca231179 0x164ac8027000a) (w 0xaa403c8067033d 0x254498401b83f2 0x2e3c0e18b5a804f 0x9c033c2130376)) (q (w 0x1d5466e8b5512b6 0x144ac84fd0de2 0x13f437882be804f 0xdc013892280f3) (w 0xa72002c0050486 0x160028959006e 0x4fc0e181d70105 0xf72013c6f500fe))) (q (q (w 0x64201bc32f0082 0x11ec24287bb00ee 0x2a142bb857f0f4a 0x294c38484111112) (w 0xb3a020c37b0d9a 0x4c020407781d6 0x4e42284f70512 0xb3a020c99b07bd)) (q (w 0x1f60b3816301ce 0x49c52182cf0121 0x182c264407f80fa 0xcba048c48307da) (w 0x2444ab4095845e 0x156449886d3129e 0x20427e84f9128e 0x24649186f10e92)))) (q (q (q (w 0x20ec0fc81c30081 0x132407f832a8083 0x120c1f686d301b6 0x1e5a04bc041118a) (w 0x52204cc58103b2 0x35042c081211366 0x264c47a83ed01fe 0x24c44a78097118e)) (q (w 0x20437e85fb0082 0x13e437883970e92 0x251c04889230daa 0x256400280b709fa) (w 0x1b341bd80848123 0x23743d0895a810b 0x4a04bc4830c16 0x237c4af81e306f6))) (q (q (w 0x24c42ac8097118e 0x4e002895909f2 0x1a3425281870131 0x9c261871b11e6) (w 0x20cc1b589b312f2 0x120c3698ab1150a 0x23ca04cc70901b6 0x256c04c81d9004e)) (q (w 0x24c446280279246 0x14009895709f2 0x251c04880b712b2 0x1302009c95909fa) (w 0x23f40094091951e 0x11c64e8c668027 0x1adc0e688ab087e 0x122417184eb05aa))))) (q (q (q (q (w 0x20e416285731562 0x221c4c7897d11ba 0x17fc620861f010a 0x12b436c86cd0e12) (w 0x24c44ad894f0906 0xafc2d186f112ae 0x25a023c6f119ba 0x33741e18957004e)) (q (w 0x256400980470de2 0x23143b188c5000a 0x11e2ff894e804f 0xf22013c8fd004d) (w 0x23043788cdd04fe 0x2564009802704fe 0x1b645b08946810b 0x9c4ac88c50ec6))) (q (q (w 0x253c2dd8930812f 0x256c37882bf0133 0x25640428013000a 0xd04009c957012e) (w 0x4e009802707ea 0x18c4043864100c5 0x7045c083c516ae 0x16cc51a8d231ac2)) (q (w 0x2c2409982b30542 0x3141678265095a 0x1bc40098501002a 0xfb44a7402792b2) (w 0x1b4c0e680cb0992 0x4cc4988a3502ca 0x31416782650a02 0x4c00280638906)))) (q (q (q (w 0x9e013895712b2 0x28d405581c11659 0x257c49281b711ea 0x304c35286a700c6) (w 0x14013875b0dfe 0xb3c00a85010de2 0x251c4ac8013018a 0x35d442a8168804f)) (q (w 0x2d5404985b90b86 0x31416785010de2 0x32c76c816880c7 0x1a5c34284f30636) (w 0x333442f86990d16 0x1c241f681850c3e 0xdcc0238931129e 0x99400a89571246))) (q (q (w 0x27044ad80c5059e 0x9c03185010de2 0x9e0098959000a 0x9c031c33b0539) (w 0xad2009c9590026 0x22473c40278682 0x18d411885710be6 0x248a042c27503a2)) (q (w 0x23ca043c6f10a46 0x36c0bc8d410f5a 0x2bbc69889310d4e 0xad4491894f0ea6) (w 0x25640098087035a 0x13f44a34005800a 0x116448f4087815e 0x136400280870d7a))))))) (q (q (q (q (q (q (w 0x9c4ac8013035a 0x22a002c0b712b2 0x18c28086f1035a 0x23cc0c988dc80c7) (w 0x4c0318004810f 0x4ec1d8400592b2 0x25d44c386691a42 0x128c01940138b06)) (q (w 0x8a411584aa8067 0x75c1ea8a1080c7 0x75c1c1408987b2 0x3412020c83b0082) (w 0x75c5fd408b8d12 0xc42049c3df07c6 0xb3c0af409780d6 0x3dc09581f51016))) (q (q (w 0x16140b6851c813b 0x28c03b8848814f 0xb3a051c5050402 0x150454240ab824a) (w 0x2374058c6cd06f6 0x2d6090895b0e12 0x194435a84291081 0x6f411c82c30662)) (q (w 0x2241ee803717f6 0x25401b40cf8772 0x11b4323864e806f 0xdc089804b037a) (w 0x14ac1e285b71062 0xee40e68081019e 0x1b6437987490dfa 0x2564002893d11fa)))) (q (q (q (w 0x251c0e680b50242 0x1cc111821f0a1a 0x23f401b404b800a 0x143436c87490dfa) (w 0xde4ac86f3000a 0x70401b80b5128d 0x87c111804b037e 0x104446e4037839a)) (q (w 0x18c31085e28097 0x1dbc1d7894f082a 0x1d4040814b0eee 0x1e6c4b98975130e) (w 0x20f441988310682 0x18442988af7088a 0x255c4798483022e 0x1bcc031c0d50dde))) (q (q (w 0x205437e85fb118a 0x1bcc0e682030e92 0x1ce4ac8005127a 0x1cc03ac0b71245) (w 0xdc28686d911ba 0xde4a38959000a 0x24fc46b84830161 0x256c025857b0e12)) (q (w 0xdc0e6804b800a 0x225c4ac4037928e 0x251a01bc075006e 0xde0e680370096) (w 0xa5a039c5071261 0x96419d83a505c2 0x4ac1688987163a 0x7f441e88311156))))) (q (q (q (q (w 0x120c05080870b6a 0xdc4377857b039a 0x1cc46e80151246 0x1449e894700b2) (w 0x12c4ab8959006e 0x24a01bc1cd128e 0x17ec03183b90682 0x2dc49187491a62)) (q (w 0x15ec36a88c50de6 0x182c4ac8005127a 0x12c4a388dd006e 0x8d2031c9470c16) (w 0x1bcc662812b0676 0x144ac80a1010e 0x256400a80731246 0x12c002893d00b2))) (q (q (w 0x251c46e892303d2 0x256401b8063002a 0x12e002893c806f 0x26d44ad85e700dd) (w 0x32f407d893080c7 0x18c491895906f6 0x18e01b89590096 0x18c039c2b512b1)) (q (w 0x1d62f3893080c7 0x1c0a043c33d00c5 0x26d403a409383ca 0x1449e807592b6) (w 0x72c479409592b2 0xae44a780a30163 0x2f7426a40b58a12 0xae44a780b51262)))) (q (q (q (w 0xdc44ac88c50a12 0x2541218005127a 0x255c0438063006e 0x18e2c78930806f) (w 0xf7201bc03711b9 0x22408b8611023e 0x10405c857b11e6 0x120c1cb85690e92)) (q (w 0x251c4ad82b51246 0x256401b86d9127a 0x28449b4041800a 0x1449e89b50082) (w 0x225a013c959004e 0x24f44da89370a1a 0x9c4ab4015802a 0x10639e88f2804f))) (q (q (w 0x5a408981f50906 0x141c02e82cf02ca 0x256c19e88c500a2 0x9a043c18d128e) (w 0x48c03e4089867a 0x21c01b409583ea 0x9c0028959127a 0x24c2043c0270676)) (q (w 0x1449e80a1936a 0x48439e4087810e 0x23d40b282090226 0x3dc04a82cf02d2) (w 0x231c3e3805d0676 0x25244af89330112 0x26d401b8027010e 0x9e0028959127a)))))) (q (q (q (q (q (w 0x26d401385951261 0x9e4ac8005127a 0x8dc1fd801f05fd 0x9243f0401f8202) (w 0xea02ec80b0012 0x25e44c3870d0276 0x18446a288331062 0x1b3408b81d9034e)) (q (w 0xee2bd87090dde 0xec4697852f0719 0x1c3421a813b12d6 0x20c44bc8975130e) (w 0x2adc0c18a731066 0x1bbc36681ed00ae 0x120c01d857b0e12 0x6c030818080af))) (q (q (w 0x19644bf401b83b6 0x261c00f89bf0a56 0x15c41885fb008e 0x6c45581ed156e) (w 0x23cc405805d0016 0x248c2bd84830076 0x1b3438b8037128e 0x9c384804b0dde)) (q (w 0x6e37980808017 0xd044ab833d0015 0x23cc28380948017 0x6dc0c688c500a2) (w 0x9c01b8959056a 0x231200fc00b128e 0xcec4ac829d0016 0x35241f7400b803e)))) (q (q (q (w 0x17345aa86ad061a 0x140c36c82130eaa 0x140c3aa80930aba 0x256401b800b1246) (w 0x1b64010401f867a 0xdc4ac801f118a 0x32f4491401f8016 0x7c121800a8043)) (q (w 0x256415c894e8017 0x2c00281450a1a 0x251c0368098803f 0x24c201dc5d30e2e) (w 0x7a02bc9470fba 0xad400580270076 0x256415a834112b2 0xee3ad8d30803f))) (q (q (w 0x253c36b81e50786 0x2c38b895900ae 0x1449e8027003e 0x1b5c0f2803a80af) (w 0x7c19d80568077 0x2e0058930803f 0x19a00fc01f12ad 0x7c49180578eaa)) (q (w 0x7a02ec959006e 0xcf402ec05d0486 0x128c2f2801680c3 0x1f400bc113118a) (w 0x2c4628509041a 0x7c02e804b00c2 0x90c4ac8037004e 0x14403400b803e))))) (q (q (q (q (w 0x256400581ad028a 0x9e3a98922803f 0x7e0058959003e 0x256405785031261) (w 0x385c48d40378016 0x6b400f8751006e 0x237200fc9590016 0x1a9c21d861d0066)) (q (w 0x1c2437980670dfa 0x78402589b5035a 0x12ec0a280af0a1a 0x248c4ac800b000a) (w 0x2c4ac8027003e 0x176200fc341067a 0x24c2013c05900de 0x6b400f88c5198a))) (q (q (w 0x1ca019c9590016 0xcec0194037803e 0x27340044033806e 0x3b340f980968097) (w 0x7c447988ab0106 0xe40db8017039a 0xcc4da84bb010a 0x6b42d18005127a)) (q (w 0x231437980370016 0x10da00bc959003e 0x128c00b894f0e12 0x26d401b83730a76) (w 0x16002893d0066 0x16002833b006d 0x231200bc7510035 0x7c002894704da)))) (q (q (q (w 0x251c121800b12b2 0x23141a28005800a 0x6e05f895a8017 0x24f200fc33f0009) (w 0xce0028947001a 0x1bd409c830b1d65 0x1624695877e806f 0x1664da82d68073)) (q (w 0x43a02ec07f0015 0x1c8451a8bab1986 0x17437a8133059a 0x248c00584ff0432) (w 0x1764a3893d003e 0x2c0b1807702cd 0x7c166892280c3 0x17426c89470f9e))) (q (q (w 0x10a033c00b000a 0x274c10582150afa 0xa0438f40438016 0x1436389b312f2) (w 0x2ac030406f8a76 0x248a03bc00b1092 0x2d7c05d401f803e 0xe0c3828239080a)) (q (w 0x1e3c1ed852b0a5e 0x27402a895703c2 0x10cc021805111ba 0xab44bc883914a6) (w 0x5bc1d2886d10ea 0x51436381570df2 0x15ec00287090016 0x215418088aa8087)))))))) (q (q (q (q (q (q (q (w 0x7fc46e82490fd2 0x2c095809d0dd2 0x8c142832e80ab 0x20c44c38b9d074a) (w 0x1ac0aa88ab1bbe 0xbf2011c57b0016 0x57c2b88125025e 0x14410580770046)) (q (w 0x1544798cd311ba 0x17ec1aa8dd903c2 0x1400581450086 0x7c16689470af6) (w 0x6c00580050892 0x105a00fc93d000a 0x1b4066800100de 0x7c00280671262))) (q (q (w 0x1400d87090e2e 0x14ac651401f927a 0x83c2f5835e8047 0x3dc1e084010442) (w 0x1a9c1848631099a 0x7046cf874705ea 0x35840ae82491702 0xacc2d98d2305c2)) (q (w 0x13ec25680610542 0x1bd400285a3001a 0x19c00f800b0266 0x3400182a08087) (w 0x10c00f800b000a 0xe00f84d900ba 0xc27f84fb0065 0xd0c00f800b09b2)))) (q (q (q (w 0x4cc04f4003800a 0x1600180fd0dea 0x144ad80191279 0x3600182f68017) (w 0x7e001850705e5 0x22005c00b12b2 0x50417d83f101e2 0x2312019c0030606)) (q (w 0xd3401940438016 0x256c00c893d0086 0x14600382ee8067 0x8f422d40558052) (w 0x239202ec0031172 0xf4417d831d0492 0x79435c86f30606 0xcc4ac40618006))) (q (q (w 0x152033c0610067 0xc27c86f10606 0x1ae1a3892280ab 0x1ee2021c0670086) (w 0x89c45b843d0fc6 0x2c021806f8006 0xcc4ad806700aa 0x261c22a80ba8017)) (q (w 0x14ac297870510d6 0x10cc459837f0206 0x55c32d8153093e 0x25e436087090af6) (w 0x20e4435898710da 0x29a019c00310ea 0x2782021c4a90a6e 0xc4024055860e))))) (q (q (q (q (w 0x156001805480cf 0x1de31285490cbd 0x1b440a9852f0e09 0x15ec24f84330b62) (w 0x261c43689790d82 0x1c2443a883910d6 0x3600688c480fb 0x1fe00180251245)) (q (w 0x341a48081918a 0x13414887c8801b 0x12ba026c249049a 0x2e74021802f075a) (w 0xbe4bc80770e12 0x1a043e481d704b9 0x9241e886b9087a 0xfc400489230006))) (q (q (w 0x1ae402a834b0606 0xc372800d069a 0x150c479400d92b2 0xc2ae80a48087) (w 0x186030800c80ab 0xc0c37984f900a1 0x7c46240518006 0x1841a38077801a)) (q (w 0xfc4028893c8107 0xc00680610606 0x78c2a080e2810f 0xd9446e88150dde) (w 0x44c004830f026a 0x10f413187f50f72 0x1dc04389230e86 0x14400f86f30016)))) (q (q (q (w 0x34030830307e2 0x90c4a380030106 0xe3c02f400b80c2 0x3600187930a82) (w 0xc8200fc6710ae1 0x24f2028c003070e 0xc192405f936a 0x1de001833680c3)) (q (w 0xc7a041c0030645 0xc08140878006 0x24e00180e88113 0x3e204ac00301e1) (w 0xc08240978006 0x27e0018350813b 0x2ce2052c003069d 0xc37040a78006))) (q (q (w 0x2be00186e68157 0xc0a05ac0030dc9 0xc18240b78006 0x2ee00182268173) (w 0x216205fc003109d 0xc3c140cd8006 0x3560018864819f 0x21a206cc00310cd)) (q (w 0xc3f140db8006 0x38e001868081c3 0x21e2073c00310dd 0xc30440e98006) (w 0x3be001887c81d7 0x2072078c00310fd 0xc40740f38006 0x3e6001889081ef)))))) (q (q (q (q (q (w 0x227a07fc0031125 0xc45b41018006 0x41600188b88207 0x1272083c003117d) (w 0xc468410f8006 0x47600187f48237 0xe6208fc003106d 0xc3d741218006)) (q (w 0x49600189068247 0x242a093c0031211 0xc49d412b8006 0x4de00189428263) (w 0x25da09ec0030bed 0xc43041478006 0x53e00189848293 0xe8a0a9c0030b15))) (q (q (w 0xc4c841558006 0x576001899682af 0x18ba0afc00309c1 0xc4cf41618006) (w 0x5a6001832c82c7 0x26820b8c003088d 0xc2b241778006 0x606001843c82f3)) (q (w 0x8b20c2c00304f1 0xc0be41878006 0x63600188e482fb 0x129a0a8c00302a1) (w 0xc3b841918006 0x656001876c8327 0x13a20cbc0030e9d 0xc3cf419b8006)))) (q (q (q (w 0x6960018870833f 0x26a0d3c0030a31 0xc08c409b8006 0x37600180dc8233) (w 0x1d0a0a1c0030285 0xc07641ab8006 0x6be001890c81db 0x2a20d9c0031011)) (q (w 0xc46740a98006 0x3d600180f4836b 0x31a07ec00301f9 0xc1c740c78006) (w 0x6ee00189a2836f 0x278a0dec0030bd9 0xc4bd41bf8006 0x71600186b88387))) (q (q (w 0x98a012c0030049 0xc11941c78006 0x3e001800e8393 0x74a08ac0030229) (w 0xc16e41cb8006 0x6e600181b883a3 0x8ea0e9c0030b31 0xc1e841d58006)) (q (w 0x77600182fa83b7 0xbb20efc00308b5 0xc1ac41e78006 0x7c6001832883db) (w 0x8fa0f9c00305d5 0xc0a041f58006 0x7f600183268283 0xb7a014c0030051))))) (q (q (q (q (w 0xc1c041ff8006 0x7de00181f68407 0x48a001c00306f1 0x6dc04141238196) (w 0x128457a89708413 0x14340b082be8417 0x5860f281c50016 0x83648d81771269)) (q (w 0x6bc107c1eb0099 0x7140058933117a 0x231a0d7c1dd03b6 0x1bd414a831d03d6) (w 0x8e40d789b5127a 0x71405b895b01e2 0x8e418e421583b6 0x153407886ab042f))) (q (q (w 0x2c499893703d6 0x8660ed81c5016e 0x25840f5821701e1 0x76c0e280b712ba) (w 0x8e4078895a842f 0xd2c10b81e5063a 0x76c0e280b70dea 0x85610c805f042a)) (q (w 0x2d409e81d30011 0x50446281d3838a 0x3040468946842f 0x86649e81dd0196) (w 0x23244ae820f03a5 0x55a107c1db038a 0x79402681d30f66 0x24f42518219041e)))) (q (q (q (w 0x76c0e281af042e 0x85400781dd0196 0x83e0058930835f 0x256410fc34b035d) (w 0x7400f81f48447 0x33c09c81090056 0x39c042827b06ae 0xc7411c80d90446)) (q (w 0x71405b800b03d6 0x6bc0a281dd03b6 0xec4ae401f8dea 0x85438b83c3003e) (w 0x1e44ac401f843e 0x252a00fc21f003e 0x7740658941011a 0x5140b0402b801e))) (q (q (w 0x83c10f801f0056 0x3b4004402b835e 0xee0ee80b7024e 0x6ec25187b311bd) (w 0x79400b804d127e 0x83c00f802b0446 0x32c0ed81c5042a 0x8e4126401f83ba)) (q (w 0x7ac015c1e101c6 0x71400589331236 0x248a042c01f03b6 0x3b60ed86f503fa) (w 0x2b940464161803e 0xac48e891f1176 0x7ac02681d30076 0x77406581db038a))))))) (q (q (q (q (q (q (w 0x255c0b08085003e 0x5c015870e835f 0x76c0e2800b03d6 0x5e0d78161003e) (w 0x3040fe86f312b9 0x6bc00b893f124a 0x76c00f808502c2 0x8e4078875a802f)) (q (w 0x7e0f280e7063a 0xcc456e801d0629 0x2562015c23901e6 0x58610b80858696) (w 0x76c0e280b7003e 0x1bd41e180170cae 0x7c03c8160803f 0x17e107805f003f))) (q (q (w 0x83c00f800f0431 0x3940ab407992b2 0x7c0ee80cb127a 0x1340e9805f041e) (w 0x1e40f281c503b6 0x24f403188dc80bf 0x794026803b00be 0x714005801f00f2)) (q (w 0x2dc015401f83b6 0x7c076402b8dea 0x2c082849a80bf 0x18e02f801f038a) (w 0x8e412e80bd037d 0x2c48d80e303ae 0x7c0ee81db038a 0x24f4189894680f3)))) (q (q (q (w 0x256c00b81dd0196 0x5e03c805f00c6 0x250446480fb11c1 0x1c3c1ba8025036e) (w 0x76c1b2800b002e 0x5e03c805f003e 0xec45d80fb11a5 0x7f4026891d03a6)) (q (w 0x1e400b86f303ca 0x76c1b2801f00be 0x7e1a48017838a 0x2d407b8add0309) (w 0x256201dc6f5016e 0x11842fc401f803e 0x884214842d04c2 0x4345ab84ed007e))) (q (q (w 0x65400489a90322 0x53c28080030372 0xec09e8e1d1496 0x2dc05a8d1b118e) (w 0x13600b80070dea 0x17e00f8dbf1189 0x231c031c75b0255 0xf0c0d4804d00be)) (q (w 0xef40e1405f803e 0x13606786f5009a 0x22d412381211d99 0x36fc03140798016) (w 0x3cc128804d00f2 0xc406781850322 0xf0c00b80b500be 0x5c1a3801f0dea))))) (q (q (q (q (w 0x1341218016809b 0x23140a788dc809b 0x14f42a98c2880bf 0x83c007858100be) (w 0xeac1e1803b0196 0x4ac462405f928e 0x13432b83c30eb6 0x5a026c05f003e)) (q (w 0x23ca026c04d068e 0x14040b389dd0382 0x3cc1288079007e 0x1bd401880cf0322) (w 0x7c00b83c30076 0x90c00b8347009a 0xd94041401f802e 0x7c49e40318196))) (q (q (w 0x14ec0188ab2803f 0x2dc05a857b011a 0x26d436589b50e12 0xc475d80168063) (w 0x7e007801f041e 0x5a018c8c500fe 0xee4ac8031069a 0x256a00fc01f1245)) (q (w 0xfe00f893d00ba 0x1c5c0ec803518e9 0x52c3cd8816809b 0x23640e7854700b6) (w 0x3dc1b280cb009a 0x2dc00581df01c2 0x7c0e38113002e 0x24f4365803b0de6)))) (q (q (q (w 0x7c0c0811d03ee 0xfc10780310076 0xfe00b824311e6 0x7c01f85d51279) (w 0x237201fc0b70076 0xd94107803101f6 0x941028107036e 0x60408e803f09b2)) (q (w 0x2d401d86f3038e 0x1940944031803e 0x149c00589331292 0xfc26c806f0226) (w 0x2407b80cb004a 0x1bcc0e38031026a 0x2dc00f8181023a 0x1c4094404d8076))) (q (q (w 0x44c00589311182 0x9401f84d900de 0x4d400480f70196 0x47437981c70062) (w 0xec05b801f0302 0x3ec18988d88017 0x256c026800b041e 0xfc26c802500de)) (q (w 0x32c0708365024e 0xc409a800901ee 0x60408e86f3038e 0x2e01d80b7003e) (w 0xc400587550f31 0xcc412882b10152 0x47400b80b70de6 0x2e01d801f0302)))))) (q (q (q (q (q (w 0x2bc0bc811f0011 0x7e00281a0802f 0x22018c11f0481 0xd240a0803b83ce) (w 0x9ec1ab835d024a 0x1bd400181b916ae 0x1b7c5de403f8342 0x271c0af8937006a)) (q (w 0x1bd40dc81cb03e2 0xc76683490016 0xfc00f81a10dea 0x2740e48060807f) (w 0x2540c2404d815e 0x5040268add0012 0x14464834700bb 0x1bd401f8935015e))) (q (q (w 0x17201fc93d016e 0x17637a80af016e 0x24b44a5801f1271 0x198402e401f807e) (w 0x246c493891d000a 0x1ec40c34005803e 0x2e40188050803f 0xd9407f40318016)) (q (w 0x1dac2eb801e807f 0x14c4b984bf1086 0x2b2441980df01a2 0x1b3c24281730516) (w 0x7e1f681e90a7a 0x26c0d180d90075 0x4cc00181b901ea 0xee0a086f50342)))) (q (q (q (w 0x21c1ae81cb04f5 0x79c0048093024a 0x256c01a8bbc80a3 0xd54028836501e2) (w 0xec0d080030372 0x2c37a84bb0282 0x56425981888077 0x13d4022827716ae)) (q (w 0x334004824109da 0x6140788097032a 0xc0dc819103da 0x11600580ab0dea) (w 0x3b3201dc3490075 0x3e4199800900ee 0x50437a80b7027e 0xee01d800480a7))) (q (q (w 0x3c446c819b12b5 0x25140a0805101b2 0x1bd446081b90006 0x2202fc3490016) (w 0x17a031c16301aa 0x14375803b0696 0x1649e89591246 0x5a01dc1c9010d)) (q (w 0x2dc37a814103fa 0x17e01288bd002f 0xee004809d0075 0x2d02032c0170009) (w 0x7c408f8eb300c6 0x2dc37a81410206 0x24dc031c0bb004a 0x196002810100ca))))) (q (q (q (q (w 0x72c0e480370011 0x18040be40378282 0x16040a08037001a 0x23aa006c00b125e) (w 0x19400b800d036a 0x822006c00500be 0xea02fc0af0112 0x5c496403b82f2)) (q (w 0x2d2a006c005001a 0x340028065804a 0x32c0898154801b 0x1de01288c480df) (w 0x50401b81bb010d 0x51c47c4079836e 0x18b203fc00b11e2 0x2b441d783e906fa))) (q (q (w 0x30fc384871b0e3e 0x26cc4bc8c791aa6 0x18cc41988db12aa 0x1fc0ec8581083e) (w 0x12ec3758079006a 0x1e600580770d8a 0x12ec03c80ab00c5 0x1e6002800d036a)) (q (w 0x25340dd819b11b1 0x7f401b8105010e 0x1e44a286f50282 0x2c00686eb000a) (w 0x256449e800500ca 0x2edc0cc80dc800b 0x7245b8400d8206 0x5040dd80db02aa)))) (q (q (q (w 0x14032c6f1014e 0x4740dd808280f3 0x349455983a506ca 0x1fe05b8709014e) (w 0x27a049c0791279 0xfcc36e8c770faa 0x1bdc0c788c31166 0x256005800f0e12)) (q (w 0x237204ec00b129d 0x2c3fb809f8dba 0x2d62e58a548153 0x2744988b2b11ba) (w 0x2c3fb8035012a 0x1c0404ac95b1246 0x29c3788aef00d2 0x2e60498005035a))) (q (q (w 0x2f619a82490319 0x24f205cc0b91279 0x25437f40cf80ca 0x29c3788c130256) (w 0x2e43ad893d019e 0xfc3ba4095800a 0xddc2a380b4807f 0x25604a8946816b)) (q (w 0x2c3205cc05d1279 0x1a4c02180cf825a 0x14f40ea88ab0d1a 0x1a42ff801f04b6) (w 0x255c46e89310a02 0x1bc402480a7118a 0x25449e80b9013a 0xf8200fc093000a))))))))) (q (q (q (q (q (q (q (w 0x2374498853d01ae 0x7c0f789570906 0x2e404e86f10092 0x24c0028095127a) (w 0x69a00fc9471246 0x1bc44ab8043835a 0x24e00b801e8093 0x2e2c4aa857511c5)) (q (w 0x1dc04c800b126e 0x1e404980350906 0x2c002801f0092 0x34a40314049928e) (w 0x7c00280a70092 0xa4177401f927a 0xa627c86f1016e 0x2c00284f9021e))) (q (q (w 0x3345ab82408093 0x552031c0970382 0x29c07a80798266 0x7a049c0050de2) (w 0x24e491809316a6 0xc44783a50415 0xfb401f84370266 0x1bc4498894f1656)) (q (w 0x1c2401a85fb0a02 0x94c095874512b6 0x33a01ac00b00d2 0x5ac45088e912ca) (w 0x6cc3f988330186 0x248448d88d307da 0x94c3a2895b006a 0x1a409580c50bf6)))) (q (q (q (w 0x248a01ac00b0a02 0x7c049803516a6 0xa4a01ac049000a 0x334455806d044a) (w 0x24c43a985c9001a 0x29c0db894f12ae 0x1dc01a400d8016 0x40c0708108807f)) (q (w 0x1de05d8025000e 0x23cc4ad883302d5 0x30340da80771366 0x253c46e89310a7a) (w 0x12401a800d007e 0x251c005801f000a 0x3c403189a8801b 0x6e403c875b008a))) (q (q (w 0x4ac05b81330006 0x29c462850100d2 0x195c00286f1003e 0x1ac0058093001a) (w 0xf0c15a4035803e 0x1bc41298ae0807f 0x16044bf40458016 0xa4479806d03b2)) (q (w 0x1b2430f81b5000e 0x1144ad894f0e12 0x7c0028035007e 0x251c005800d0cae) (w 0x136400d4005927a 0x360028959000f 0x6e377807d1361 0x2564491809d001e))))) (q (q (q (q (w 0xcba00fc005001a 0x3a8a014c239077e 0x3c401d40358492 0x742022c2390492) (w 0x9cc4ad404983fe 0x2312031c01f12ae 0x379a034c1ad198a 0x1ed40a181710c3a)) (q (w 0x97c1d283bf007a 0x55411c88190662 0x20c0fd83650712 0x514377804d0236) (w 0x15ec04e86c90112 0x29c37980b70016 0x27a01ec1ef035a 0x15ec01e809d0d92))) (q (q (w 0x1449180690e12 0xf6031801f12ae 0x1bbc007807f0151 0x14ec3fb87090af6) (w 0x1a615a800b1262 0x14ec046806f199d 0x1b62bd86ef0946 0x1a40a2850d0349)) (q (w 0x255c00284d9035a 0xf600f8063007a 0x594250811319ed 0x256a031c4cf01d2) (w 0x24a2037c0050216 0x31a03bc9270032 0x3bc04182410e52 0x5a405b80a701b6)))) (q (q (q (w 0x65c03140798016 0x67c0ad81d115e2 0x3f408780b7001e 0x1bbc462800b0a0e) (w 0xd1c00f80050af6 0x1b201ec923007a 0x28449886f3001e 0xf400f80a7000a)) (q (w 0x164464400f9246 0xf62c9895c803f 0x23dc1d281170339 0xb2c0e6852b07ba) (w 0x1d345db80dd0232 0xf44ad80bb0032 0x140078025003e 0xd4c1be81b08033))) (q (q (w 0x260460e89ad09ba 0x78c2a085310116 0x1b24384857b0dde 0x16635d8c66803f) (w 0x80c30080331361 0x941e186ef1192 0x162019c00b015e 0x19c044805f0392)) (q (w 0x236a02cc00b015e 0x1cca00dc00b0036 0x261c479885b08aa 0xab41a9837d12ea) (w 0x30741c489ad1062 0x1bbc00d854115d6 0x1436087090af6 0x6c0ec86668037)))))) (q (q (q (q (q (w 0x13400482490fc2 0xd200dc00f016e 0x307447b8009074a 0x78c2a08117009a) (w 0x254c470801f016e 0x144408780590036 0x15ec37784d90066 0x64002800f004a)) (q (w 0x64019834d0016 0xb200dc005001e 0x307408b835306fa 0x150400f8389135a) (w 0x1b240d588e103c6 0x1c24019801b12a6 0xf0c2bd86ef0032 0x660058005001e))) (q (q (w 0x3744d881cd0045 0xf449a892f176e 0x15ec37789b512b6 0x2c00c8005001e) (w 0x22f430080008037 0x941e188c90406 0x78c08840018016 0x2740a38930803f)) (q (w 0xaac00f40238dde 0x1104018401f91c2 0x1d840f08c8105e2 0xee400f81b703f2) (w 0x257449a814d11ee 0x6400d80010046 0x94002857b0dde 0x1bcc0214001801e)))) (q (q (q (w 0x7c437981508033 0x6e00c895f008a 0x256c06e84cb0205 0x39a00fc0a70422) (w 0x257c011c2530e92 0x54005801b003e 0x14007800109b2 0x6600c8956802b)) (q (w 0x1c141be836d0025 0x26b41c48831055a 0x23742a08aeb183a 0x6ac0e689810306) (w 0x15ec377875301d6 0x181402d87090786 0xfc00c809d0d92 0x29c108401392ae))) (q (q (w 0x4c26c80250a1a 0x140078001002a 0x120c069400192ae 0xe14764843313da) (w 0x20e443182ad1876 0x2f240b78979130e 0x21ac43a88730c1e 0x1bbc02785fd10da)) (q (w 0x187c36487090af6 0x4002809d12b2 0x1a5c3d4400d801a 0x10cc4f6867f02fe) (w 0xab461d83851d92 0x25e44ba89871072 0x21d43078bc902de 0x13c2fe886d10d6))))) (q (q (q (q (w 0x1b24384857b0dde 0x141c024400f8c3e 0x3f403c4013918a 0x256c16d8013118a) (w 0x3b3408980408027 0x7c419883350906 0x248c37980b7008a 0x14000800d12b6)) (q (w 0x4e006801300d6 0x56053863f1189 0x8942da83650581 0x4c424180470106) (w 0x1b7446e8089016e 0x274364892303de 0x5438480a70af6 0x4c38b875b0016))) (q (q (w 0x340008657000a 0x5605080048027 0x1cec03440198026 0x3400284d902d2) (w 0x6438b875b0026 0x542009c0010cae 0x1bcc4ad804503e2 0x256a00cc01300de)) (q (w 0x195c00c806f0046 0x6600580130002 0x17f432d81ab1165 0x941e188c90406) (w 0x196c46d401b8016 0x2c4a98e5b0356 0x6ac65388e0803f 0x7c364861f001e)))) (q (q (q (w 0x195c002857b0036 0x6438480130002 0x329c0d588dc801f 0x15ec04e86c90c3e) (w 0x3c1e182b50e12 0x4c00080050032 0x232200ac015001f 0xc4c0658153056a)) (q (w 0x1bbc10188bd00e2 0x2c38b80250786 0x2dc0db81228033 0x329c49888dd0626) (w 0x64006809d0c3e 0x3c00a87090fee 0x142bd80010026 0x552000c9470016))) (q (q (w 0x1605b80af017a 0x3629583cd11e1 0x2b2007c1ad01cd 0x4b409b81671756) (w 0xd52009c4ff0402 0x52471940158016 0x47c00484b50272 0x2dc37a814103e2)) (q (w 0x246a00cc00b0156 0xb9420e401b80ba 0x7843ab8213036e 0x8e0dd88de803f) (w 0x403d81a112b1 0x4121801f1246 0x6e412b8050805b 0x940a086f50006))))))) (q (q (q (q (q (q (w 0x412188c50007 0x24c40cd88dc8063 0x23c008801712b6 0x4121809d0dd6) (w 0x18400e825c8067 0x8e40798add0392 0x2fc00c80f103f6 0x7637a80b712b6)) (q (w 0xddc2a385cb0e3d 0x249c02e89350d9e 0x90c00e870911c2 0x12943fd403d8002) (w 0x20342c387cb02da 0x244260847f08ea 0x180c1f682ab0a8e 0x8343eb87d9115e))) (q (q (w 0x57400b80a50436 0x74384803d0786 0x51401988f711c2 0x90c04e802d0062) (w 0x684491402d8002 0x410382430026 0x238436480b48063 0x165c029801d126a)) (q (w 0x81c01888c9124e 0x90c04e802d0026 0x3a00ec93d0002 0x90c00e800f8ea2) (w 0xa00ac0150002 0x544ac40038026 0x4e49e8001043a 0x24fc00082430005)))) (q (q (q (w 0x8c04340158026 0x257c49981fd0336 0x5c01b86f50282 0x231c1a589250022) (w 0x90c04e86eb002a 0x76009893f0002 0x17446f80b51265 0x1b2400a88c700ca)) (q (w 0x9fc0bb895b124a 0x4c49f801d12ba 0x4e04e80010486 0x7fc0f98a4b0135) (w 0x141407e8709016e 0x940bd870f12b6 0x1ff200ac4d90002 0x39743c88c370276))) (q (q (w 0x7600986ef0b1a 0x1ea400e869702fd 0x17d200ec013013a 0x4bc04d40238196) (w 0x3f42828c670096 0x2dc02680af118a 0x4042800b0486 0x43e68012805b)) (q (w 0x90c007802d12b2 0x94464402d8002 0x444ad4031924e 0x2312019c0770023) (w 0x18044368979002a 0x1b2412180310192 0x4009802d0066 0xb44914015813a))))) (q (q (q (q (w 0x21b4300801c807b 0x324435898712ea 0x23cc00ec09d0026 0x2564000803d040e) (w 0x40098033002a 0x2cc0184015805a 0xc626c870f004a 0x4060801d11d5)) (q (w 0x151c658401d8026 0x7449a88f70556 0x81c36487bf0062 0x1c3c4ad8025003e) (w 0x2742d18015004e 0x90c00986ef09b2 0x90c007802d0002 0x2312007c9570002))) (q (q (w 0x24f400082430006 0x72401580608007 0x6407880f315ba 0x256c12180b70dea) (w 0x24f41a580bf0002 0x136c46e40138006 0x174032809d1262 0x90c00783c3010a)) (q (w 0xc009893d0002 0x2482009c0730007 0x56005895302ee 0x6c03284db11a5) (w 0x400a800f124e 0x6ec26d88e08033 0xdc0fe820d010e 0x50400c8177002e)))) (q (q (q (w 0xc00a86f50026 0x248a009c00f0002 0x400880038006 0x27434788dc8023) (w 0x7f472d80870376 0xc37a8141006e 0x90c32b86eb0d82 0x2c00780110002)) (q (w 0x412180110026 0x1e0038003927a 0x2407181350051 0x23c41dc80350076) (w 0x25d44c38039005e 0x2372004c86d10d6 0x2dc05780830112 0x5d400681148023))) (q (q (w 0x24bc05785050146 0x1c36080030182 0x2dc0d080010486 0x5d4058400d8016) (w 0x30400780af0146 0x68400082430006 0x1f3c003800d016e 0x36000800309b2)) (q (w 0x6ac46d80090df1 0x195c2d189211cb6 0xc06086ef001e 0x13400680070d82) (w 0x2c0008243016e 0xd940c580108013 0x1be443689791876 0x1bbc00780090bfa)))))) (q (q (q (q (w 0x1f3c00386c10006 0x1e00184d90002 0x1caa004cb2b0161 0x8942fd83650632) (w 0x64c1f387010106 0x15426786ad0d76 0x2bc007855d0112 0x2562006c0010a06)) (q (w 0x1d40004007800e 0x22008c0070006 0xc007809d001a 0x260088717000e) (w 0x6f444789ef11e5 0x440018931013a 0x2004c009001e 0x3600480070042))) (q (q (w 0x2372009c0090101 0x2f7449180571022 0x4c04e861f1262 0x13640008009001a) (w 0x4438480070006 0x43c5bd4009801e 0x4281804d000a 0x2400386f3016e)) (q (w 0x8c06d40058016 0x2d9c44182251386 0x109c15383611876 0x11c299847310be) (w 0x187c1f681bd08c6 0x44384894f0132 0x1449884a3001e 0xe0058003000e)))) (q (w 0x1d540fe83b91abd 0x2400386f30002 0x412180031246 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h51 h63 h64 h91 h100 h115
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u81 := (R (R Z4004 u51 51) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u36 := (R (R (R Z4107 u51 51) u100 100) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have good : Claims4 f s2696085 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3666,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z810,(R (R Z1761 u97 97) u100 100),(R u36 Z2661 36)⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,(R u21 Z1078 21),Z2025,(R u57 Z2914 57)⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,(R (R Z1256 u17 17) u27 27),Z2259,(R Z3102 u92 92)⟩,⟨Z660,Z1527,(R u63 Z2392 63),Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z827,(R (R u36 Z1843 36) u44 44),Z2765⟩,⟨⟨Z360,Z3903,Z360,Z360⟩,(R u85 Z1112 85),Z2064,(R u121 Z2931 121)⟩,⟨⟨(R Z536 u27 27),Z4071,(R Z536 u27 27),(R Z536 u27 27)⟩,(R Z1336 u92 92),(R u101 Z2311 101),Z3183⟩,⟨Z720,Z1547,(R Z2432 u127 127),Z3447⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z932 u81 81),(R u101 Z1934 101),(R Z2802 u117 117)⟩,⟨⟨(R u65 Z440 65),Z3931,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R Z2139 u44 44),(R u57 Z2947 57)⟩,⟨⟨(R u91 Z558 91),Z4130,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u28 Z1408 28),Z2345,(R (R u63 Z3235 63) u64 64)⟩,⟨Z760,(R Z1603 u127 127),Z2474,Z3524⟩⟩,⟨⟨⟨Z173,Z3828,Z173,Z173⟩,Z1022,(R u101 Z1986 101),Z2869⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,Z1215,(R Z2194 u44 44),(R u121 Z2979 121)⟩,⟨⟨Z613,Z4165,Z613,Z613⟩,(R u85 Z1490 85),Z2370,Z3318⟩,⟨Z789,Z1656,Z2566,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3680,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z814,Z1809,Z2665⟩,⟨⟨(R Z298 u69 69),Z3879,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1082 21),Z2031,(R u57 Z2919 57)⟩,⟨⟨Z507,Z4035,Z507,Z507⟩,(R u121 (R u91 Z1274 91) 121),Z2268,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z669 u69 69),Z1533,(R u63 Z2399 63),Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,(R u101 Z1889 101),Z2770⟩,⟨⟨Z401,Z3910,Z401,Z401⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,(R u91 Z1381 91),Z2325,Z3200⟩,⟨Z724,(R u63 Z1562 63),Z2444,Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3782,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z967 91),(R u101 Z1939 101),(R u63 Z2814 63)⟩,⟨⟨Z455,Z3937,Z455,Z455⟩,Z1191,(R Z2143 u44 44),(R u57 Z2951 57)⟩,⟨⟨(R u28 Z582 28),Z4137,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u28 Z1412 28),Z2349,Z3303⟩,⟨Z773,(R Z1630 u64 64),Z2484,Z3555⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,(R Z1036 u92 92),(R u101 Z1997 101),(R Z2884 u64 64)⟩,⟨⟨Z488,Z3966,Z488,Z488⟩,Z1219,Z2205,Z2999⟩,⟨(R Z617 u92 92),Z1504,Z2374,Z3323⟩,⟨Z793,(R u36 Z1723 36),Z2580,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,Z818,(R u36 Z1819 36),Z2684⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,(R u85 Z1104 85),Z2051,(R u57 Z2923 57)⟩,⟨⟨Z511,Z4042,Z511,Z511⟩,(R u28 Z1290 28),(R Z2274 u100 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z697,Z1539,Z2409,Z3427⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,Z922,(R u37 Z1907 37),(R Z2778 u53 53)⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,(R u85 Z1156 85),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨Z547,(R (R Z4117 u51 51) u115 115),Z547,Z547⟩,(R (R u91 Z1389 91) u92 92),Z2333,Z3207⟩,⟨Z747,(R Z1574 u27 27),(R (R Z2458 u44 44) u64 64),Z3495⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,(R (R Z985 u81 81) u115 115),(R u37 Z1960 37),(R (R (R Z2853 u115 115) u117 117) u127 127)⟩,⟨⟨Z466,Z3944,Z466,Z466⟩,Z1199,Z2166,(R u57 Z2955 57)⟩,⟨⟨Z596,Z4144,Z596,Z596⟩,(R u28 (R Z1418 u27 27) 28),Z2358,Z3307⟩,⟨Z779,Z1641,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3569⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3861,(R Z192 u100 100),(R Z192 u100 100)⟩,(R Z1041 u92 92),(R u36 Z2016 36),Z2900⟩,⟨⟨Z495,Z3973,Z495,Z495⟩,Z1223,Z2220,(R u121 Z3028 121)⟩,⟨Z645,Z1512,Z2379,Z3328⟩,⟨Z797,(R u36 Z1728 36),Z2589,Z3652⟩⟩⟩,⟨⟨⟨⟨Z61,Z3716,Z61,Z61⟩,Z822,(R u36 Z1825 36),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z344,Z3895,Z344,Z344⟩,(R u85 Z1108 85),(R Z2059 u100 100),(R u57 Z2927 57)⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,Z1305,(R u37 Z2284 37),Z3166⟩,⟨Z710,Z1543,Z2417,Z3436⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,(R u37 Z1913 37),Z2794⟩,⟨⟨(R u1 Z414 1),Z3923,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1167 85),(R Z2112 u97 97),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z554 91),Z4124,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1393 91),Z2340,(R u63 Z3225 63)⟩,⟨Z752,(R u91 Z1585 91),Z2464,Z3517⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3824,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1012,(R u37 Z1971 37),Z2860⟩,⟨⟨Z474,Z3952,Z474,Z474⟩,Z1203,Z2170,(R u121 Z2975 121)⟩,⟨⟨Z604,(R (R Z4151 u51 51) u115 115),Z604,Z604⟩,(R u85 Z1481 85),Z2365,(R Z3311 u127 127)⟩,⟨Z784,Z1652,Z2551,Z3587⟩⟩,⟨⟨⟨Z284,Z3866,Z284,Z284⟩,(R u85 Z1066 85),Z2020,Z2908⟩,⟨⟨Z499,Z3979,Z499,Z499⟩,Z1228,Z2252,(R (R Z3073 u44 44) u64 64)⟩,⟨Z651,Z1518,Z2387,Z3335⟩,⟨Z806,Z1756,Z2593,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1765,Z2662⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,(R u21 Z1079 21),(R u36 Z2028 36),(R u57 Z2915 57)⟩,⟨⟨Z504,(R (R Z4027 u51 51) u115 115),Z504,Z504⟩,(R u121 (R u91 Z1265 91) 121),Z2261,(R Z3103 u92 92)⟩,⟨(R Z665 u69 69),Z1529,(R u63 Z2394 63),Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z829,(R (R u36 Z1844 36) u44 44),Z2766⟩,⟨⟨Z374,Z3907,Z374,Z374⟩,Z1128,(R u57 Z2067 57),(R u121 Z2932 121)⟩,⟨⟨Z539,(R (R Z4072 u51 51) u115 115),Z539,Z539⟩,(R Z1337 u92 92),(R u101 Z2313 101),(R Z3184 u64 64)⟩,⟨Z721,Z1550,Z2435,Z3449⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3776,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z933 u81 81),(R u101 Z1936 101),(R Z2803 u117 117)⟩,⟨⟨(R u65 Z441 65),Z3932,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,(R Z2140 u44 44),(R u57 Z2948 57)⟩,⟨⟨Z560,Z4131,Z560,Z560⟩,(R u28 Z1409 28),Z2346,(R (R u63 Z3236 63) u64 64)⟩,⟨Z761,Z1606,Z2477,Z3525⟩⟩,⟨⟨⟨Z175,Z3829,Z175,Z175⟩,Z1025,(R u101 Z1987 101),Z2875⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,Z1216,(R Z2195 u44 44),(R u121 Z2980 121)⟩,⟨(R Z614 u92 92),Z1496,Z2371,Z3319⟩,⟨Z790,(R Z1657 u92 92),Z2567,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,Z815,(R (R (R Z1812 u97 97) u100 100) u115 115),(R u36 Z2666 36)⟩,⟨⟨(R Z323 u5 5),Z3880,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1083 21),Z2035,(R u57 Z2920 57)⟩,⟨⟨Z508,Z4039,Z508,Z508⟩,(R u121 (R u91 Z1277 91) 121),(R Z2270 u100 100),(R u57 Z3111 57)⟩,⟨(R Z670 u69 69),Z1536,Z2400,Z3420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,Z903,(R u101 Z1891 101),Z2771⟩,⟨⟨Z402,(R (R Z3911 u51 51) u115 115),Z402,Z402⟩,(R u21 Z1142 21),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨(R u91 Z544 91),Z4114,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1384 91),Z2329,Z3204⟩,⟨Z730,(R u63 Z1563 63),Z2450,Z3463⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,(R u101 Z1940 101),(R u63 Z2815 63)⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,Z1193,Z2156,(R u57 Z2952 57)⟩,⟨⟨(R Z587 u44 44),Z4138,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u28 Z1413 28),Z2351,Z3304⟩,⟨Z775,Z1635,Z2485,Z3561⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,(R Z1037 u92 92),(R u101 Z2000 101),(R Z2885 u64 64)⟩,⟨⟨Z489,Z3970,Z489,Z489⟩,Z1220,Z2217,(R u63 (R u57 Z3000 57) 63)⟩,⟨Z619,Z1507,Z2375,Z3325⟩,⟨Z794,(R u36 Z1724 36),Z2583,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,Z819,(R u36 Z1821 36),Z2686⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,(R u85 Z1105 85),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z512,(R (R Z4043 u51 51) u115 115),Z512,Z512⟩,Z1294,(R Z2275 u100 100),(R u121 Z3137 121)⟩,⟨Z698,Z1540,Z2412,Z3428⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,Z923,(R u37 Z1908 37),Z2790⟩,⟨⟨Z406,Z3918,Z406,Z406⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R u91 Z548 91),Z4120,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R u91 Z1390 91) u92 92),Z2335,Z3208⟩,⟨Z748,(R u91 Z1580 91),(R Z2459 u64 64),Z3508⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3821,(R u36 Z148 36),(R u36 Z148 36)⟩,Z989,(R u37 Z1961 37),(R (R (R Z2854 u115 115) u117 117) u127 127)⟩,⟨⟨Z469,Z3946,Z469,Z469⟩,Z1200,Z2167,(R u57 Z2956 57)⟩,⟨⟨Z598,Z4145,Z598,Z598⟩,(R u21 Z1449 21),Z2359,Z3308⟩,⟨Z780,Z1642,Z2541,Z3570⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3862,(R Z193 u100 100),(R Z193 u100 100)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2017 36),Z2901⟩,⟨⟨Z496,(R (R Z3974 u51 51) u115 115),Z496,Z496⟩,Z1225,Z2221,(R u121 (R u91 Z3029 91) 121)⟩,⟨Z647,Z1513,Z2382,Z3330⟩,⟨Z798,Z1729,Z2590,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,(R (R u36 Z1839 36) u44 44),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨(R Z348 u69 69),Z3896,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1109 85),(R Z2060 u100 100),(R u57 Z2928 57)⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,Z1313,(R u37 Z2285 37),(R Z3179 u64 64)⟩,⟨Z714,Z1544,Z2421,Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,Z927,Z1931,Z2796⟩,⟨⟨(R u1 Z417 1),Z3925,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1168 85),Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z555 91),Z4125,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u28 Z1405 28),Z2341,(R (R u63 Z3232 63) u64 64)⟩,⟨Z753,Z1587,Z2465,Z3519⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3825,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1018,(R u37 Z1974 37),Z2862⟩,⟨⟨Z475,Z3953,Z475,Z475⟩,Z1205,(R Z2191 u44 44),(R u121 Z2976 121)⟩,⟨⟨Z606,(R (R Z4152 u51 51) u115 115),Z606,Z606⟩,(R u85 Z1482 85),Z2367,(R Z3314 u127 127)⟩,⟨Z785,(R Z1653 u92 92),Z2562,Z3598⟩⟩,⟨⟨⟨Z285,Z3868,Z285,Z285⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2022 36),Z2909⟩,⟨⟨Z500,Z4019,Z500,Z500⟩,Z1230,Z2253,Z3095⟩,⟨Z654,Z1519,(R u63 Z2388 63),Z3337⟩,⟨Z807,Z1758,Z2647,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,(R u36 Z1770 36),(R u36 Z2663 36)⟩,⟨⟨(R Z296 u69 69),Z3877,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1080 21),(R u36 Z2029 36),(R u57 Z2916 57)⟩,⟨⟨Z505,Z4031,Z505,Z505⟩,(R u121 Z1268 121),Z2262,(R Z3104 u92 92)⟩,⟨(R Z666 u69 69),Z1530,Z2395,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R u37 Z1875 37),Z2767⟩,⟨⟨Z376,Z3908,Z376,Z376⟩,Z1129,(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z541 91),Z4075,(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1338 u92 92),(R u101 Z2316 101),Z3188⟩,⟨Z722,Z1553,Z2437,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3778,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z934 u81 81),(R u101 Z1937 101),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z443 65),(R (R Z3933 u51 51) u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R Z2141 u44 44),(R u57 Z2949 57)⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,(R u28 Z1410 28),Z2347,Z3301⟩,⟨Z771,Z1609,Z2478,Z3545⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,Z1027,(R u101 Z1988 101),(R Z2880 u64 64)⟩,⟨⟨Z480,Z3963,Z480,Z480⟩,Z1217,Z2200,(R u121 Z2981 121)⟩,⟨(R Z615 u92 92),Z1500,Z2372,Z3321⟩,⟨Z791,(R Z1658 u92 92),Z2571,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,Z816,(R (R (R Z1814 u97 97) u100 100) u115 115),(R u36 Z2667 36)⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,(R u21 Z1085 21),Z2045,(R u57 Z2921 57)⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,(R u121 Z1280 121),(R Z2271 u100 100),(R u57 Z3112 57)⟩,⟨Z671,Z1537,(R u63 Z2401 63),Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z904 u17 17),(R u101 Z1895 101),(R Z2776 u53 53)⟩,⟨⟨Z403,Z3914,Z403,Z403⟩,(R u21 Z1144 21),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,(R u91 Z1387 91),Z2330,Z3205⟩,⟨Z736,(R u63 Z1569 63),(R (R Z2456 u44 44) u64 64),Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z970 91),(R u101 Z1941 101),(R (R Z2829 u51 51) u53 53)⟩,⟨⟨Z463,Z3940,Z463,Z463⟩,Z1194,Z2164,(R u57 Z2953 57)⟩,⟨⟨Z592,Z4139,Z592,Z592⟩,(R u28 Z1414 28),Z2353,Z3305⟩,⟨Z777,Z1636,Z2487,Z3564⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3859,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1039 u92 92),Z2009,Z2888⟩,⟨⟨Z491,Z3971,Z491,Z491⟩,Z1221,Z2218,(R u57 Z3002 57)⟩,⟨Z622,Z1510,Z2376,Z3326⟩,⟨Z795,(R u36 Z1726 36),Z2586,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,(R u36 Z1822 36),Z2688⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,(R u85 Z1106 85),Z2057,(R u57 Z2925 57)⟩,⟨⟨Z516,Z4046,Z516,Z516⟩,(R u28 Z1300 28),Z2276,(R u121 Z3138 121)⟩,⟨Z700,Z1541,Z2413,Z3430⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,Z924,(R u37 Z1910 37),Z2792⟩,⟨⟨(R u1 Z408 1),Z3919,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨(R u91 Z550 91),Z4121,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R u91 Z1391 91) u92 92),Z2336,Z3209⟩,⟨Z749,Z1582,(R (R Z2460 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3822,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u28 Z1000 28),(R u37 Z1969 37),(R (R (R Z2858 u115 115) u117 117) u127 127)⟩,⟨⟨Z471,Z3950,Z471,Z471⟩,Z1201,Z2168,(R u121 Z2973 121)⟩,⟨⟨Z600,Z4146,Z600,Z600⟩,(R u21 Z1458 21),Z2361,Z3309⟩,⟨Z781,Z1646,Z2547,Z3583⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,(R u85 Z1060 85),(R u36 Z2018 36),Z2902⟩,⟨⟨Z497,Z3977,Z497,Z497⟩,Z1226,Z2222,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z648,Z1515,Z2383,Z3331⟩,⟨Z804,Z1732,Z2591,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,Z824,(R (R u36 Z1840 36) u44 44),Z2753⟩,⟨⟨(R Z349 u69 69),Z3897,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1110 85),(R Z2062 u100 100),(R u57 Z2929 57)⟩,⟨⟨Z530,Z4069,Z530,Z530⟩,Z1331,Z2299,(R Z3180 u64 64)⟩,⟨Z718,Z1545,Z2426,Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,Z929,(R u101 Z1932 101),Z2797⟩,⟨⟨(R u65 Z434 65),Z3929,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),Z2135,(R u121 Z2945 121)⟩,⟨⟨Z556,(R (R Z4126 u51 51) u115 115),Z556,Z556⟩,(R u28 Z1406 28),Z2342,(R (R u63 Z3233 63) u64 64)⟩,⟨Z755,(R u91 Z1591 91),Z2471,Z3521⟩⟩,⟨⟨⟨Z162,Z3826,Z162,Z162⟩,Z1019,Z1983,Z2863⟩,⟨⟨Z476,(R (R Z3954 u51 51) u115 115),Z476,Z476⟩,Z1213,(R Z2192 u44 44),(R u121 Z2977 121)⟩,⟨⟨Z609,Z4162,Z609,Z609⟩,(R u85 Z1487 85),Z2368,(R Z3315 u127 127)⟩,⟨Z786,(R Z1654 u92 92),Z2563,Z3608⟩⟩,⟨⟨⟨Z287,Z3873,Z287,Z287⟩,Z1076,(R u36 Z2023 36),Z2910⟩,⟨⟨Z501,Z4024,Z501,Z501⟩,Z1231,Z2255,(R Z3100 u92 92)⟩,⟨Z656,Z1520,Z2389,Z3339⟩,⟨Z808,(R (R Z1759 u97 97) u100 100),Z2658,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,(R u36 Z1774 36),(R u36 Z2664 36)⟩,⟨⟨(R Z297 u69 69),Z3878,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1081 21),(R u36 Z2030 36),(R u57 Z2917 57)⟩,⟨⟨Z506,Z4032,Z506,Z506⟩,(R u121 Z1271 121),Z2265,Z3105⟩,⟨(R Z668 u69 69),Z1532,(R u63 Z2398 63),Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2768⟩,⟨⟨Z400,Z3909,Z400,Z400⟩,(R u21 Z1131 21),(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨⟨Z542,Z4076,Z542,Z542⟩,(R Z1340 u92 92),(R u101 Z2317 101),Z3199⟩,⟨Z723,(R u63 Z1557 63),Z2439,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3780,(R u65 Z127 65),(R u65 Z127 65)⟩,Z936,(R u101 Z1938 101),Z2806⟩,⟨⟨(R u65 Z447 65),Z3936,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,Z2142,(R u57 Z2950 57)⟩,⟨⟨Z566,(R (R Z4134 u51 51) u115 115),Z566,Z566⟩,(R u28 Z1411 28),Z2348,Z3302⟩,⟨Z772,(R u28 Z1612 28),Z2482,Z3546⟩⟩,⟨⟨⟨Z179,Z3833,Z179,Z179⟩,Z1031,(R u101 Z1995 101),(R Z2881 u64 64)⟩,⟨⟨Z486,Z3964,Z486,Z486⟩,Z1218,Z2203,(R u121 Z2982 121)⟩,⟨(R Z616 u92 92),Z1501,Z2373,Z3322⟩,⟨Z792,Z1712,Z2579,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,Z817,(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z2669 u51 51)⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,(R u85 Z1103 85),Z2046,(R u57 Z2922 57)⟩,⟨⟨Z510,Z4041,Z510,Z510⟩,Z1288,(R Z2273 u100 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z678,Z1538,(R u63 Z2402 63),Z3425⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,Z920,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2777 u53 53)⟩,⟨⟨Z404,Z3915,Z404,Z404⟩,(R u21 Z1145 21),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨(R u91 Z546 91),Z4116,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R u91 Z1388 91) u92 92),Z2332,Z3206⟩,⟨Z741,(R u63 Z1573 63),(R Z2457 u44 44),Z3471⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,(R u91 Z979 91),(R u37 Z1959 37),Z2842⟩,⟨⟨Z465,Z3943,Z465,Z465⟩,Z1197,Z2165,(R u57 Z2954 57)⟩,⟨⟨Z595,(R (R Z4141 u51 51) u115 115),Z595,Z595⟩,(R u28 (R Z1416 u27 27) 28),Z2354,Z3306⟩,⟨Z778,Z1640,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3566⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3860,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1040 u92 92),Z2011,Z2897⟩,⟨⟨Z492,Z3972,Z492,Z492⟩,Z1222,Z2219,(R u63 (R u57 Z3011 57) 63)⟩,⟨(R Z643 u5 5),Z1511,Z2377,Z3327⟩,⟨Z796,(R u36 Z1727 36),Z2588,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,(R u36 Z1824 36),Z2691⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,(R u85 Z1107 85),(R Z2058 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,(R u28 Z1302 28),(R u37 Z2278 37),Z3158⟩,⟨Z702,Z1542,Z2415,Z3433⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,Z925,(R u37 Z1911 37),Z2793⟩,⟨⟨(R u1 Z411 1),Z3922,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z551,Z4122,Z551,Z551⟩,(R (R u91 Z1392 91) u92 92),Z2339,Z3210⟩,⟨Z751,(R u91 Z1584 91),(R (R Z2461 u44 44) u64 64),Z3515⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3823,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u28 Z1007 28),(R u37 Z1970 37),Z2859⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,Z1202,Z2169,(R u121 Z2974 121)⟩,⟨⟨Z602,(R (R Z4150 u51 51) u115 115),Z602,Z602⟩,(R u85 Z1475 85),Z2362,Z3310⟩,⟨Z783,Z1648,Z2548,Z3586⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3864,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1062 85),Z2019,Z2907⟩,⟨⟨Z498,Z3978,Z498,Z498⟩,Z1227,Z2250,Z3052⟩,⟨Z650,Z1516,(R u63 Z2385 63),Z3333⟩,⟨Z805,Z1755,Z2592,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,(R (R u36 Z1842 36) u44 44),Z2764⟩,⟨⟨(R Z352 u69 69),Z3901,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1111 85),(R Z2063 u100 100),(R u121 Z2930 121)⟩,⟨⟨(R Z533 u27 27),Z4070,(R Z533 u27 27),(R Z533 u27 27)⟩,(R Z1335 u92 92),(R u101 Z2304 101),(R Z3181 u64 64)⟩,⟨Z719,Z1546,(R Z2429 u127 127),Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z931 u81 81),(R u101 Z1933 101),Z2799⟩,⟨⟨(R u65 Z437 65),Z3930,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R Z2138 u44 44),Z2946⟩,⟨⟨(R u91 Z557 91),Z4129,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u28 Z1407 28),Z2343,(R (R u63 Z3234 63) u64 64)⟩,⟨Z757,(R u91 Z1596 91),Z2473,Z3522⟩⟩,⟨⟨⟨Z172,Z3827,Z172,Z172⟩,Z1021,(R u101 Z1985 101),Z2866⟩,⟨⟨Z477,Z3957,Z477,Z477⟩,Z1214,(R Z2193 u44 44),(R u121 Z2978 121)⟩,⟨⟨(R Z612 u92 92),Z4163,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1488 85),Z2369,Z3317⟩,⟨Z787,(R Z1655 u92 92),Z2565,Z3609⟩⟩,⟨⟨⟨Z288,Z3874,Z288,Z288⟩,(R u21 Z1077 21),(R u36 Z2024 36),Z2911⟩,⟨⟨Z502,Z4025,Z502,Z502⟩,(R u57 Z1245 57),Z2256,(R Z3101 u92 92)⟩,⟨Z657,Z1521,(R u63 Z2390 63),Z3341⟩,⟨Z809,(R (R Z1760 u97 97) u100 100),(R u36 Z2659 36),Z3665⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
