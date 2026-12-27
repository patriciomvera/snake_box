import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2695509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 35736342749201) (lf 548899) (lf 35736342749201) (lf 35736342749201)) (lf 139100906021021) (lf 68725718605909)) (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 12214730806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713432342661) (lf 1062975421309026468)) (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992653) (lf 15033262176) (lf 12684992653) (lf 12684992653)) (lf 1695939) (lf 62129722662957)) (node (node (lf 10330573011789929414664) (lf 10200834072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 846776247694688404) (lf 51132995625029) (lf 8121147479))) (node (node (node (lf 1597587) (lf 3522833) (lf 1597587) (lf 1597587)) (node (lf 106113677910161) (lf 1925155) (lf 106113677910161) (lf 106113677910161)) (lf 4228341815) (lf 53332690001951)) (node (node (lf 9887797121270329483268) (lf 3195205) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26940786663433) (lf 13422362691) (lf 26940786663433) (lf 26940786663433)) (lf 56630687948871) (lf 9076870067985174806694)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 1925232) (lf 16040452263) (lf 16040452263)) (lf 13758931085) (lf 131407344877774)) (node (node (lf 102815008792731) (lf 10201464856) (lf 102815008792731) (lf 102815008792731)) (lf 16711606453) (lf 48934106488855) (lf 16712130793))) (node (node (node (lf 11074117765) (lf 3211553) (lf 11074117765) (lf 11074117765)) (node (lf 811043) (lf 117659019165736) (lf 811043) (lf 811043)) (lf 35738221944865) (lf 1843297)) (node (node (lf 113810124972175) (lf 3260747) (lf 113810124972175) (lf 113810124972175)) (node (lf 15637749897) (lf 1597552) (lf 15637749897) (lf 15637749897)) (lf 8486466157489704943750) (lf 66527500738601)) (node (node (lf 17044108140551) (lf 3441021) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783057) (lf 16040714439) (lf 974931)) (node (node (lf 88521223397525) (lf 125354795368476) (lf 88521223397525) (lf 88521223397525)) (lf 16711491737) (lf 9076798001593970114710) (lf 16980590828))) (node (node (node (lf 11208417415) (lf 3244331) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 7674638256168252850312) (lf 3539287) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1532067) (lf 125358553464916) (lf 1532067) (lf 1532067)) (lf 128107132035269) (lf 1117020816129425608)) (node (node (lf 118208171532435) (lf 105562780467216) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 114912724066449) (lf 1859795)) (node (node (lf 122606352326811) (lf 117658348077086) (lf 122606352326811) (lf 122606352326811)) (lf 12550824091) (lf 66526963769417) (lf 991297)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 53328528777241) (lf 13422362659) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 53332555767837)) (node (node (lf 110510650499207) (lf 3359035) (lf 110510650499207) (lf 110510650499207)) (node (lf 127004935774343) (lf 13087801408) (lf 127004935774343) (lf 127004935774343)) (lf 125908377247941) (lf 56631493189671)) (node (node (lf 46730922074117) (lf 3408231) (lf 46730922074117) (lf 46730922074117)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 1679437) (lf 139104127590573)) (node (node (lf 10805780631) (lf 100065759117336) (lf 10805780631) (lf 10805780631)) (lf 11437512784544503578662) (lf 102762974726248130400632900) (lf 974903))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938201) (lf 1335408) (lf 123705863938201) (lf 123705863938201)) (lf 96111964126363120197550110) (lf 52232909938719)) (node (node (lf 112710479093893) (lf 3342661) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920940892388331929636) (lf 14362001475) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 117108525670533) (lf 3473779) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 16913358972) (lf 1450033) (lf 1450033)) (lf 5436465223) (lf 7584210993)) (node (node (lf 837756402579759250) (lf 10469269532) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282306713) (lf 103367511432038939215151126) (lf 8389615707))) (node (node (node (lf 13221798021) (lf 3260709) (lf 13221798021) (lf 13221798021)) (node (lf 1859747) (lf 11275165736) (lf 1859747) (lf 1859747)) (lf 12953575613) (lf 106389051217826615441096736)) (node (node (lf 927828394321764486) (lf 3211601) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 483373) (lf 16913031292) (lf 483373) (lf 483373)) (lf 57729259986953) (lf 62129453998121)) (node (node (lf 47830433718279) (lf 3383707) (lf 47830433718279) (lf 47830433718279)) (lf 864788446912544936) (lf 16040714383) (lf 1007667)) (node (node (lf 720662262378037388) (lf 136349911810076) (lf 720662262378037388) (lf 720662262378037388)) (lf 1116992775226982552) (lf 48934106603545) (lf 16980476092))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 136351522422836) (lf 125906229436549) (lf 125906229436549)) (lf 1613893) (lf 57731139018789)) (node (node (lf 10134659219) (lf 3293533) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 1117020815994978472)) (node (node (lf 118209782210711) (lf 116557896908816) (lf 118209782210711) (lf 118209782210711)) (lf 33538661720085) (lf 1728595) (lf 8121131109)) (node (node (lf 8191075032088930599054) (lf 10604077086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738222026805) (lf 1794139) (lf 8389599345)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820312) (lf 14362001443) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 7084401006900703232156) (lf 68725718556701)) (node (node (lf 110511187370117) (lf 3309885) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875298439) (lf 123158187999296) (lf 127005875298439) (lf 127005875298439)) (lf 8412634141899923931268) (lf 108203214782563847118569510)) (node (node (lf 46732801122309) (lf 3539303) (lf 46732801122309) (lf 46732801122309)) (node (lf 3154436111) (lf 15301738596) (lf 3154436111) (lf 3154436111)) (lf 6241755205) (lf 1957999)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (lf 93696104730988573316399126) (lf 102762974726246480931749908) (lf 16712130791))) (node (node (node (lf 2483200005) (lf 3522841) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 16912769148) (lf 123705863905425) (lf 123705863905425)) (lf 106115691372703) (lf 123710025195735)) (node (node (lf 17043571204103) (lf 3375433) (lf 17043571204103) (lf 17043571204103)) (node (lf 11342766245) (lf 15301640259) (lf 11342766245) (lf 11342766245)) (lf 118210990497927) (lf 62129454243881)) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605737) (lf 7449731143) (lf 7583965233)) (node (node (lf 981886983952621714) (lf 100066027552796) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953493657) (lf 122609976631495) (lf 8255135803))) (node (node (node (lf 2617319431) (lf 3227943) (lf 2617319431) (lf 2617319431)) (node (lf 29139809902597) (lf 100067638165556) (lf 29139809902597) (lf 29139809902597)) (lf 12953559201) (lf 15101313184)) (node (node (lf 82209907429028706310520840) (lf 3424597) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 876591) (lf 125357748158536) (lf 876591) (lf 876591)) (lf 99135164195684672269221896) (lf 128108608659625)) (node (node (lf 47832447049751) (lf 83572547584016) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 44535388905489) (lf 111830139851395718072385586)) (node (node (lf 846764701413179532) (lf 92369580261406) (lf 846764701413179532) (lf 846764701413179532)) (lf 4228358203) (lf 66526426882121) (lf 7449862207))) (node (node (node (lf 40134925950983) (lf 3309875) (lf 40134925950983) (lf 40134925950983)) (node (lf 30239724216359) (lf 13087719478) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692805) (lf 107598678058756990325784612)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 4094009357) (lf 126458199326806) (lf 4094009357) (lf 4094009357)) (lf 647245) (lf 1007723)) (node (node (lf 1253401) (lf 126453501706256) (lf 1253401) (lf 1253401)) (lf 11363716796102272647188) (lf 5839151123) (lf 8389566549)) (node (node (lf 8191210140077751713934) (lf 11274616867) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738221977629) (lf 8255135771) (lf 8389402689)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 15301640227) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211743) (lf 53332690034775)) (node (node (lf 6198790635083801870468) (lf 3408193) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 15772155968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702671) (lf 15435956326) (lf 11879702671) (lf 11879702671)) (lf 7315496973) (lf 7449927759)) (node (node (lf 10404368998033204142098) (lf 125354526933016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 117112082825364) (lf 16577781943))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 11274838056) (lf 1335331) (lf 1335331)) (lf 860289795624386718) (lf 123710025097375)) (node (node (lf 9961593105864873598982) (lf 3539273) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11879653541) (lf 876611) (lf 11879653541) (lf 11879653541)) (lf 127007486173319) (lf 66528037642341)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 14966989007) (lf 958547)) (node (node (lf 51131384602653) (lf 109961632350236) (lf 51131384602653) (lf 51131384602653)) (lf 16711590041) (lf 999917328870719638) (lf 2072701))) (node (node (node (lf 4765048839) (lf 3457321) (lf 4765048839) (lf 4765048839)) (node (lf 55528894275589) (lf 109963242962996) (lf 55528894275589) (lf 55528894275589)) (lf 565315) (lf 1859683)) (node (node (lf 114910844690577) (lf 3359063) (lf 114910844690577) (lf 114910844690577)) (node (lf 1417379) (lf 136352864600136) (lf 1417379) (lf 1417379)) (lf 99135754527527676485861384) (lf 136904835899593)) (node (node (lf 87421443301511) (lf 10939924496) (lf 87421443301511) (lf 87421443301511)) (lf 3691405331) (lf 101553901350691461298487312) (lf 2023603)) (node (node (lf 86441664369572614550798358) (lf 10603749406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8254873627) (lf 53332287332377) (lf 1024097))) (node (node (node (lf 22541666230281) (lf 3473717) (lf 22541666230281) (lf 22541666230281)) (node (lf 56627600613383) (lf 123157516910646) (lf 56627600613383) (lf 56627600613383)) (lf 97926090784102505085681668) (lf 130307497435301)) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 136353804124246) (lf 15906250925) (lf 15906250925)) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 48929945346057) (lf 136349106503696) (lf 48929945346057) (lf 48929945346057)) (lf 12148170901) (lf 14295916691) (lf 7852433461)) (node (node (lf 35736342749213) (lf 12214255651) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810909) (lf 14698569883) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 1597475) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 51133398294557)) (node (node (lf 79791760605864921497911300) (lf 3473719) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377215173) (lf 1892455)) (node (node (lf 29139004497941) (lf 3506533) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 15772418144) (lf 15906349229) (lf 15906349229)) (lf 1794255) (lf 68726792429645)) (node (node (lf 10330573015638421454856) (lf 10939990040) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1499191) (lf 51133264076869) (lf 8121147447))) (node (node (node (lf 873787397950718084) (lf 3391763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954577) (lf 1335403) (lf 123705863954577) (lf 123705863954577)) (lf 34638307647519) (lf 6510338127)) (node (node (lf 9887797121271134789636) (lf 3227973) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 57727112241161) (lf 13423370312) (lf 57727112241161) (lf 57727112241161)) (lf 56630687883271) (lf 1908841)) (node (node (lf 117108257235077) (lf 3539313) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 16643981419) (lf 16040583343) (lf 16040583343)) (lf 15906480269) (lf 131407344681134)) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (lf 12953510057) (lf 52232641372183) (lf 16712122600))) (node (node (node (lf 13221601413) (lf 3244321) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 123156577386536) (lf 1351843) (lf 1351843)) (lf 4362575905) (lf 53332690051105)) (node (node (lf 96217938911367) (lf 3293515) (lf 96217938911367) (lf 96217938911367)) (node (lf 8560081976655523119240) (lf 16643981379) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 57731139051561)) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 13893165199) (lf 974899)) (node (node (lf 103914654638235) (lf 126454307012636) (lf 103914654638235) (lf 103914654638235)) (lf 864791196094234776) (lf 53332287348821) (lf 139105000063164))) (node (node (node (lf 13355901063) (lf 3260715) (lf 13355901063) (lf 13355901063)) (node (lf 99517145063557) (lf 126455917625396) (lf 99517145063557) (lf 99517145063557)) (lf 1630403) (lf 1876069)) (node (node (lf 7674638256168252833928) (lf 3178845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1053944579064430754) (lf 126458065109076) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 128106595131529) (lf 1117020816129425576)) (node (node (lf 118209782145171) (lf 9664225296) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 123709085556881) (lf 1859763)) (node (node (lf 122606352326799) (lf 123155906297886) (lf 122606352326799) (lf 122606352326799)) (lf 16845856923) (lf 53332287234073) (lf 925793)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 35736342700049) (lf 13423108168) (lf 35736342700049) (lf 35736342700049)) (lf 139100905971885) (lf 68725987057693)) (node (node (lf 110511187370119) (lf 3178813) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059360903) (lf 109964048269376) (lf 100617059360903) (lf 100617059360903)) (lf 117111747289221) (lf 108203214782563847118798918)) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 5436448837) (lf 139104127393965)) (node (node (lf 10805780629) (lf 105563317338136) (lf 10805780629) (lf 10805780629)) (lf 11437512784544503578646) (lf 102762089264516544363790356) (lf 7986798679))) (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893777) (lf 16643981347) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405495) (lf 6376054863)) (node (node (lf 918828891648401540) (lf 3211591) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10920940888539839889416) (lf 14362894422) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 118211393167559) (lf 57731273498665)) (node (node (lf 117110136348821) (lf 3506547) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 16643981424) (lf 35737416622121) (lf 35737416622121)) (lf 6376005711) (lf 7584194641)) (node (node (lf 981871590655615122) (lf 10940022812) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711606441) (lf 103367511405016791359471638) (lf 8389615675))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 11275206696) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 123710025113761)) (node (node (lf 927837190414786694) (lf 3342673) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 876589) (lf 116561655005256) (lf 876589) (lf 876589)) (lf 44535120437257) (lf 66527500509225)) (node (node (lf 47832447000599) (lf 3441023) (lf 47832447000599) (lf 47832447000599)) (lf 797232803100295312) (lf 1712209) (lf 811091)) (node (node (lf 846764701413228692) (lf 138548935098396) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998272919339160) (lf 53332287348809) (lf 1007711))) (node (node (node (lf 13745036271623) (lf 3211569) (lf 13745036271623) (lf 13745036271623)) (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412161093) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 138552693194836) (lf 7315267629) (lf 7315267629)) (lf 1044945627757707400) (lf 893035)) (node (node (lf 118209782145159) (lf 117657408552976) (lf 118209782145159) (lf 118209782145159)) (lf 11363464594523139899412) (lf 5839167571) (lf 8121131093)) (node (node (lf 8191210140627843104918) (lf 10604118046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 6376104027) (lf 8389599297)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 14362632278) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 105181121531399715726917660)) (node (node (lf 110512261111941) (lf 3211583) (lf 110512261111941) (lf 110512261111941)) (node (lf 6715398561535624495238) (lf 125357211287616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412670172895966150788) (lf 108203214782563297027211302)) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 7315497029) (lf 7584211047)) (node (node (lf 17044376608787) (lf 116558433779736) (lf 17044376608787) (lf 17044376608787)) (lf 12282388631) (lf 102762974726248130400518164) (lf 16712130775))) (node (node (node (lf 4630683653) (lf 3244315) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454617) (lf 98967321215016) (lf 123708011454617) (lf 123708011454617)) (lf 106115691307167) (lf 123710025195679)) (node (node (lf 25840603766799) (lf 3408201) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653543) (lf 15302418532) (lf 11879653543) (lf 11879653543)) (lf 127007083520135) (lf 66527500755017)) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 26941055115281) (lf 5302181903) (lf 111225344864161882050265136)) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (lf 16711688373) (lf 122609976533143) (lf 16980599003))) (node (node (node (lf 4764803079) (lf 3309863) (lf 4764803079) (lf 4764803079)) (node (lf 55528894308389) (lf 105565196386356) (lf 55528894308389) (lf 55528894308389)) (lf 12953460897) (lf 123709957996704)) (node (node (lf 82209907429036952849072140) (lf 3473749) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 876603) (lf 126457259802696) (lf 876603) (lf 876603)) (lf 99135754491495030974873608) (lf 136904835915977)) (node (node (lf 47832446984199) (lf 85771570872336) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 62128917192777) (lf 2056439)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (lf 4094124083) (lf 48934106505241) (lf 14093861976347205419070))) (node (node (node (lf 13745036271621) (lf 3375413) (lf 13745036271621) (lf 13745036271621)) (node (lf 56628003282983) (lf 109963377180726) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715013) (lf 107598678076773038304034852)) (node (node (lf 12013756563) (lf 3539297) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 14362173526) (lf 7315365933) (lf 7315365933)) (lf 647235) (lf 1941739)) (node (node (lf 13745439023113) (lf 9664552976) (lf 13745439023113) (lf 13745439023113)) (lf 93091568025196665124454420) (lf 6107586579) (lf 8389566517)) (node (node (lf 1318945) (lf 11275624488) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 14967070931) (lf 8121098305)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 88521357598865) (lf 15302156388) (lf 88521357598865) (lf 88521357598865)) (lf 4362592311) (lf 6510338139)) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1384489) (lf 12885819456) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 14027432133) (lf 7449927727)) (node (node (lf 10404369013426501156891) (lf 126454038577176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953510069) (lf 117112082825364) (lf 16577650871))) (node (node (node (lf 11074084997) (lf 3490079) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 13087604776) (lf 303139) (lf 303139)) (lf 1581121) (lf 122610245099679)) (node (node (lf 87420906365063) (lf 3162443) (lf 87420906365063) (lf 87420906365063)) (node (lf 11342749833) (lf 1925187) (lf 11342749833) (lf 11342749833)) (lf 127008023044231) (lf 62129454227529)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (lf 62125695639569) (lf 16040730831) (lf 958515)) (node (node (lf 85837127663781805736280084) (lf 116558702215196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953395353) (lf 1108007568553951382) (lf 8389501021))) (node (node (node (lf 10134560903) (lf 3522857) (lf 10134560903) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 116560312827956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 581699) (lf 6913040483)) (node (node (lf 6493974569610265067656) (lf 3408215) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1532077) (lf 138551887888456) (lf 1532077) (lf 1532077)) (lf 114912455614661) (lf 136904835899561)) (node (node (lf 118208171548823) (lf 92368640737296) (lf 118208171548823) (lf 118208171548823)) (lf 92484965266054652776169490) (lf 123709085573321) (lf 2056419)) (node (node (lf 86441664369572614550798350) (lf 13087522846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 94905178124558541550665754) (lf 66526426865737) (lf 1024065))) (node (node (node (lf 40133852274697) (lf 3506485) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (lf 97926681079912863791333380) (lf 1062977070778040516)) (node (node (lf 15944596496403) (lf 3342691) (lf 15944596496403) (lf 15944596496403)) (node (lf 12684992677) (lf 138552827412566) (lf 12684992677) (lf 12684992677)) (lf 1695949) (lf 1941613)) (node (node (lf 10330320810210796666888) (lf 138548129792016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685058213) (lf 14698602707) (lf 2023543)) (node (node (lf 18144022437905) (lf 12215148598) (lf 18144022437905) (lf 18144022437905)) (lf 95509714830349899919622172) (lf 16846119067) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 286725) (lf 286725)) (node (lf 18143888220177) (lf 1335363) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472885) (lf 53332555767885)) (node (node (lf 84122371432583) (lf 3506487) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (lf 117111478853765) (lf 57731273482279)) (node (node (lf 46731190542357) (lf 3539301) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218125) (lf 15033303136) (lf 15906218125) (lf 15906218125)) (lf 1794243) (lf 110016824881924623630434348)) (node (node (lf 10330573015638421438472) (lf 92369177608216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 34638307581975) (lf 64327403610133) (lf 974951))) (node (node (node (lf 1089541) (lf 3490067) (lf 1089541) (lf 1089541)) (node (lf 123708011454623) (lf 1925283) (lf 123708011454623) (lf 123708011454623)) (lf 4228309039) (lf 6510338079)) (node (node (lf 86321394720901) (lf 3260741) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112224777) (lf 14227767363) (lf 57727112224777) (lf 57727112224777)) (lf 98530627489893313900199942) (lf 62129454243941)) (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452239) (lf 16644923512) (lf 16040452239) (lf 16040452239)) (lf 1062963875027648652) (lf 7584211053)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 12953510041) (lf 103367511432038939215151174) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 125355600674856) (lf 1368227) (lf 1368227)) (lf 4362477601) (lf 6510338129)) (node (node (lf 113810124955783) (lf 3342667) (lf 113810124955783) (lf 113810124955783)) (node (lf 385069) (lf 16644595832) (lf 385069) (lf 385069)) (lf 44535120453701) (lf 66528037642313)) (node (node (lf 47830836387863) (lf 3539325) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 16040845519) (lf 1007715)) (node (node (lf 103914386186389) (lf 10469859356) (lf 103914386186389) (lf 103914386186389)) (lf 1116998272919437480) (lf 48934106603593) (lf 16980590780))) (node (node (node (lf 13356032135) (lf 3309867) (lf 13356032135) (lf 13356032135)) (node (lf 125905424130181) (lf 12080472116) (lf 125905424130181) (lf 125905424130181)) (lf 1728707) (lf 57731139264549)) (node (node (lf 1543675923) (lf 3244381) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 15772319828) (lf 1417261) (lf 1417261)) (lf 1044949476249747652) (lf 1049465172316979368)) (node (node (lf 100615985488007) (lf 13087408144) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 123709085524113) (lf 1728691)) (node (node (lf 122606218076311) (lf 125354929586206) (lf 122606218076311) (lf 122606218076311)) (lf 9224227824150620029082) (lf 66526963769369) (lf 925761)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 53328528744465) (lf 14227767331) (lf 53328528744465) (lf 53328528744465)) (lf 139100905971869) (lf 68725718556749)) (node (node (lf 110512261111943) (lf 3244349) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (lf 125908377182341) (lf 108203214782563847118798886)) (node (node (lf 29139004465157) (lf 3457383) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449485359) (lf 15301697636) (lf 7449485359) (lf 7449485359)) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 10268876937) (lf 10201096216) (lf 10268876937) (lf 10268876937)) (lf 11437512780695877238806) (lf 102762974726248130400632852) (lf 7986798647))) (node (node (node (lf 4630585349) (lf 3473689) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938193) (lf 16644333688) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405471) (lf 52232641437727)) (node (node (lf 918828892453732493) (lf 3227975) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10920940892388331929608) (lf 15033172035) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 127007486189767) (lf 66528037642343)) (node (node (lf 117110136283269) (lf 3539315) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189333009) (lf 16912449648) (lf 26941189333009) (lf 26941189333009)) (lf 7449747535) (lf 7584194609)) (node (node (lf 981886983952629915) (lf 92369446043676) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711606425) (lf 103367511432038939215052822) (lf 1007707))) (node (node (node (lf 1105927) (lf 3326245) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 12953575585) (lf 15101313232)) (node (node (lf 927837191354310790) (lf 3375445) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 385059) (lf 117661166649416) (lf 385059) (lf 385059)) (lf 57729259970569) (lf 136904835916005)) (node (node (lf 47832446984211) (lf 3506559) (lf 47832446984211) (lf 47832446984211)) (lf 864788446912544912) (lf 53331750412361) (lf 811059)) (node (node (lf 846764701413228684) (lf 10603487262) (lf 846764701413228684) (lf 846764701413228684)) (lf 1116998272785121432) (lf 66526963769431) (lf 778303))) (node (node (node (lf 22541666164743) (lf 3326257) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412490009117514285188) (lf 105565330604086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505183301) (lf 107598678076773038304280644)) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 123159664394326) (lf 4094009381) (lf 4094009381)) (lf 1044949476249747592) (lf 909419)) (node (node (lf 6715326495144419672198) (lf 123154966773776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363716799950764785700) (lf 6107603027) (lf 8121131061)) (node (node (lf 8191210140627843104910) (lf 136350046027806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570860085) (lf 8255152219) (lf 8389533793)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 15033172003) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244535) (lf 105181121517887267174711324)) (node (node (lf 110511187435657) (lf 3309887) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486285992611741450374) (lf 126456722931776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 128108608413863)) (node (node (lf 86321931657363) (lf 3244397) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 5167947789) (lf 62129856897103)) (node (node (lf 32437673631771) (lf 117657945423896) (lf 32437673631771) (lf 32437673631771)) (lf 12819292327) (lf 14295908548) (lf 16712130743))) (node (node (node (lf 4630814725) (lf 3277083) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454609) (lf 100066832859176) (lf 123708011454609) (lf 123708011454609)) (lf 105015642808479) (lf 123710025162959)) (node (node (lf 43432789811215) (lf 3457353) (lf 43432789811215) (lf 43432789811215)) (node (lf 11342766217) (lf 15435874371) (lf 11342766217) (lf 11342766217)) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695672361) (lf 7449862223) (lf 974965)) (node (node (lf 33537319477275) (lf 10469531676) (lf 33537319477275) (lf 33537319477275)) (lf 12148088985) (lf 135804653068439) (lf 16980598971))) (node (node (node (lf 2617434119) (lf 3375401) (lf 2617434119) (lf 2617434119)) (node (lf 55528088969221) (lf 12080144436) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305052832) (lf 123709957996704)) (node (node (lf 82209907429036952849072136) (lf 3490133) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 10994736881380318609442) (lf 13422649416) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 99135754527523827993837576) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 86871082516496) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 53331750363153) (lf 2023651)) (node (node (lf 52229017165847) (lf 100066161770526) (lf 52229017165847) (lf 52229017165847)) (lf 8254890043) (lf 66526426882073) (lf 1024121))) (node (node (node (lf 22541666164741) (lf 3391797) (lf 22541666164741) (lf 22541666164741)) (node (lf 30239321546759) (lf 116560447045686) (lf 30239321546759) (lf 30239321546759)) (lf 55531042086981) (lf 130307766132933)) (node (node (lf 14161240211) (lf 3195235) (lf 14161240211) (lf 14161240211)) (node (lf 7315234829) (lf 15772336214) (lf 7315234829) (lf 7315234829)) (lf 745551) (lf 1958123)) (node (node (lf 18143619768329) (lf 15771762704) (lf 18143619768329) (lf 18143619768329)) (lf 11363716799950764670996) (lf 14430150867) (lf 7852564565)) (node (node (lf 18144022470681) (lf 12080021539) (lf 18144022470681) (lf 18144022470681)) (lf 33538661785629) (lf 16846151899) (lf 8120967233)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 15435874339) (lf 106113677910169) (lf 106113677910169)) (lf 4362592287) (lf 53332690001999)) (node (node (lf 7379454317793767399558) (lf 3547567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (lf 47833655336967) (lf 9076843046387410583718)) (node (node (lf 117110136283283) (lf 3375473) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 10404369013426501148690) (lf 10201423896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12282405033) (lf 14295793812) (lf 2039929))) (node (node (node (lf 13221568645) (lf 3522847) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 109962437656616) (lf 319523) (lf 319523)) (lf 35738356260913) (lf 122609976598687)) (node (node (lf 96216999387271) (lf 3195211) (lf 96216999387271) (lf 96216999387271)) (node (lf 15637749925) (lf 1597547) (lf 15637749925) (lf 15637749925)) (lf 7896134315035445444742) (lf 62129454227497)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 91882494649641645491191824) (lf 14027448463) (lf 1007735)) (node (node (lf 85837127663780156267462668) (lf 117658213859356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16711688361) (lf 1108003719927611542) (lf 114852565098911132447113276))) (node (node (node (lf 11208302727) (lf 3162411) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 117659824472116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 680003) (lf 106993846205060452603936802)) (node (node (lf 7674638247921714299016) (lf 3473751) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1433763) (lf 117661971955796) (lf 1433763) (lf 1433763)) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 118207768879239) (lf 98965710602256) (lf 118207768879239) (lf 118207768879239)) (lf 12282405043) (lf 123709085573265) (lf 2056403)) (node (node (lf 86441664369572614550765582) (lf 109961766567966) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12819341499) (lf 48933972287513) (lf 991345))) (node (node (node (lf 40134926016521) (lf 3522869) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540137479) (lf 126456051843126) (lf 56628540137479) (lf 56628540137479)) (lf 117111747322053) (lf 1062977070778040484)) (node (node (lf 29138736029715) (lf 3375461) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611185293) (lf 125359358771296) (lf 11611185293) (lf 11611185293)) (lf 1679555) (lf 68727060930661)) (node (node (lf 84628054144109948558278664) (lf 85772107743256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685058197) (lf 14430134419) (lf 991351)) (node (node (lf 35736342749209) (lf 12885426211) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 1126021967331868826) (lf 3195139))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 1597603) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 68725987057749)) (node (node (lf 92918464454791) (lf 3522871) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 12885450816) (lf 127005338443943) (lf 127005338443943)) (lf 125907571875973) (lf 57731273252903)) (node (node (lf 29138736029701) (lf 3359079) (lf 29138736029701) (lf 29138736029701)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 10268893333) (lf 98966247473176) (lf 10268893333) (lf 10268893333)) (lf 11437260579116744491030) (lf 51132995510293) (lf 974935))) (node (node (node (lf 872488965) (lf 3277077) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 917539) (lf 106113677893785) (lf 106113677893785)) (lf 4228309023) (lf 6376087639)) (node (node (lf 95118293049477) (lf 3293509) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920688686960707141640) (lf 14228676692) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98531217785703672605851654) (lf 66527500755045)) (node (node (lf 99516339626117) (lf 3391859) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959783715618958) (lf 16912449643) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1695823) (lf 62129856946225)) (node (node (lf 120409073901723) (lf 86871887822876) (lf 120409073901723) (lf 120409073901723)) (lf 16711688375) (lf 103366625961301253300994070) (lf 1024123))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 126455112319016) (lf 1466531) (lf 1466531)) (lf 11806208975238779502624) (lf 6510321697)) (node (node (lf 113811198828687) (lf 3178833) (lf 113811198828687) (lf 113811198828687)) (node (lf 368675) (lf 16912449603) (lf 368675) (lf 368675)) (lf 40136939708425) (lf 66528037642281)) (node (node (lf 30238247673863) (lf 3359103) (lf 30238247673863) (lf 30238247673863)) (lf 106114751733905) (lf 14966972559) (lf 1007699)) (node (node (lf 103914654638229) (lf 10469900316) (lf 103914654638229) (lf 103914654638229)) (lf 1116998272919437464) (lf 66526426882133) (lf 139105000063164))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 12080513076) (lf 125906229502117) (lf 125906229502117)) (lf 1859779) (lf 55531981545509)) (node (node (lf 82814444134824463330082835) (lf 3277149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 14227996756) (lf 3288703013) (lf 3288703013)) (lf 936859236700815496) (lf 1117020816129196200)) (node (node (lf 118208171532423) (lf 109960827043856) (lf 118208171532423) (lf 118208171532423)) (lf 29140480991253) (lf 941365585509941392) (lf 1126035161941164210)) (node (node (lf 7010483411371519295630) (lf 126454441230366) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1548349) (lf 66526426767385) (lf 794689)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53330676293657) (lf 14228414548) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 51132995575837)) (node (node (lf 110510650499205) (lf 3277117) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005338427527) (lf 117660629778496) (lf 127005338427527) (lf 127005338427527)) (lf 7822338331541218279556) (lf 108203214755541699262988326)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 15772450916) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 1135037413930401964)) (node (node (lf 720660063086346376) (lf 13087473688) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437512784544503480342) (lf 102762974708232082422267924) (lf 7986667575))) (node (node (node (lf 4630618117) (lf 3490073) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 16912449571) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 6376054815)) (node (node (lf 918828892453707908) (lf 3342663) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10920940892388331913224) (lf 15033983072) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 138555109113976) (lf 62125695688745) (lf 62125695688745)) (lf 6375989319) (lf 62129722499121)) (node (node (lf 981886983818403986) (lf 98966515908636) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953493673) (lf 103367511432038389123694614) (lf 1007675))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1543577607) (lf 1543577607)) (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (lf 12953559217) (lf 123709957996704)) (node (node (lf 44533509529617) (lf 3391829) (lf 44533509529617) (lf 44533509529617)) (node (lf 483375) (lf 123158724870216) (lf 483375) (lf 483375)) (lf 99135754527527676485877828) (lf 128108608659657)) (node (node (lf 47830836371463) (lf 3539327) (lf 47830836371463) (lf 47830836371463)) (lf 1466419) (lf 62127843434569) (lf 679987)) (node (node (lf 846763051944411276) (lf 10940039198) (lf 846763051944411276) (lf 846763051944411276)) (lf 1531963) (lf 53332287348761) (lf 8255168575))) (node (node (node (lf 40133852209159) (lf 3277107) (lf 40133852209159) (lf 40133852209159)) (node (lf 1368103) (lf 12214362166) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 107598678076773038304280612)) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 1044949476249731208) (lf 876643)) (node (node (lf 7896026202252887867526) (lf 125353990062096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363716799950764785684) (lf 5704933395) (lf 8389566565)) (node (node (lf 8191210140627843072142) (lf 138549069316126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977645) (lf 6376087635) (lf 8389533761)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 15033720928) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211759) (lf 1826911)) (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 12885778496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 15435915366) (lf 11879702695) (lf 11879702695)) (lf 7315628109) (lf 62129856897071)) (node (node (lf 50029859676187) (lf 123155503644696) (lf 50029859676187) (lf 50029859676187)) (lf 12282290327) (lf 14295908500) (lf 16577781975))) (node (node (node (lf 9463472261) (lf 3326235) (lf 9463472261) (lf 9463472261)) (node (lf 7084274890716363292816) (lf 105564391079976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864796144299262110) (lf 123710025162911)) (node (node (lf 9961593105863934074886) (lf 3490121) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 15637749927) (lf 15436636262) (lf 15637749927) (lf 15637749927)) (lf 118211393151111) (lf 57731273269289)) (node (node (lf 7822230220957885309060) (lf 3506553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416572945) (lf 14027448519) (lf 958563)) (node (node (lf 51131384569883) (lf 13087506460) (lf 51131384569883) (lf 51131384569883)) (lf 16711590057) (lf 1108007568553951430) (lf 1135045110511911098))) (node (node (node (lf 4764917767) (lf 3408169) (lf 4764917767) (lf 4764917767)) (node (lf 55528894341157) (lf 13087703092) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 15101198496)) (node (node (lf 82209907429036952849055752) (lf 3539285) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1433773) (lf 13422690376) (lf 1433773) (lf 1433773)) (lf 99135754527527676485877768) (lf 128108608430249)) (node (node (lf 118207768879251) (lf 9663963152) (lf 118207768879251) (lf 118207768879251)) (lf 3959873587) (lf 62127843385361) (lf 2023635)) (node (node (lf 52231030448159) (lf 105563719991326) (lf 52231030448159) (lf 52231030448159)) (lf 4228341787) (lf 53332287332425) (lf 1024113))) (node (node (node (lf 40133852209157) (lf 3424565) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540153895) (lf 117659958689846) (lf 56628540153895) (lf 56628540153895)) (lf 55531042021381) (lf 130307766132901)) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 14362214486) (lf 12685025453) (lf 12685025453)) (lf 876635) (lf 1925347)) (node (node (lf 48930482233367) (lf 9664593936) (lf 48930482233367) (lf 48930482233367)) (lf 12148170917) (lf 14698586323) (lf 7852564533)) (node (node (lf 18144022470673) (lf 12080930868) (lf 18144022470673) (lf 18144022470673)) (lf 68723570810925) (lf 14967070875) (lf 7584096321)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 15436374118) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148511) (lf 6510338135)) (node (node (lf 7379454317793767399556) (lf 3178821) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 138551351017536) (lf 57727112241189) (lf 57727112241189)) (lf 56629748359175) (lf 9076870068535266164902)) (node (node (lf 86321931657349) (lf 3457393) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745419407) (lf 917611) (lf 11745419407) (lf 11745419407)) (lf 15906480325) (lf 131407143362735)) (node (node (lf 87421711769747) (lf 15771828248) (lf 87421711769747) (lf 87421711769747)) (lf 12282405017) (lf 1761367) (lf 13872496543863466164312))) (node (node (node (lf 10000375941) (lf 3178785) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 116559507521576) (lf 417827) (lf 417827)) (lf 35738356260897) (lf 1004422578034032798)) (node (node (lf 96217938927759) (lf 3244363) (lf 96217938927759) (lf 96217938927759)) (node (lf 15637815465) (lf 917571) (lf 15637815465) (lf 15637815465)) (lf 8486430125394151096454) (lf 66527500738633)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 14966972615) (lf 974947)) (node (node (lf 85837127663781805736230924) (lf 123155772080156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16711688345) (lf 1108007568553853078) (lf 139105067180221))) (node (node (node (lf 11208351879) (lf 3195179) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 811075) (lf 15504023779)) (node (node (lf 7674638256168252850316) (lf 3490135) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1532079) (lf 123159530176596) (lf 1532079) (lf 1532079)) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 100615985488019) (lf 100065222246416) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 123709085556937) (lf 2056371)) (node (node (lf 88521357615255) (lf 116558836432926) (lf 88521357615255) (lf 88521357615255)) (lf 12685107355) (lf 66526426865689) (lf 991329))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 12214689846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125907840344261) (lf 1044961022799544484)) (node (node (lf 46730922074131) (lf 3391845) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 126458870415456) (lf 15906218149) (lf 15906218149)) (lf 1794253) (lf 62129722662989)) (node (node (lf 10330573015638421454868) (lf 86871619387416) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148056213) (lf 1744981) (lf 8121147495)) (node (node (lf 53328528793625) (lf 12886237248) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 53332555817045) (lf 3227907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x172e24d85cb0b49 0x2cc653e86ad1501 0x23fa599c56b0b51 0x1d042d34b35927e) (w 0x204c46c85a78b5a 0x2cde0c185ad9052 0xdba59cc5210155 0xd443bc8b3b8216)) (q (w 0x2cfe4a488d8967b 0x13542d38b419162 0xe325a1c49b0d6e 0x2434442868f0e9a) (w 0x237446f880d101e 0x126c35b82770b4e 0x252443f480d8f1e 0xe2c5a3c829168b))) (q (q (w 0x42c5a4c35102fe 0x109413883889697 0x2114430825b05aa 0x1fe43ff87fb1002) (w 0x5fa5a6c789001e 0x6a25a7c14b0b92 0x6c20e0c1c101d6 0x7240e88b5187be)) (q (w 0x2d5659f882896a7 0x2d5e31c86330a0d 0x2d663a1874f0b51 0x1f045adc75d0b2d) (w 0x2d7e1a8838a96bb 0x17142c64b6182a2 0x25244a34b638ad6 0xaee15d838096cb)))) (q (q (q (w 0x5560aa81590045 0x1e3c2e281510b55 0x1d5c2df41598ad6 0x18d425585b98b72) (w 0x81c082817a8b7f 0x2da6081836e96cf 0x2dae1b0835f035d 0x28da5b6c7450fa5)) (q (w 0x27ba5b7ca9d0782 0x2dc65848a9f044a 0x2dce1da83b1146d 0x10b6216843305c5) (w 0x2ba25bac1250b2d 0x28ca5bacb750772 0x23325bbca690782 0x2a725bcc8d91292))) (q (q (w 0x2dee58389ed044a 0x22625b6cb6d0d15 0xefc5b74b7d927e 0x2dfc1dd8a4c96ff) (w 0x8744f14b6f96de 0x2de42c74b818466 0x1dac2e385a51707 0x24943a84b858ad6)) (q (w 0x24d443b49259026 0x243449088dc90ef 0x2e265a28872970f 0x233a5c5c74b0ce1) (w 0x1b6c5494b8d927e 0x268a5c7ca37153a 0x2e464c889990db2 0x29b25c9c6dd0cf5))))) (q (q (q (q (w 0x28d21d4ca370752 0xea61d483a50776 0x21d2477c8f111dd 0xdac2238b7d96fa) (w 0x17c41ec819c972b 0x202c43a837087b3 0x2e5e25785bc8be3 0x26144c583bd1345)) (q (w 0x24d44684b9996de 0x2e6e31b85ba91a3 0x2dcc4c283af1315 0x11f623e8594973b) (w 0x2e125cfc4b10b71 0x89c4d34b858f02 0x226c43b83749743 0x226e5ca84470e76))) (q (q (w 0x27421a1c34305c5 0xe225cac9d70776 0xd441b84ba390fe 0xdd439d836a974b) (w 0x241c4a4891c86d7 0x203e407883886eb 0x2dcc52983bb1465 0x299c0928ae69073)) (q (w 0x219447688c2923b 0x2cba5b9c2d509f2 0x1f8c4d04ba78fb2 0x2eae20287c49753) (w 0x162e2c587390b25 0x219a2c9c3e70f89 0x24ca433c2d51012 0x19c25d6c875127e)))) (q (q (q (w 0x10343e24baf8e9a 0x2ece3da82e29763 0x2ed6275851b09d9 0x8a5dbc93f10e9) (w 0x21ea562ca2d158a 0x2eee46a8bb991e2 0x2efe2c78bbd86e2 0x2f06480892111a5)) (q (w 0x16f25e1c6710b1e 0x1f9c5cc4bc58962 0x235647888d4978f 0x294a5e4c779177d) (w 0x2a3a5e5ca5f0466 0x2a425e6caed0466 0x278a5e7c229044e 0x1f225e8c229042a))) (q (q (w 0x25244834bd38df6 0x17f25ebc8fd17ab 0x1f745824bd98f66 0x2f763ee8a9a97b7) (w 0x163a5efc7e51655 0x219416a4be18e9e 0x2f8e3f28ad690cb 0x28dc5f2c7e51495)) (q (w 0x290c1e08b0697cf 0x204c483868a97d3 0x1f125f5c65b0e26 0x22025f6c7a30ea6) (w 0xd4443a838b1016 0x2fbe3c1876d174a 0x276e4e789db0045 0x2fc60ad815d02ae)))))) (q (q (q (q (q (w 0x284c555815513c1 0x182c0df415597e2 0x12d42568acc97e3 0x21de43b894097e7) (w 0x1a545fac7910f45 0x2df65be836e8d2b 0x26225fbc095031d 0x29425fcc9870742)) (q (w 0x2fe65fc83ad0772 0x215a5fdc41b0711 0xaa45fec875127e 0x94c19c86bd06da) (w 0x16bc40888e097ff 0x120c33f4c01910e 0x301630f85a49807 0x8a603c74f06dd))) (q (q (w 0x165c2dd804701d2 0x30262ba85f50b2a 0x1ffa605c07d12a1 0x3c4308c0d925e) (w 0x19fc17f870e981f 0x102c1714c118cf6 0x303445f43ff87fe 0xdb2205c4f9001e)) (q (w 0x24bc45f4c0d86a2 0x30563c38c049827 0x305e467893f1165 0xe2260cc7070cf9) (w 0x7cc0f74c1b86a2 0x307e3c48c1a983b 0x1006200840f05c5 0x201a610c2530ce1)))) (q (q (q (w 0x1d2c33648079012 0x233c47f85891013 0x23c446f480b9016 0xaa246fc885119f) (w 0x308e35e88ff84a6 0x1d9a60fc41b183d 0x43c2c64c258f66 0x19c2613c7790c12)) (q (w 0x2a2a614c2530d86 0x1692615ca9308de 0x169a616c56b0f1e 0x1e3c5b04c2f91be) (w 0xc5c159829296c3 0x30ce46f838c9863 0x20c245bc8f1116d 0x11bc2c448319022))) (q (q (w 0x30de08289ae986b 0x3a468c8d11281 0x2e8a3ffc8010ffe 0x20ac0c248019026) (w 0x16345bc8c049283 0x11525d1c56b0f0e 0x135218bc31d062e 0x1bf456b431d8d86)) (q (w 0x1e40c14c0595a2 0xc7603f831c9873 0x30ee52c846f14c1 0x29ca61ec13902fd) (w 0x216a61fca7b08de 0x2044443485b9022 0x154c36484d6910f 0x42c5d24c4180fe))))) (q (q (q (q (w 0x2046408887c9887 0x21f623b847115a1 0x133a607cc0f05a9 0x218416a4c458aa6) (w 0x311e3618b1090c3 0x247a45fc8bf09f1 0x1aec267491f9242 0x24fc4154c4988de)) (q (w 0x312e0c2887590ea 0x2b5a626cb351165 0xce46114c4f8fc6 0x1de408583709847) (w 0x2fee3c48bfa98a3 0x1e240a184271695 0x22d649088b498a7 0x42c61b4c55905a))) (q (q (w 0x3ce0798362986f 0x314a1b1cc170b1d 0xd3c1c04c5783fe 0x1fc03d895a98b3) (w 0x3176384867c98b7 0x317e33f84690b1d 0x31863c48143071d 0x20aa631cb470305)) (q (w 0x1fe40074c65971a 0xe9c54f47f98ff6 0x319e3f18b2c8ff7 0x21ca634c42718c1) (w 0x248442c4c6b967e 0x16aa636c82d10b3 0x1e3c0a58b4f16aa 0x15ac60a4c6f8ad6)))) (q (q (q (w 0x31ce61985aa98e3 0x31d63c7814b06a2 0x169a63bc7e7153d 0x20446284c798272) (w 0x1634632817e98f7 0x8ec11f8c5098fb 0x32060a3818298ff 0x92c129867f1525)) (q (w 0x32160d185069907 0xe1a618c2451861 0x29da1c3c38f0e86 0x27521c7ca8f074e) (w 0x85c18b4c87828a 0x1f8c5334c898812 0x32363f18a9a9917 0xc0c2084c8f8fce))) (q (q (w 0x324e43a83709923 0x165a64ac7f71519 0x123433f4c9781f2 0x31de3ec8c769933) (w 0x326e12986c30555 0x204e409887f0719 0x1cd44178bb906dd 0x327662a81829773)) (q (w 0x290264fc48d0b39 0xd843b34ca18c3e 0x67c07b43618af2 0x1de43048ba29947) (w 0x252442a4ba3821e 0x323243fc87f194b 0x31ca653c7e7077e 0x43c5be4c738f1e))))))) (q (q (q (q (q (q (w 0x106460d4b7d8ef2 0x32ae2ba85ba9953 0x32b61f183e10ecd 0x16aa657c31f0195) (w 0x237e3c7839111be 0x2972658c1f30ca5 0x32ce4c38a5b0b92 0x321265acb8906dd)) (q (w 0x2d5c0f781eb0a86 0x147c33e4b5788c6 0x81c6374c858cfe 0x216c1544cb7820a) (w 0x32de2e48cb69973 0x19ba65dc94911f9 0x237a65ec3710e9a 0x318246fc42702a2))) (q (q (w 0x318e20d814318c6 0x1b241568c6d0309 0x17246374cbf80fe 0x330603f82ac98df) (w 0x1d2c3454cc38d92 0x1f5c5404cc58b56 0x332608289b0998f 0x2dca665c6110b19)) (q (w 0x251a666c195032e 0x1f5c59749479976 0x33463eb8b2a999f 0x252a669cc6502f9) (w 0xb6c21b4cd5926a 0x197c34e4cd785ae 0x136266cc7910d9a 0x334c2c74cdb982e)))) (q (q (q (w 0x16da669c1f5020a 0x18c42db4cdd8c6a 0x15f42de4cdf8af6 0x338e3cd816319c3) (w 0x2dea672c1631589 0x329446c4ce78c5e 0x2ccc5bc858c99d3 0x1fc03c896696f3)) (q (w 0x33b63ba858e99d7 0x2282677ca931856 0x2e1c2d548a1927a 0x31540be4cf18d22) (w 0x1c8a67ac4d719e7 0x1c6c5b94cf78a82 0x2d0426a4cf98e32 0x33f632f869899f7))) (q (q (w 0x220c3e987490721 0x243449a89211296 0x1c4c34543919216 0x252e3eb89a0926b) (w 0x195a67fc7d71461 0x23443de4d018abe 0x340e478890291a3 0x242a5e0cbc10cd9)) (q (w 0x2484486490b99aa 0x30ec2e2858e921b 0x195266ac4c30ad6 0x18c43284d058c6e) (w 0x241e65289069a0f 0x303a652c0b31999 0x6540c980b10166 0x2c60fb81d903ba))))) (q (q (q (q (w 0x2b5a059c54b0cad 0x1f5c5734ccd8fae 0x342e3eb89ea9a13 0x1642686c7d715ed) (w 0x1c943e94d0f9776 0x240649089009a23 0x24c2490c0bf064d 0x11a42734d13967e)) (q (w 0x345e23486709a2b 0x2b8a68cc7dd1341 0x2b5a68dcae70e26 0x1a3268ecaf70936) (w 0x32ec46c4d1f8e26 0x126c23785ab0ce2 0x334459748d98cb6 0x348635086e69977))) (q (q (w 0x195a691c55709b1 0x201c0074d258a3a 0x349e13b8b1a900f 0x1362694c6310b71) (w 0x1b045884d2b80fa 0x1f5454f4d2d8d8e 0x34c632d868c9a5f 0x1352699c7e51501)) (q (w 0xcdc4bb436386c6 0x196c3474d358672 0x1f0a69cc49b1a6f 0x1e2c69c4d3b8f4a) (w 0x254419d89a09a73 0x34f624d84d492a3 0x1e1c389849b19e1 0x25ec19d8b2c9a7f)))) (q (q (q (w 0x2c6419d89709a83 0x25a419d8ae69a87 0x351e2e98ad89a8b 0x1d2c4178d030ce1) (w 0x7d43ba8cd302fa 0x2b5c19d896682fb 0x2c4419d896e99a7 0x35263f289a09a07)) (q (w 0x28c26a5c5c51665 0x1f745334d4d8faa 0x35463ea8a6a9a9f 0xb8a6a9c6170ca1) (w 0x332a6aac40707fa 0x1a5a6abc779021e 0x15ac5bc4d598cbe 0x356e3898b1a96f3))) (q (q (w 0x2a6a6aec49b0b49 0x35864b08d5f8676 0x1f0241ec89d1079 0x304c4514d638cea) (w 0x2b5a609c47b09f2 0x1a026b2c6cb0d8e 0x35a63e08d678eb6 0x35ae56d846f1629)) (q (w 0x35b602082fd04d9 0x32ba59cc0431671 0x90c6b64caf80be 0xa5e12282969adb) (w 0x1c823dbc6f90f6d 0x118c26047218dea 0x12fe23184be8983 0x12f2330c4670cc1)))))) (q (q (q (q (q (w 0x118424944bd88c6 0x123e230848e8927 0xa4a248c4610921 0x91414c4293848a) (w 0xa5612282948533 0x1c32391c6f50e45 0x1bcc387470d8de6 0x9b6121826c8e1f)) (q (w 0x1e8a135c24304d5 0xf840794d6f8f26 0x1bd637a8cf681e7 0x9fa382c6eb0e09) (w 0x8f4141427f847a 0xa0611e82808507 0x11ea1adc23f06b5 0x116c252447b88b2))) (q (q (w 0x12a622d84a8894b 0x11e2253c45b094d 0x1bb438e447988b2 0x1976377865c8e3b) (w 0x97212dc23b04b5 0x1db45d2425d8476 0x310e3bc8c42974b 0x34e2638c5c318e1)) (q (w 0x1e2c2e54cf78d52 0x2dfe3ce8b7e8b97 0x3102614c7771851 0x1dc46654c418bc6) (w 0x2d5e10c8b569997 0xe42631c1fd18c5 0x141460443918f12 0x33c63c58cf09813)))) (q (q (q (w 0x34fa5b6c78516d9 0x1bb467c4d398d5e 0x5f6082817c99f3 0x2d3246cc78b11b1) (w 0x20140074b4d8476 0x1ff63fe800e900b 0x39a007c803001d 0x209407348039046)) (q (w 0x208e42e82d481cf 0xb52412c85f05a9 0x21bc1ad42d590c6 0xd6e438835a90bb) (w 0x13e21edc88907b5 0x22f427c485f9176 0x21be46084f890c7 0x13e2438c8c309f1))) (q (q (w 0x23dc32e44f9918a 0x22ee47d865c9113 0x197245ec8f50cb9 0x249c3a8465d91f2) (w 0x230e49687509183 0x1d42462c92b0ea1 0x25241ed47519252 0x200e49f880287b7)) (q (w 0x20ba460c93f1181 0x23c441d482f91e2 0x39e47880e69077 0x208a410c89d1041) (w 0x24ec42f48239276 0x1ff649e87fc90bf 0x218a412c93d1049 0x24f445e4863927a))))) (q (q (q (q (w 0x211e4978846913b 0x228a428c92f10a1 0x24bc45648a3925e 0x22264978888915b) (w 0x2292424c9191091 0x246400748a59232 0xb5648c82d4801f 0x229a437c91910dd)) (q (w 0x23b447448a791da 0x20164768804917b 0x2132438c8ed10e1 0x225c41b484d912e) (w 0x205e44b8816906f 0x8a436c89710d9 0x119401145018a02 0x1186230802288cb))) (q (q (w 0x8a44bca030045 0x115c01148e9957a 0x118e231802288af 0x8a233c4670045) (w 0x141401144fd89fa 0x23b651d80228a0b 0x8a478cab30045 0x2a9c01148f59546)) (q (w 0x23e6544802291ef 0x8a47dcac90045 0x2aac01149199582 0x24a65388022924f) (w 0x8a495cab70045 0x2abc011492d931e 0x24ee52b8022925f 0x8a49ec9650045)))) (q (q (q (w 0x842834023936e 0x24fe50385068043 0x141a00bc0170a0d 0x289449f401d803a) (w 0x198612486608a0f 0x225a079c24701e5 0x288c47442398472 0x115e5028456912f)) (q (w 0x22ea233c24908cd 0x90432e48bb8482 0x2276120889c8cbb 0x23b2444c2411111) (w 0x286c47848e993e6 0x23c650588f491db 0x23e247aca0f11ed 0x28c447d48f793fe))) (q (q (w 0x23ee514891891f3 0x24a248cca13124d 0x287c495492793f6 0x24ae4c1892c9253) (w 0x24ea496ca17125d 0x256449e492f93ee 0x8e4d580229277 0x2ffa49ec5c31745)) (q (w 0x1d4c604493f8eee 0x236635488d89293 0x19ca4acc2531979 0x2ebc1b6496584a6) (w 0x1214232498f84a6 0x26ae2cb859d0af2 0x26de36586c115a1 0x27ee1aa8353181d)))))))) (q (q (q (q (q (q (q (w 0x280e1b5836f04a2 0x1ddc5db8b35131d 0x740108ac4931f 0xe2a503cb25002e) (w 0xe2a511c41902a2 0xc0c3e24a25910e 0x147c3ae8a3b8e1a 0x295e5ae85970b3a)) (q (w 0xdba538c42716c1 0x144c5b94a89975a 0x19bc33886eb05d6 0x296424d8a629547) (w 0x15c424e87fe954f 0x21c2555c5a90b4e 0x298a557c62d0c52 0x2a02559ca670e26))) (q (q (w 0x2b4255bca7b0d72 0x2cca55ec6b90d8a 0x2c62560c7810b8e 0x1f02564c6a70d72) (w 0x32940ee4a3b9476 0x2d60ee80b503b2 0x7761a88cb516c1 0x38a5d1c4690b35)) (q (w 0x227c23c4baf860a 0x30266b681d097ff 0x32962b7856d0815 0x162a65ec1050b15) (w 0x41469fc18518ca 0x2f841b74d718c12 0x2eca6b9cbb7171a 0x2ece3e487c505f2)))) (q (q (q (w 0x35d61398279181d 0xd161a2834105c5 0x1a326bbc13d0ffd 0x35e632d871304ee) (w 0x34c26bdc75d0b79 0x8ec1544d7d84ee 0x20c44914d7f847a 0x2c941a289789b03)) (q (w 0xd641c54b25945a 0x2a0a6c2c13d1b07 0x7cc61e4d878736 0x1b1c35e8b12987b) (w 0x3fc09d817e9b13 0x36363da87c49b17 0x1a3a6c7c521015d 0x364e32d8d9184ee))) (q (q (w 0x365608e812d08ad 0x165a6bcc7891af1 0x4b42cb4d978256 0x1c4c3c2868a9b33) (w 0x12542578b1b0cb6 0x36066c087329b37 0x5c00e802111ed 0x1fc23784d89b3b)) (q (w 0x24d632d89349b3f 0x50603681410305 0x8ec120866f1431 0x35de0a38d769b43) (w 0x2e7a6d1c1430715 0x20f40ec4b9f82ce 0x2b1c37e866c9b4b 0x369e22c845f1562))))) (q (q (q (q (w 0x2f126d4c41308a9 0x5ac6724bc582ce 0x117422c858899cb 0xe041ae83ca9b57) (w 0x217c489870486bb 0x208c4344dad8dd6 0x217c4634869867a 0x36be2108388918f)) (q (w 0x1c126d8c4af0b6d 0xd5c6d74db385d6 0x116c22c831c9b5f 0x31661258c589b6b) (w 0xe1a6dbc6ef0cdd 0xaaa6dcc30b0612 0x202a6ddc23d0476 0x1a3a6dec70308ea))) (q (q (w 0xc246984dbf80ae 0x4240c2430d861a 0x11d46524dc180ea 0x370e6d5858d0b16) (w 0x371620284031395 0x24e26dfc0551b7d 0x1e7c0c18dc79062 0x372e32d866c9b93)) (q (w 0xcf26e6c07f0555 0x145c339486b90d6 0x3ec30a4dcf8a22 0x21bc3ff88e701fe) (w 0x1d7c3e240fb917e 0x10146e8c3810c2b 0x145e28b866c9ba7 0x1f023bfc77f1a6d)))) (q (q (q (w 0x1fc26b4d378df6 0x36de3758db69bab 0x13626ebc07f0309 0x1b46404dd98aaa) (w 0xc601882aa9903 0x5c010801d11d9 0x95403a82ae9bb7 0x377e2ba8b969bbb)) (q (w 0xab26f0c29d0719 0x31b41574de390b2 0x85c0d84de5830a 0x37a609c85b89bcf) (w 0x19ca54cca991b39 0x143c4054d9d8496 0x9c4537450f8a16 0x19b26f5c7fd104a))) (q (q (w 0xe326f6c6eb0dde 0x842314def8286 0xcac19888649be3 0x5c00e89188657) (w 0x37257acaf50042 0x33942dd4df3819a 0x5ac2de4ce58f36 0x1a3a6fac79b0962)) (q (w 0x15b42c44df784f2 0x37ee41881829bf3 0x327626c81431939 0x35f2693c6a11a4d) (w 0x22d426c4dfd8f1a 0x60c2aa8dff905a 0x19bc3a287bc8aab 0x380e3d987c49c03)))))) (q (q (q (q (q (w 0x281a702c2770555 0x14c43474e078f66 0x1e3432d86ab1afa 0x12542dc4e0984ee) (w 0x2d1c6344e0b8272 0x11f2706c1430306 0x1f7c5954e0f8aea 0x4742cb4e118fc6)) (q (w 0x362c6e087fe9c27 0xe8453641418282 0x385600b84909b17 0xe1a70bc8871221) (w 0x22fa70cc183168e 0x215230dc6230c36 0x10346e846239002 0x21545a28bfa9003))) (q (q (w 0x38762ba85969c37 0x387e442882f02f5 0x60a623c6c9188d 0x38861568c6d98da) (w 0x1a72711c61b0c91 0x2b9a712c5c10ec2 0x1f645964e278fc6 0x1f8c5884e298fc6)) (q (w 0x38441d98c8e9c57 0x12ac2588df09c5b 0x38be3c68d909be3 0x2c84010801d11f5) (w 0x2ed424984ea9c63 0x91c61285069c67 0xa4a71ac46708c6 0xa4e34e86970642)))) (q (q (q (w 0x139237bc6f70cc1 0x357a01ec4ed007a 0x2d141c34d5f866e 0x12042b084e69c6f) (w 0x1fdc540408f811e 0x385c1c3448194da 0x12c40b585b88ac3 0x38e62be84648fef)) (q (w 0x38ee3e2837d0b2d 0x38f63d187530eae 0xaaa71fc14313c1 0x14ec3914e4190fe) (w 0x391645784a89c87 0x19b26ecc07b1bb1 0x391e3b7846d0e06 0xe22724c51f0921))) (q (q (w 0x105e3c6841704f6 0x14b629685290d15 0x2a82725c495099d 0x393622d8459099e) (w 0x2ba727c0f10361 0x37e06f80e1006e 0x156c32a4e51817e 0x293a72ac6391ca7)) (q (w 0x1f745254e578fae 0x396e3ea8a4e9cb3 0x290a72ec15b1735 0x243449a4ca19942) (w 0x291435c8a4a9cbf 0x191472585b69cc3 0x22c23246458c2e 0x16ec29f84be9c97))))) (q (q (q (q (w 0x1e4c2be85bd1cc7 0x1c5424c868a9ccb 0x399e0a88ac08e2b 0x39a63fc889f08f5) (w 0x292a735c7e31485 0x1a5434c4e6d8d8a 0x1dd461a46958d2e 0x1b3432f867a986b)) (q (w 0x39c62ba85bc9cdf 0x3362739c78b1665 0x11bc65e42918522 0x1b3432f8694997b) (w 0xbbc6d646958f22 0x4fc0a4880685df 0x2aae45f84f91556 0x39d62d38b870d15))) (q (q (w 0x1a3a73bc75f0f81 0x11a42ca4b87970e 0x39ee2ba85949cf3 0x165273ec78716f1) (w 0x1ec6914e7f8906 0x2cfc5ea8cc49d03 0x3a0e45884d6998b 0x163a742c1b703b1)) (q (w 0x177465e4bc19782 0x34e62b58d38997b 0x19ba743c16b1ce1 0x1932744c65b0d4a) (w 0x3a3631a8e8b8ab6 0x17be2f585ef0b19 0x3a3e11e823f0711 0x258a748c14b0b55)))) (q (q (q (w 0x7cc116818300f6 0x3a565a289309d27 0x76274bc65f0ecd 0x240c41e88b70c8a) (w 0x2ac461486c3120a 0x16dc51c84bf1d2e 0x1fd456187930782 0x1064101845f08b2)) (q (w 0x165c55246459542 0x2a8432285d70feb 0x20ec31281d88c8b 0x80c20c838b110a) (w 0x1896537878d0272 0x2cf455284850b29 0x3a6620d838a9207 0x240c4398e9b968a))) (q (q (w 0x56c4da898d07e2 0x64431289d90346 0x16ec07884570272 0x16dc2578ab50f1a) (w 0xd442fb85f90f26 0x1e3474d462594de 0x12bc4818ab510e6 0x4e42db8a6f06a2)) (q (w 0x1e4c2fc85f70b76 0x387402385949207 0x20bc0bf85dd154a 0x2ac43bb836f10f6) (w 0x240c55084bf1d2e 0x26d41f88103040e 0x140c4c6816d0346 0x3cc53783510bf6))))))) (q (q (q (q (q (q (w 0x4e42db845706ca 0x1e4c2fc85f70b76 0x3a6e3288aac9207 0x6240c381390c8a) (w 0x1e4c2dd815b13b2 0x56c3128e9a82b7 0x6442dd89030312 0x17dc2fc85fb0a06)) (q (w 0xd940798a6f0f26 0x17dc2fc85bb01e2 0x3c42dd415b8f26 0x61e3c985f70bf2) (w 0x20c40bf82091d35 0x116422e858f11ae 0x2ab42ec87790206 0x11c2cb46258ca2))) (q (q (w 0x189455286458b2a 0x5b40ef81a3136a 0x61c22b85bb0272 0x56c54383bf131a) (w 0x56e3c985f70bf2 0x1984312c6d90f45 0x36d2481c793095e 0x2d9c558882d116a)) (q (w 0x12fc03f85dd1d2e 0x2aec3b389031542 0xecc54387930a06 0xedc51c83b9131a) (w 0x2ac2481caa5136a 0x1a3c35186ab0cfe 0x9dc1c68883121a 0x3a7622f845b0f1a)))) (q (q (q (w 0x1fc2ee8d711d35 0x193c5564e9f88b2 0x2ad474e84db1c5a 0xddc74f8aa1095e) (w 0x2a94481834f0ec6 0x68c4da82071b32 0x16dc09c816d03be 0x17e42fd8a6f0b76)) (q (w 0xecc54387930bee 0xedc51c818708ae 0x56c52a83b9131a 0x61e1048d7082b7) (w 0x2a1a1bbc2330ca1 0x1f9c54349038fb6 0x181c3b88daa9ae3 0xf9c59e8a548c0f))) (q (q (w 0x29526ccc7c50766 0x40c0bf4e9d876e 0x36566ca85969d3f 0x2b1a750c54b0ca5) (w 0x7cc3284ea39756 0x3a9e2fb86509d4b 0x115a754c10518dd 0x17e4322859701d6)) (q (w 0x133c2a98abe9d57 0x22d422c845b0d46 0x3abe10f86509d5b 0x117422d85c91d21) (w 0x3abc4c64eb18f1e 0x116c6388aad1d62 0x81c0828b4e9d67 0x1f9c5568eaf131a))))) (q (q (q (q (w 0x26d475988e11062 0x3a6a759c5f70346 0x20f40ec81f30406 0x54431785af11c2) (w 0x117422d8eb313b2 0x106c3c785f70322 0x80c7558aa48407 0x3ace1d98a548407)) (q (w 0x1de43e2840514a9 0x414665858f158e 0x332e543845908ba 0x27642138b611d65) (w 0x2e3466589b50346 0x3ac447088db110e 0x332e54385fb0b92 0x36ae3b886111b55))) (q (q (w 0x102452a893d1369 0x181c56387c51756 0x170c60a88db171a 0x332c4c68377155a) (w 0x80c5438eab154a 0x117422d815b1552 0x56e2fb85fb14de 0x2ab2101cbbb06dd)) (q (w 0x56c56187df06ee 0x1f5475146078bee 0x1f54561493d8bf6 0x164c59e4c1582b6) (w 0x163c46b8ccb9022 0x116422e85df0216 0x11c0974ea38eda 0x17e42cb859501d6)))) (q (q (q (w 0x3a8c55287c50812 0x29542fd8c15158e 0x29bc303898d127a 0x1672303c15b1586) (w 0x276249ec129090a 0x1f845434c158286 0x56c3f08ac29d47 0x7ba0adc607150e)) (q (w 0x36944704607818e 0x3aae2468e149b4b 0x6aa5a9c0a916a5 0x19420d5c229043e) (w 0x18d47294eb38c6e 0x116c6d285ae9ca7 0x115a6d2c62f08ba 0x7ba75ac021002e))) (q (q (w 0x249275bc6550a7a 0x43c1b74eb98f4e 0x3af63cb85bc9d77 0x1f2275fc2ff04d5) (w 0x1e5c5cb4ec18812 0x117c22d8d90972f 0x3b0e20487c49b23 0x1f24762c6790b35)) (q (w 0x3b2624185989d8f 0x2afa303c6390c0d 0x4a422b4ecb8fba 0x28944704ecd81d6) (w 0x18e428e8eaa944b 0x194432b89ab0b3a 0x6c40d782191d9a 0x1d743e287c107be)))))) (q (q (q (q (q (w 0x115c55d8a050c8a 0x3aae3f38aac9357 0x1b4c55a49ab9356 0x117c22c8c209d9f) (w 0x32e665c89049843 0x11743d287891249 0xdc0c74ed188be 0x5a01bc11f03a2)) (q (w 0x3b4e32b86390a3a 0x3acc5544ed59d5e 0x2cf44398b3f1d62 0x134c35d8ab09daf) (w 0x22c455f8d691542 0x146c68080690076 0x152c00b818f1da2 0x195c31c81e50f82))) (q (q (w 0x3b5c4c68eaf1daa 0x71452a83510ef2 0x6c40d78219081a 0x2aec22d83e707be) (w 0x3b4c328403b88b2 0x1ed40d882191da7 0xec55d87c90f8a 0x3b5e3f28abe9dab)) (q (w 0x6bc76cc3e30f89 0x35c4556803b1daa 0x56c53789ab154a 0x2ec201dca8708ae) (w 0x23342c749ab8ebe 0x2aec7694ed59da2 0x3b4e3da81b108ae 0x11743bc810b1da9)))) (q (q (q (w 0x166a76ac35108b2 0x3b3676681d10086 0x2a9476dc5d91da9 0x85c7698aad1d9a) (w 0x1f143ae87b50362 0x263420484570f92 0x29bc1d98a55077e 0x3b2c561803b02b6)) (q (w 0x115e2ae86548077 0xdc4766c8111209 0x6bc1ef8ed89da7 0x16f201dc15b0076) (w 0x16ea76cc5bb0a7e 0x86c5fb4edd8f26 0x2494439836e8437 0xfc43bc810f17ef))) (q (q (w 0x3b7e22f845d06a2 0x165c55285c91da9 0xecc52a83bf131a 0x3b8670e8aa49dab) (w 0x2ab41df898d1db6 0x3b5455487531736 0x295407880f5035a 0x1ed476b8a870766)) (q (w 0xd446d14ed581d6 0x23043bc8ee09dc7 0xefc4c68ee31102 0x3b961a8845f08ba) (w 0x2384773c88716c1 0x2aa40a8862f0b5e 0x67c4ec84271dca 0x2a1c1d98a551daa))))) (q (q (q (q (w 0x1f143d287891dae 0x3b56075845d08b6 0x165a772c6d317e9 0x1f02774c0f501d6) (w 0x3ba45528edf0f4a 0x3b7e1dc8a550f1e 0x1de40878d0f06dd 0x3b7a687c45908ba)) (q (w 0x26d41dc84110606 0x3b7e54383df033e 0x16bc30b86211d35 0xd445118885119e) (w 0x54420681c314aa 0x1e3c76f89d9035a 0x2a1c1ef845d08b6 0x3a6e42b82ae9447))) (q (q (w 0x2afc4c782530672 0x137c73286cd1562 0x1e8c03484590d46 0x29540c783c11472) (w 0x2a1c1f3840d0386 0x1e4c2de80eb077e 0x3aaa26fc0f101ea 0x3aae3c981ad1736)) (q (w 0x2aa426f80f101ea 0xf7c1df8a871446 0x20ec43d44df9daa 0x50c0fe8b3d03b2) (w 0x10344ec8a550832 0x38745528eab033e 0x3ac0c885bb0c2e 0xf7c1f380f101ea)))) (q (q (q (w 0x32dc4da41d98f26 0x204459e8a55081a 0xf9c22d8eb111c2 0x76455487f51447) (w 0x236a0ecc0f501d6 0x3ac42e487791ae6 0x40c22c8597154a 0x3b843048d0e8feb)) (q (w 0x2aa43c98b9b155a 0x6b452a83510fea 0x2a1c2048405136a 0xf7c26f898d03b2) (w 0x3d40788ed507ce 0x56c537803b01d6 0x1d4201dcecb1586 0x1adc6c8415b9d5a))) (q (q (w 0x9dc65441d98f1a 0xee451c8a8714aa 0x137e3c683c1077e 0x369a3a8c3bf150d) (w 0x2afa3facab10ede 0x109c6d24cb78fae 0x36963668bf49a1f 0xec65bccb7158d)) (q (w 0x3aae0a585ae8077 0x3aaa76ac7d7158d 0x3b8a755c45d08b6 0x1dcc4624edf884e) (w 0x1e2422f845d06a2 0x2f5c6c84ee18f4e 0x94c7694bd79b4e 0x18c2dd4da79842))))))))) (q (q (q (q (q (q (q (q (w 0x1f945434ed38b6e 0x198465681b09dd3 0x6436c86d3178a 0x3bae3c98ed30bee) (w 0x6bc24486611959 0x7470e81210b2a 0x5742de84bb096e 0x15d476985f70032)) (q (w 0x1e940ad44b78f26 0xd443bb87670bc6 0x18dc52a80f3155a 0x32b40d781b11b2e) (w 0x117c22e8ab10cc2 0x3b4c2fb801914de 0x15d47758aa10f26 0x2aec01d84b7131a))) (q (q (w 0x18dc63489d882b7 0x221c45b8c41155a 0x364413b8911121e 0x56c36d8abf1472) (w 0x1a8c537845b156a 0x3bac55087931da6 0xec25b898d0aea 0x147c386415b9576)) (q (w 0xf8c3e38595096f 0x7940d882db07be 0x56c25d86cd0b7a 0x642ba8ed30bee) (w 0x56e65b87930076 0x308407c838114a9 0x22cc4188b350302 0x1fc330c4d51172)))) (q (q (q (w 0x4e40ae898d0bba 0x31063ba845908b6 0x177403f81430cc1 0x19863ba845908b6) (w 0x2dc0c781f303b5 0x9c440e806900fa 0x32a420c8deb055e 0xefc54383ef0672)) (q (w 0x1c55c8a0109e6 0xdb4537800d0012 0x221c42d883d1022 0x94c6d3890501f2) (w 0xee452a83511852 0x9b46208661131a 0xb6c1e783e107be 0x117c22c89d90362))) (q (q (w 0x4400c819114de 0x28e455f86a30076 0x1dd43698aa10daa 0x56c55286cd1562) (w 0x3612588008013 0x308433889b514aa 0x30d459a80f90c12 0x312446988b30b1e)) (q (w 0x2ab42eb85531d5a 0x116c30b80090c6e 0x1a8c22f845908ba 0x1b5451c8abf196e) (w 0x2ac43ba86d31542 0x260ad8aa50d9a 0x31040d882db04d9 0x3b4c2dc876502ce))))) (q (q (q (q (w 0x2ac451c80110032 0x2dc0b38b50816f 0x1e4c00c80090b72 0x1b4c550803b0976) (w 0x56c55286cd0daa 0x17dc76940098d46 0x1e4c01d80090bf2 0x2de1ef87c28013)) (q (w 0x2dc0d7840d0f8d 0x295437d875d0af6 0x1dd4610866d1da6 0x6422f84591562) (w 0x2de51c86a30f26 0x116422d85d71889 0x39342ee898c83b7 0x1934328854b0356))) (q (q (w 0x3b4c2bd8aa10032 0x2afc55081db155a 0x1a8c3c980b70db2 0x31a426f898c816f) (w 0x6ae13b863713b2 0xefc52a8c1f150d 0x29520edc2770772 0x2a1c6cc83b31db6)) (q (w 0x2ab40ed898d0fce 0x2cd445b80b70356 0x242448788871022 0x1a8c51c8d911222) (w 0x163c0858e9c816f 0x2a8422c845d0bba 0x1b6c55887750dbe 0xf044c641ab91a6)))) (q (q (q (w 0x116c72f81ab03b7 0x2afc36d8ab10d46 0x2a940048ab5016e 0xec5378cb702b6) (w 0x1e4c2ba8ed28013 0x56e7708a54816f 0x1c8a004c0091add 0x1a7434b828f0a8a)) (q (w 0x14e42bd801c8357 0x13b45da85bd0b72 0x17602e80610f26 0x221e7c0610b79) (w 0x3a42004ca6f0f12 0x1fc2e984d51682 0xee451c898d0d92 0x116422e845b076e))) (q (q (w 0x164c1b643e18f1e 0x23f44088ed109bf 0x1ddc1298c29120a 0x1b543668a391562) (w 0x1e4422f84590f46 0xf8452a8ed506a2 0x154e10c865089e7 0x3b9455084f3157d)) (q (w 0x13ce0048aa914de 0x11743bc810b0b1d 0xf8455f45d788b2 0x200628f87c08cc3) (w 0x236c41ec7a51181 0x174c0e28e910f8a 0x1ddc1e0898d025e 0x117422d8ab10dca)))))) (q (q (q (q (q (w 0xd443c784c308be 0xf7c3e44a0194aa 0x17dc00e81af0e0e 0x276475781210c72) (w 0xe340a58151131a 0x9dc6c88911110e 0x2aec50086db1472 0xd443c780110032)) (q (w 0x1abc556866114aa 0x3aba500cab5157e 0x6bc0d4812f0bee 0x1d4c3e283df038a) (w 0x4400c8a010f46 0x1e8a0e2caad0cc2 0x2d742ce87570cea 0x2ae62cb8a571403))) (q (q (w 0x3abc4ec41c5838a 0x3ac40ac8617131a 0x5662e2845b185a 0x7644c683c11471) (w 0x23745c6890d0bae 0x1714556815911b6 0x7143308a55154a 0x14e431f4159956a)) (q (w 0x71632886570bee 0x5665548159196d 0x6440e281f31a1d 0x27640a88aad0f1e) (w 0x221c5fd41919552 0x3404753801c838b 0x2a1a330c2251caa 0x2aec3308b519dae)))) (q (q (q (w 0x2ab40ac8aa10322 0x29bc01d800909e6 0x28e43b78bd68077 0x1b6436f8ab1157e) (w 0x31d20accac70d46 0x263451c85cf04ee 0xecc1df83bd14aa 0x2aa46b8845d08b6)) (q (w 0x13cc55a8a6f0012 0x1dcc1b740098076 0x3e41b7403b86a2 0x1ed42fd81ae8323) (w 0x1986090859689e7 0x1e7a3b7c3f906dd 0xd3c3b34b5d8d96 0x247658ac2976b))) (q (q (w 0x1d4c3ae8ed28013 0x308669287c897af 0x2e7a620c3511181 0xd441b74b9f8c6e) (w 0x8bc20181ca988b 0x86460a8e929893 0x31d6241859c982b 0x1b043cf4125824a)) (q (w 0x32b63c1879e9953 0x3ad265bc5790b2d 0x1e0c6544d0f803a 0x2aee55d8d0e9953) (w 0x343e3b585c70f3d 0x19fa6b8c5791d91 0x18c45ec4d978cbe 0x37ae101858e9b33))))) (q (q (q (q (w 0x3a4e31886351575 0x1f0274eced308c5 0x1474756c5950eba 0x15dc5ec4eb58a36) (w 0x18fa768ceb51576 0x2df42234ed5843e 0x28e470e8337154a 0xfc431f83c10316)) (q (w 0x27644b189b50832 0x87c1188229150e 0xd4432b81f30466 0x13ec32683b914aa) (w 0x397c4414b7d89fe 0x3b8c55a8ab1157e 0x276435186d50db6 0x116c3c986370f46))) (q (q (w 0x289272fc41b0f12 0x3aae1a88eab0296 0x3aac5548e5f0785 0xd9421d87890836) (w 0x29bc7658ac3131a 0x1e470f4e5f8c2e 0xef43c48a391dc6 0x26d408184270286)) (q (w 0x894117896313b2 0x7cc72f8a87046a 0x2df44c6864d0cae 0x2df65378ecb1586) (w 0x387e52a83b316a1 0x2df67658ac316fa 0x19326c8c78d1b21 0x2a841f08aa91d26)))) (q (q (q (w 0x1a8c6c88ab50da6 0x8bc1e14eab97aa 0x263276bc6570452 0x26d408183f10ea2) (w 0x369c408836d1dae 0x30a43bb8253120a 0x2ac47558a5506a2 0x2ad436986cd1542)) (q (w 0x117c22c829b1b22 0x2df47658ac314de 0x24d23a8c6a317aa 0x1b6c55a8ab10f1a) (w 0x116c3a88a390daa 0x2f547658ac314de 0xd4474c47518d46 0x2954543814b1b23))) (q (q (w 0xf041db83bd131a 0x1c4c34982771472 0x1e4c3c88aa9156a 0x1a4e22f845b0ef6) (w 0x1e8a49ac6a51269 0x2d145ea87510d26 0x1a4e7658ac314de 0x1d467658bf51585)) (q (w 0xef45438e5f0c99 0x1ac451c8da78782 0x1e3422f845b0d16 0x2b0c3a88ab514de) (w 0x52c74c4eab9d96 0xf041de898d150e 0xefc0a5898c9d33 0x1f9413b8a87071a))))))) (q (q (q (q (q (q (w 0x24444438e991472 0x29bc3c683511d56 0x2b0c3d187931552 0x1d4455a87131d96) (w 0x29541d98ee88ea3 0x3b2c56187511d33 0x3b2c6d38ac28ea3 0x8946828aa89b4f)) (q (w 0x109c4c689d90296 0x2a1c60d838d077e 0x369c51c87e504ee 0x221c7658ac306a2) (w 0x1a8c389868b1222 0x29bc3c6845b0ea2 0x3b2c5618e9908be 0x88c0b68edc9b4f))) (q (q (w 0x258c05b85751c26 0x134c2ee8557154a 0x3a4c03f8db50caa 0xf841dc8aa9131a) (w 0x2ac451c8c2914aa 0x1b4c36686d51542 0x1d443518da7156a 0x116c34988b111fa)) (q (w 0x2b0c537845f08b2 0xf8655f8b7d1d96 0x36ac4da8c150ca1 0x2e3445c883114de) (w 0xf842a584d11166 0x1a4e03f845b08b2 0x2a942bb8d9502b5 0x116c26888b70d26)))) (q (q (q (w 0x152c03f8a6f08b2 0x25242fe415b87c2 0x17745548aa50af6 0x24502815b0ba6) (w 0x1a4e2bd8ed282b7 0x174c7488b4109a1 0x56c3498aa90f1e 0x116422e845b00fe)) (q (w 0x56e1f0854b14de 0x56c4c683771205 0x564767415b9542 0x15ec6d841598f46) (w 0x1e343c78ab51552 0x2b0c537815b02b2 0x2ad20acc7b91d96 0xab40ec826f0d42))) (q (q (w 0x22e4458885b17aa 0x1b2419d807d09a6 0x14dc55f8aa112c6 0x2aec2ad855d0a76) (w 0x29bc22c845b02b2 0x1fd20acc3e10a96 0x7641378ab519b2 0x216c59a8bd5055a)) (q (w 0x134c45c88b31162 0x258c364833b00fa 0x157429b8abf1542 0x116422d8abb0ab6) (w 0x17f20adc7b90a96 0x240ac875b0ec2 0x3b2c56183e102b6 0x1d5c2fe415994de))))) (q (q (q (q (w 0x56c0ac80090ea6 0xf847658ac314de 0x1a843ad8a3a82b3 0x7641378ab519b2) (w 0x22c442d8bd5055a 0xcec03e84d31172 0x14dc55f8aa112c6 0x2aec2ad855d0a76)) (q (w 0x56e2a5845908b6 0x1b644c682310acd 0x2aa4543870d1446 0x15ec55284510606) (w 0x17f476887c50f82 0x19440ad85030f66 0x2453787a30d46 0x2b0c0ac8ac707c2))) (q (q (w 0xdd4399415b9d96 0x1b2419d871303b2 0x157455f8aa112c6 0x17f437d8abb0ab6) (w 0x152c0048a6f0f82 0x1d4c3ab8791156a 0x2b0c0ac8ac702b6 0x2afa004c3e11d96)) (q (w 0x2ac4351866d0e4a 0x1f4c3c88e970f46 0xd3c39d8749156a 0x25341c3838b04ee) (w 0x236c4678887166a 0x54421385af11c2 0x17cc2fa863313b2 0x14e45548abb0f1e)))) (q (q (q (w 0x116c00486171d26 0x29bc22f845908ba 0x261f08ecb1586 0x2b0c0acc3bd16a1) (w 0x260048a391d96 0x1ec2698beb1161 0x116422d83c1131a 0x1e3436d8ab10d46)) (q (w 0x56e3d186d5156a 0x22dc72685d303b5 0x130c357868b121e 0x2aa43bd845f08b6) (w 0x1e4455a87130f26 0x295472f8a8683b7 0x2b0c1db83c1077a 0x30a470f43759d96))) (q (q (w 0x117c22c8d691562 0x2b1a268c51d0a36 0x39bc26885f38fea 0xabc0ec824b156a) (w 0x22c442d8b3517aa 0xcec26988b91166 0xdd451c86c900fa 0x2b0c537845908b6)) (q (w 0x147428d854b1d96 0x258c55f855f1542 0xdd61f080090ac6 0x19443e484511dd1) (w 0x7647378ab489a3 0x22c459a8bd50be6 0x116c03e84d31166 0x76c0ad41d988b2)))))) (q (q (q (q (q (w 0x1b240ec415b957e 0xdd4268815b1472 0x152c7658ac314de 0x157c550851d0a36) (w 0x242b18963157e 0x1f8c556400987c2 0xfcc1b640098012 0xa4c02e869c82b7)) (q (w 0x197c36984af0f26 0x7660908e1c80bb 0x2afa0edcc650301 0xa741c340098012) (w 0xf8625f85b686eb 0x3a8a268c4831cf5 0x15ec2dd44d3874a 0x19fc75f867a8be7))) (q (q (w 0x134c56146938ec2 0x45c6b844d3875a 0x1fd6499879e8ea3 0x116c3cf8d130b55) (w 0xe62481c78108ba 0x34dc33649498f36 0xd9e1b388c0936b 0x22269c4d30011)) (q (w 0x1fbc59749d98736 0x2e62502cb2b153a 0x124a511ca6d0296 0x124e272803d0a3e) (w 0x23d252acb590719 0x2b9400e80170042 0x16ec25d8e3894df 0x23d2550c7970b72)))) (q (q (q (w 0x303a552c115023e 0x105c1c6841501ca 0xc6c39144158712 0x2ac62508c70882f) (w 0x377a1a1c33f0685 0x10945b94ab58f2e 0x1241354abb8842 0x2b9620689b28093)) (q (w 0x1a2c347831304fd 0xc4e357871484ff 0x1c5639d87350715 0x2d060808111100d) (w 0x5c00e80211255 0x15ec6cc499f933e 0x156c2af801c96a3 0x1acc3628b1896fb))) (q (q (w 0x30563b6879e97d7 0x1e3c614cb590715 0x31c659f8b450296 0x1f0418183dd05c5) (w 0x5c7184d378f8a 0x7d474f4d719642 0x27ee4fd836e9b2b 0x2cfc1c680590b55)) (q (w 0x54c49c8931110e 0x369e29484a69b33 0xce45fd887f1afd 0x8fc11e86a3144e) (w 0x1a3c4838d7e90ff 0x2874513849b0672 0x90411e86a30d9a 0x8ec11f815a97f7))))) (q (q (q (q (w 0x36ae60f89fc82b7 0x1e7a0adc77302b5 0x23626d8c17f1b8e 0x241c34648d98ad6) (w 0x1e2c24d868e9b6b 0x37326efc241047a 0x28aa6e6c23b047a 0x1f845154e1f8faa)) (q (w 0x1df43cf4e318742 0x39363ea8a2e9c73 0x6123f5c7eb13f9 0x1f745134dc79b8e) (w 0x33f61468cfc9cbf 0x612749c6711431 0xe6c4fe4e9780f2 0xce46bf4e319c62))) (q (q (w 0x1a32755c6c71d33 0x3b2e4418ebf921a 0x1e7c74ace950719 0x386a767c23f047a) (w 0x289a768c23f047a 0x27c44fe8ed11d56 0xee41da83b11456 0x28aa1dace3113f2)) (q (w 0x289a755ce5f0766 0x1e8c3c88a1d0d62 0x28ac35183b713e2 0x386c1554ed19cbe) (w 0x3b4411d823f047a 0x3aac4fe83b713e2 0x397c5158e3113f2 0x7cc75489a89c37)))) (q (q (q (w 0x125432b8bb11422 0x13b450687530f26 0x255c2b28e3d0f46 0x1a403f80791412) (w 0x27e41db89f11c36 0x28ac1da89811c62 0x21fc4fe43b59cbe 0xed472f8a2b0766)) (q (w 0xe321dace3113f2 0xedc4f8487f8296 0xed672f8a2b076a 0x28524abc26718b9) (w 0xa4a1dac3b51c5a 0xce451341ab8356 0x36d46dd4a159afe 0x27c450e807f0e26))) (q (q (w 0x90411e86db0d9a 0x15ac4604e1b8d46 0x38c6120823f0ee2 0xecc4fe87e5144d) (w 0x28563518a149c7b 0x38f451583b51c99 0x38c63d38e30876b 0x38f650c86fd1b41)) (q (w 0x26a2726c2050309 0x3e4090837307f2 0x27d43b9823b047e 0x1c0c23c4373876a) (w 0x8ec00286710cde 0xed44fa87730482 0x1b041df8a2a9d53 0x3aac1dd89f09d57)))))))) (q (q (q (q (q (q (q (w 0x44c41388a51d52 0xfcc1fc89fd06e2 0x8ec0058005047e 0x2cd41da89f50ee6) (w 0x28641b68bb702e2 0x8ec11f8a091d92 0xdcc1da89f50ee6 0x12f2002ca0d176e)) (q (w 0x1152005c6990a82 0x35fc20981138652 0x24e4443885b1d1e 0x27c42e886cb0f3e) (w 0x1dcc1df83bb1456 0x27f411383b513ea 0xdcc1d289f886e7 0x27f41f383f91352))) (q (q (w 0x8ec002815b06da 0x1dcc4608569176e 0x8fc12083b513ea 0xed40ad89f4800b) (w 0x27d43b98e3c82b7 0x3b2450c4373876a 0x28344508ea907e7 0x9044608569166a)) (q (w 0x8fc5db837101f2 0x27d43b98a090476 0x15a47644827876a 0x1b041f98a089143) (w 0x209c43543f38d96 0xb3416388a106e6 0x35fc6e68a09166a 0x24e442d82ab00f2)))) (q (q (q (w 0x3e41f985d50f3e 0x15a41d38a2b06e2 0xed44fa87731182 0x8f4506823f0482) (w 0x27f41d189f10476 0x2edc002898102b6 0x52c2ea8ece858f 0x3b242348e92859b)) (q (w 0xdce120823b0b32 0x28246e683bd13e1 0x1dcc1668a2b06e6 0x52c1c6888310b2) (w 0x8fc11e83b513ea 0xdce1de8e1e859b 0x28ac413cbf51439 0xdcc4f886cb0d6e))) (q (q (w 0x1aac413486b8d46 0xfcc5158ec91432 0xdcc4f843f38d46 0xb344358a0907e6) (w 0xb1c4fc837101f2 0x144c0815b13fa 0x8ec11f88c10ad2 0xed44fa87730482)) (q (w 0x1e9c59a8bb7141a 0x56e1d38e1e800b 0x56c4fe87ef144d 0x56c43f89f882b7) (w 0x14440823f047a 0xed46d589f482b7 0x8f4002888113f2 0x141df8e1e800b))))) (q (q (q (q (w 0x28aa002c15b1302 0x141d683a50fd6 0x19ea002c15b1302 0x8f443f415b8a3a) (w 0xefc6d542c7847e 0xb361da89f5047a 0x387a1b9c3bf13f9 0x38c444043f3859a)) (q (w 0x27e21f9c00507e6 0x1f5451583f3075a 0x310c5c482c687e7 0x1e9e1da89f50476) (w 0xed44fa887318fd 0x1dcc120823f1d72 0x26041da89f50ad6 0x2f4a002c00507e6))) (q (q (w 0xc1438643f387ce 0x397c51547eb8a46 0x23044408c1e904f 0x90411f823d0f4a) (w 0x307a435c3b513ea 0x3a6442a887f968a 0x2fee5fd8a089143 0x1de411d823f09bd)) (q (w 0x21ca26fc3b513ea 0x21ac26f887f90fe 0x1de411e83bf13fa 0x209c2b583b513ea) (w 0x1e9c4c08005145e 0x27f450a87a289bf 0x31fc43c8859074e 0xeac4f883ad1302)))) (q (q (q (w 0x209c26f89f90f2a 0x260226fc3b513ea 0xb1c4fe87a7877e 0xdac4398b45183e) (w 0x165c4fc83e701f2 0x1d4c3ab87950f8a 0x27d411d823d0f46 0x28bc26f8a0d076a)) (q (w 0x1d742cd486b800a 0x2fea6d5c7c7142b 0x215a5fdc86b0db2 0x295c61180f90be2) (w 0x8ec11f823d144e 0xed44fa8a190eee 0x28340028a2f17f6 0x11a46d545f189be))) (q (q (w 0x19c407c83e70df6 0x2cd41b8836d1b42 0x33dc48889091022 0x282450c8a1d0eee) (w 0x8f436f86db0daa 0x27d4120823b047e 0x28bc26f8a0d076a 0x33de43586a3000a)) (q (w 0x36ae33783f306d9 0x27c42f883a713f9 0xf044c045f199ee 0x63c10e89fc9c3f) (w 0x1a421e80f9139a 0xdc41b6813902a2 0x3a3c1c68dbb1afe 0x8f4443885b1022)))))) (q (q (q (q (q (w 0xed44fa823b047e 0x21ac2f889f90d46 0xdb221eccf713e2 0xefc1f389fd10fe) (w 0x8fc11e875d0f86 0x1451785f113f2 0x10f4482866f0df6 0x21ac351823b0482)) (q (w 0x1f0e1da89f50eee 0xdc44398b450599 0x11a43e1859901f2 0x8fc21e89050ce2) (w 0x137c50682410476 0x21ac35185f113f2 0xb361da89f50eee 0x22045db8b351b55))) (q (q (w 0x1ddc1668981058e 0x27d4120823b047e 0x28bc2f889f9076a 0x1643586a3000a) (w 0x244444382c70f4d 0x287450489fd1bbe 0x286436686d917f6 0x27e467b89f1000a)) (q (w 0x1643586a30be2 0x195a04bc097031d 0x8cc1bb82c78a72 0x2f421a81ee859b) (w 0x160028826887b 0x1226fc79919f9 0xef44fe40058f0e 0xed463f89f48b33)))) (q (q (q (w 0x1e9e2ba8c968be3 0x28223e1c0051422 0x1ddc50c86d91c36 0x35bc3e183710e6a) (w 0x14508823b047e 0x1f0e1da89f5144e 0x35f2413c6a31add 0x1ddc744878d0e4e)) (q (w 0x1b4c4fc8a19143a 0x8ec6b783a70db2 0x1450883b513ea 0x2824513833913fa) (w 0x21cc5ea8d7f1b9a 0x1f0c43c890110b2 0x1741cb8cd88f87 0x282450e8ab5095e))) (q (q (w 0x1af436486b11432 0x2844510829b0f86 0x28423e1ca27000a 0x2842435c005104e) (w 0x19c24e6c0051ade 0x1a344848b351cf2 0x28743bb87130f0a 0x273436d86d51432)) (q (w 0x8f43e189f110d6 0xed44fa82410476 0x145088575144e 0x347a435ce1f0f87) (w 0x1b341b68a1d0e6a 0x216450c8bd510f2 0xfc46bf893f10aa 0x27c41df89fd0672))))) (q (q (q (q (w 0x8f433089a910d6 0x27d4120823b047e 0x28442ba8a27076a 0x1a8c3e18981000a) (w 0x8fe0028a111ade 0x338c27584870471 0x2874257805d0522 0x1b2435880691412)) (q (w 0x35fc1538a190d46 0x8f414d83391846 0xed44fa823b1442 0x216451380051422) (w 0x307c4fc405d90f2 0xed44fa823d0756 0x1744f88873168a 0x1a3211cc59900bb))) (q (q (w 0x368450e87270f1a 0x27e450486d90da6 0x26041d38dcd0552 0x90411d823d077e) (w 0x8fc5068779144e 0x21cc5ea83b513ea 0x27f443c890110b2 0x1a8c11c89f100ba)) (q (w 0x22844f8405d939a 0x26041d683c113f2 0xed44fa823d18fe 0x17411f8a0d144e) (w 0x260211cc3730d46 0x8fc50682390be2 0x28443c987a300ba 0x1f745154005800a)))) (q (q (q (w 0x1362002ca27000a 0x134c4c6405d80d2 0x8ee22f865c8473 0x22ea11ec45f1111) (w 0x117c44e423f88be 0xa9e75882388483 0x8e21b9c5751db9 0x1a9c3bf43b58bae)) (q (w 0x134e3c08d0e88bf 0x2e6a2ccc7691951 0x1e6c74345d78f26 0x19763588d788be3) (w 0x25920c3c5d9030d 0x178c6ec46618eee 0x1dfe00c8e648e6b 0x23623e1c78f1d21))) (q (q (w 0x1de46b9486b8b8a 0x22763618d9e9113 0x36f2405c7751015 0x1dd428748a18ee2) (w 0x22ee2e28d388a1f 0x366246cc78b1989 0x1ddc4ac493f8f1e 0x25963c78a5492b3)) (q (w 0x27604e8011013d 0x27e0998013026d 0x4ce34d87550d3d 0x24d209bc6ab1bf9) (w 0x15e4709469b8f0a 0x21ae3ba886a8d3f 0x228244ec5dd1139 0x143428748a18c1a))))))) (q (q (q (q (q (q (w 0x13ac0238e328a1f 0x29340468ac489d7 0x26060748ce0926b 0x17fe2ff860509f1) (w 0x196c12987770ce1 0x37443ae8ec4931b 0x4ac20687c50f92 0xbfc25b859a9353)) (q (w 0x2ec46e887c90eba 0x2642095c12b081a 0x163a4e6cceb1816 0xfcc330436786ce) (w 0x24cc4f8cb35131e 0x7424fac6bf0f3e 0x27f63e489f98fd6 0x282660a88891265))) (q (q (w 0x28363b68a891829 0xf440728dbf181d 0xaa41b8836d0616 0x216c4088c1b071a) (w 0x9dc3c68351110e 0xba41b64a11800a 0x216c4088a110552 0xaa2508c27706a2)) (q (w 0x1aac18683150c46 0xc3609b82770f1a 0xcc6df80e51009 0x2d141b88671071a) (w 0x215c42a8bb7166a 0xe0c00483510eee 0x1aac129878d0cb6 0xdc2019c00504ee)))) (q (q (q (w 0xd444088a110052 0x230a072c3830012 0x201423c87a90ade 0x131c28987271b66) (w 0x19c43378aa3005a 0xaa402980e5120a 0x229c48980330556 0x243bb88651046)) (q (w 0x1aac3478e090706 0xc3432d878d04ee 0x4dc376825306a2 0x15cc4614033800a) (w 0x3294461430d8f62 0x36b445187ab08f2 0xc560028513117e 0x230c3fc856d17fd))) (q (q (w 0xcc18a87b1061a 0x131c289872705d6 0x39448286710cde 0x38241c180090eee) (w 0x14c15481370dda 0x9dc355868f0556 0xc36002865b0f1a 0xdc218ac23f1249)) (q (w 0x336c2c4447984b2 0x15ce2b585c508de 0x6c2311c0051cd1 0x73c0e880130432) (w 0x2ec2393cd6d04da 0x147c3e447a98f66 0x1ec60a58d8a8f57 0x228e5a28b3f12c9))))) (q (q (q (q (w 0x17fa453c5650cad 0x1de461a858f1682 0x3b343384913800a 0x2cca4b2c77706e2) (w 0xe22508c17f16aa 0x60250cc3d107a6 0x1f545964a1d8296 0x2c3c6ed4a218fba)) (q (w 0x28ae20489fc944f 0x169409f84a10815 0x16aa205c0051ce6 0x19b2517c78b0936) (w 0x1ce423686ff8dfe 0xd641c6446d8e96 0xb9c12e4a55829a 0x166445189309513))) (q (q (w 0x134a551c5d50296 0x2c3e5608ab59a26 0x2b5a5aac7d915f5 0x2af655e8b110d7e) (w 0x2e6e3c0878314ed 0x2e6c541878f15f1 0x2fee3ea8b089737 0x7400b80211275)) (q (w 0xb1c328497592ea 0x2ffe59a8958858f 0x305449c89331022 0x337a605c5df0216) (w 0xe1a607c797095e 0x7a2611c42702a2 0x22bc25341e98446 0x189c3158b7298ff)))) (q (q (q (w 0xd4c59d4ca9800a 0x158c2ae80169677 0x28ec38487c0998b 0x2c600280b099b7) (w 0x280a670c00519f1 0x146ba4a03800a 0x1fe600287f899d7 0x1ff2007c005001d)) (q (w 0x1465247fd800a 0x201e0028806994b 0x20123ffc0050ffd 0x144324805800a) (w 0x2d600280b490cb 0x2182433c00510cd 0x144114861800a 0x209600288249047))) (q (q (w 0x370a16ac00505a9 0x145b94cf7800a 0xcae002832a96e7 0x502434c00510d1) (w 0x1407d4141800a 0x33e60028d7681f7 0x1052555c0051555 0x1455d4415800a)) (q (w 0x27ee00289fa9577 0xa02002c0051681 0x1a3a5a0c80510a6 0x347458c4cfd893e) (w 0x2902687c6d50dbe 0x1c12689caef04a6 0x196c4c6866f0a26 0x73a289c2530eee)))))) (q (q (q (q (q (w 0x4c02280410362 0x20563fc88149a73 0x35b63c7814b1421 0x35ce3f287e71609) (w 0x8400b801d1259 0x201c27c4b039606 0x153424b84ce9aeb 0x35e63a6868c9aef)) (q (w 0x24c44438bd5071a 0x58c2dd4d7d9272 0x7422bec57d0f36 0xdc20f0c1cf03c2) (w 0x26241a88d7f84a6 0x268c4c583a71732 0x36660fa8c529b17 0x29644ee89b91596))) (q (q (w 0x8144d34d9f94e6 0x177451e4da183f6 0x17745744dab947e 0x40c4dd4dad8bce) (w 0x195a6ddc10b1b67 0xc0c0e84dbd8466 0x17e40d74dc3860a 0x172459940f581ea)) (q (w 0xc0c17c84548bf3 0x1274002823e9b9b 0x5145084dd98936 0xb7c2084ddb83fa) (w 0x12ec34e4ddf85ae 0x22fa144c7970512 0x3aea30cc61d0c32 0x35d26fec77907e2)))) (q (q (q (w 0x48c2ce4e1388d6 0xe42734e1b890a 0xe2a70fc4850b3a 0x38c61a8878f0296) (w 0x129a719c253055d 0x306a456c8bf115a 0x1f8c5814e3d84ee 0x318613b8c609cbf)) (q (w 0x602732c1fb0305 0x20c40c04e698216 0x2dc2ba83e09cf3 0x9dc55143e18f26) (w 0x108417980329547 0x1e141a88e3d06da 0x21545ea8b45176e 0x94c42b8b350cde))) (q (q (w 0x19ba019c6ab0cb6 0x1f446984cb99972 0x2d145ea88a3070e 0x52c03c82ad10aa) (w 0x3a1e13b87850d56 0xaa2744c82f1b29 0x2ff41b64e8f8066 0x94c1a882af1d23)) (q (w 0x52c2d34e938eee 0x3aa611281ee9d33 0x31fa755c0790559 0x125463c4c7f900e) (w 0x31e63cc86a10732 0x3ac61c6874f0f85 0x12633e80490cf5 0x11e02380eb08c5))))) (q (q (q (q (w 0x3ae6301860f117d 0x2092762c5750c89 0x166a767c84f05da 0xda42c54d179a2e) (w 0x117c2d183869da3 0x94c3bb8e8e88bf 0x33aa747c6ab04ee 0x186a76bc35306aa)) (q (w 0x11bc4c6461b8ffe 0x20640a80809db7 0x2a8a40ac84710c1 0x24e4443827708be) (w 0xaba22fc93117aa 0x1941e7484780fe 0x23fc4838d30879f 0x2a8e125836a920f))) (q (q (w 0x22ea76ec49b0d35 0xaba45dc2770296 0x2e241b64ee18496 0x3bae2e9880c9dd3) (w 0x3bb6129877706d9 0x126c1c68e170d21 0x1ddc7744eef8296 0x1f045944ee984a6)) (q (w 0x2c8437986f90fae 0x1be667c88608de7 0x3a62590c04504d5 0x4f40bf4b298c3e) (w 0x11bc3008df89d33 0x231e46385589de3 0x3bce09f80ff0301 0x3bd612a84770ce1)))) (q (q (q (w 0x1ffc313862b117d 0x3be631584f89def 0x1362504c10b1411 0x15943274efb80fe) (w 0x3bfe1e88b3a9dfb 0x3c0643082750ffd 0x3c0e09f8149100d 0x52c02980511d61)) (q (w 0x66e1eb819a9d63 0xa02782c825109d 0x2ac0e84f07909e 0x3c2e3cc83989e13) (w 0x3c361b5824d1405 0x1a32787c129193d 0x3941554f118e8a 0x2e2a072c2530cb6))) (q (q (w 0x4443ff4b8b88de 0x1b40a481809e27 0x3c5e02c82ac9e2b 0x22bc78cc4a700a6) (w 0x1b40b988070b56 0xab413a87fc9e37 0x14bc78c8f1b1156 0x1f0c08480ff0bf2)) (q (w 0x3c66153856b0296 0x3c0c40384a30b55 0x11ec2f58df89e37 0x16226fcc8a909f2) (w 0x249278ec4750a2e 0xb4e37882d310ba 0x184a274c56509d1 0x184a42ec86f11ce)))))))))) (q (q (w 0x3c0c77c486f89ea 0x16ac0368f169e3f 0xb4a78bcf03100e 0x17ac07d42d38dde) (w 0x30d424e850f1bda 0x2e342b5889d08de 0x24dc45b8933166a 0x129a07dc52f0212)) (w 0x201c45784f91de2 0x3c8e23a85889e43 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,1491011),(5,4990047236500344315685013342699654),(6,1139510222064353317),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(24,89464347758918367367462917),(25,89767022214937607485693993),(27,6936696433977102352517),(29,11363757332347545362452),(30,1044949476249747589),(35,7342691439533838475398),(36,71335183677961894102401192),(46,99136972084698533870510148),(64,178283313818643190094904737796),(71,923348437818286213),(75,7416352313939464470676),(78,900812294652559497),(79,954862087519273109),(88,389300641935207681905832873525591345864708),(89,15100805201),(90,3189150858733424164177580376726053472253952017),(91,1121518367436087431),(111,515044718053547161499015979150),(114,4828598669015099560052797649971023293461110822),(115,129660319644891343849947155),(121,100067639189659),(122,116010960257179),(125,2311096074038757909658090585441958130560578943359465496597),(137,869299194304921649),(146,1031441426146566297),(149,1139536064345972893),(153,1071984270166769830),(155,13208364209366676987945),(160,8052809885671217246535492279984153),(170,689133764974657566),(172,16711491651),(173,8560320698774741164228),(190,141574247927619700844751997859378682314760),(195,3579051193653321211912),(200,11363865449525263376434),(205,10404369016175280226331),(213,609136625549358441920936198312),(224,837758051981418645),(226,1950094376470724646),(236,118211795460249),(237,12581075788782494711816),(238,287228385538451353318900097044),(240,8228094621026117386380),(244,68010268423848631332905102),(257,12581201908815595192340),(269,7416307274094698725521),(284,548888),(285,222108194734179),(286,218259904036963),(287,224307217989731),(288,216060880781411),(301,10773348923201055662084),(302,10773348927599370608644),(309,810742502202318980),(310,1026915284316102788),(319,59488916131983744046680402108340305926),(320,10847144907794660253702),(321,10847144912193109417990),(324,8560329705974398263431),(328,9187519006128649724039),(329,609136625549358428175966994566),(330,1035923583082487942),(331,1035927981128999046),(332,1035927981531652230),(339,1540278907021320247),(349,6936791021115222950025),(355,15101190304),(358,123708951240857),(361,8377625554007159994497039079997458),(362,1806001728584532012),(375,307042983687519092713074475045),(390,59488956659663841706005026728650768388),(393,108203214796074095909396553),(394,8377645362256788207715756328763442),(395,869298093920936096),(398,812119194395110487953636663321),(405,14905446628855839596585),(417,8633945523490613698722),(418,8633945523490613641361),(429,14905230450026009223186),(430,614076294861681134167680811156),(432,9224480046622218576019),(433,19275915527383199544317861489042161672),(435,4650168178185767948605416452004964240816775205),(437,1387141674136010772),(441,1121518367436087446),(442,93694038664119423001083913),(443,123709957873817),(451,1396149973036613654),(455,1121513960731312182),(456,108505151017481638055821334),(468,84116934934568),(474,1531272257522393141),(487,1108003719927357575),(492,1270082716897075218),(493,124826092160020613624643610),(496,75264118773201901591314632),(505,16979435581),(511,9335106447525834768546),(512,9335106447525364908189),(517,2096542207671053905721006649448592403062715895584928088068),(522,28317910111549796070685366212282779530186689921028),(523,16040706225),(534,8633945526239057166495),(542,549700692256037300499918233735),(555,1013431975841890449),(559,7646768033199753301081486034018329),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124804368744580),(566,107598567378292547061915721),(572,93091568209844249846513669),(573,11953940561512800755716),(574,117112082899145),(576,105565330874422),(583,954875284611965060),(584,1026932878649892996),(585,71637415128354257066598598),(594,12027664488512367419398),(595,12027736546106405347334),(596,12027736550504854511622),(603,130307430326444),(606,963883583378350214),(607,1035941177416278150),(608,1035945575865442438),(616,125908511531209),(617,1693419987324821589),(623,8781695141208258961583),(628,70125999477814051338330248),(629,70126110207819738898407560),(633,1139548704904274066),(636,15053020595190753755202),(638,923326993851793540),(640,932334193106534532),(642,986377388634980484),(643,119860593524899),(647,126034354072504369630814285),(649,60487094653075555714904357878188310569),(651,881448370657337264750505599044),(662,108203214755541699263078479),(681,123709957595293),(682,17281931556834972879116832989650231304),(688,1616826354777767958),(697,2353017036080536666313911580565512),(702,122060220588179),(709,12544200349672429617172),(713,16980590653),(716,13872496534515737878569),(723,12617996333166656798742),(726,10367493556174091501590),(732,122060220711062),(735,1013428127551529110),(741,103366958043230825345597513),(747,9187491976835109216406),(759,102762974739760578751537172),(760,968391031162069127),(761,1108007568822427798),(764,103367511432038389324652566),(767,123314344747336099095494722),(771,68009715161149554038136982),(778,16980082867),(780,119687567288493311217205314),(781,262472608284849956897687650308),(785,247610980104290664207699984388),(786,136905708314825),(802,14295908485),(814,13208377720165559099433),(816,107598382910851808959569961),(841,70126147096801536703266948),(842,136905171460325),(845,1612350795918647366),(847,14295670931),(889,235),(890,16040648878),(891,15436906723),(892,2150098843603716468584700197396484),(895,881448370989392170525762625604),(898,13429788193594314162220),(902,130307430383788),(903,138554371571884),(906,1396180210076278806),(910,13503521126143398363182),(912,16040902862),(913,16040706222),(915,37887561961829607508515083702670434452),(922,99135754568056224505602065),(936,1031441426146336915),(951,93091900318791571029073940),(959,9187514494832574906515),(979,14430150677),(980,139102919237789),(981,139101979844796),(984,75262716635934336198320151),(987,138555311210682),(993,103366404595866019574505497),(1013,15906668685),(1018,15348236069760230293592),(1019,999917328266616967),(1020,1751936540138848260),(1021,1135044007576961088),(1022,1769950938648330244),(1023,1787965337157812228),(1024,139104999809221),(1025,126033542186047456325828627),(1026,1823994134176776196),(1027,1842008532686258180),(1028,107598678076773038304157764),(1029,1032474637598514425730978979908),(1030,255044061096568090691153240086),(1031,3514653),(1032,3547445),(1033,15237542059880044871702),(1034,1319612968828518444),(1035,3350793),(1040,3547409),(1041,1751958533056086060),(1042,1769972931565568044),(1043,16711868521),(1047,3514649),(1048,3547417),(1051,3350811),(1052,84116934918184),(1053,3514655),(1054,126039777491838627939500082),(1059,89464347903039054343864345),(1060,3285285),(1062,3350821),(1064,3252519),(1068,3481897),(1069,3547433),(1070,2515281263158786803703400460992540),(1071,14352044320389790793794),(1072,1783483730447679532),(1073,14499618272979467206722),(1074,1819512527466643500),(1075,1842030525603495980),(1076,277330607695589446404865884176),(1077,31133566489239492302766102),(1078,3350833),(1079,105181121531399714988720156),(1080,14942340130748496445506),(1082,2531609),(1083,3121461),(1086,1026930671908069381),(1087,1391648022676807718),(1091,3547447),(1092,126033763704625420093005844),(1099,80273342496875),(1101,160950945671151468505186172948),(1102,99135643833552435346219033),(1104,126035128849273411341033549),(1105,124825059259460919339827222),(1106,3285317),(1107,123708548317329),(1110,2150187984958800258232302042628102),(1114,3481929),(1115,3514697),(1117,279805581928467333758104969241),(1118,3318109),(1119,14610298737421724516418),(1120,126035018231867610875183154),(1121,130568490055422470280331314),(1122,129359564235807841105625138),(1123,2271892347914856037619194541916176),(1127,3514711),(1128,103065538357668497993728060),(1130,3514709),(1132,1022571721747150195846537592854),(1135,217903744076384856869003640863),(1140,756685010740740136),(1142,1026900988382969956),(1143,3514721),(1144,900800198816596040),(1146,954843394345042004),(1147,864771401797632064),(1148,1134987379439861884),(1149,80273342496880),(1151,89464348029142593159110694),(1152,3481957),(1153,36574286156390378748010518),(1155,2393596711475411687838498813190182),(1157,3137895),(1158,3481959),(1161,31058091870267404045425355146334599523536998932486),(1164,963850593599782998),(1166,689132664120836148),(1167,3481969),(1168,71938096822548198350643345),(1170,124826092412252981700476978),(1171,819735405523927094),(1172,1035908187637710950),(1173,684627416702812184),(1174,1008886589873487968),(1175,810728206269186100),(1178,74960817064825511073480744),(1181,657604719426961424),(1182,117111478526085),(1183,113944505517494023846510599),(1184,15348087403687419478024),(1187,3137893),(1188,7932955736241568268438),(1189,10201571352),(1192,684626311486185496),(1195,9335097462319832539309),(1196,881506399244266231986032812052),(1202,257522057164172478927826354196),(1210,981897982155816976),(1216,1108003719121903763),(1222,107598235332395619655786537),(1223,126034354072493372836585513),(1231,981897982155882520),(1236,1139536614101786781),(1237,139100369084573),(1242,881489781753175892616410841156),(1243,1026930674324283433),(1254,900803498021822473),(1260,12953493571),(1261,711649014467035166),(1272,126039851215756279643807785),(1274,42039289830448918179461424814307581993),(1276,8744783615018199654548),(1277,419247152002633912475140212974032112369668),(1278,9335079425376905306260),(1280,9335174023512625668244),(1281,419247152002633912475140212974033521770502),(1282,138555109671032),(1283,1117012568181407864),(1284,2454463747326441790823180771172377),(1286,299617156656059775173943246868),(1288,2393557092557860909331686183059476),(1290,138003005079700),(1292,11437512783995016241190),(1294,84628054391824420939399176),(1296,2064505),(1297,58035154496824818998247447),(1298,12654997893409333985302),(1299,1026940575633997924),(1301,9335079428125684375700),(1303,103366958002694580072947734),(1309,139104999997644),(1322,11437512798288398827539),(1323,139103523479700),(1335,981901280825409620),(1336,1396163716932083743),(1348,10773348927599706152964),(1356,981897982156210240),(1360,8523395679379461947524),(1361,1387199398966370324),(1362,7822126636516986896468),(1363,8486403092793753395252),(1365,31240913386210107012432263249245265173528812134404),(1367,122407650373614628820762655),(1368,12618036870511105581135),(1369,126455917699124),(1370,1544801199621595221),(1371,1026920778719633462),(1372,139104932765844),(1373,262470492037476332793527459884),(1374,125357748330601),(1376,12618117933655130808342),(1378,1116972980930379896),(1380,126451958227045),(1394,9334917296341484306460),(1402,981902380337037398),(1409,1008926177124515936),(1415,4464580491881843695638),(1424,810742502202318997),(1426,9150454357554480742416),(1428,103366736641765694752874521),(1432,1035927977974374454),(1433,103367511432038939215175702),(1434,3416421),(1435,232759326963731751916120752136),(1436,108313439240333),(1437,93091568137790504703533081),(1438,11363577188362450542617),(1439,3383639),(1440,252559716987521837668862312452),(1441,2089320948503085798949074168365064),(1442,3383607),(1443,2547993),(1444,2393542229418190921537392270819348),(1445,2393542236369772647757286555721750),(1446,3456759802112509794809503356636015011421011972),(1447,84628017489329074735357972),(1448,1139534415481462938),(1449,539803820480350808250998997125),(1450,138552827191382),(1451,579423947990079194407487381654),(1452,12617996333166656643094),(1453,16846069908),(1454,113643491687329513744179241),(1455,11437512784544503603222),(1456,11437373172956055117855),(1457,102762974726247580644745236),(1458,3383679),(1459,84627943612266493228793864),(1460,93091568025196665124397081),(1461,981885336094474395),(1462,945894392933638166542572634174),(1463,84120693112872),(1464,9297884160865784561694),(1465,262470492037476332793191841836),(1466,945855437818757204),(1467,810732053619703848),(1468,2393611563733162676467502080507924),(1469,9150310206077084893214),(1470,8634089656273023344775),(1471,136899465838632),(1472,869283249036984350),(1473,103669669072943054303297556),(1474,36573474423088291454156820),(1475,103669742931986839857840166),(1476,2548021),(1477,881448370657337257603008897060),(1478,3416405),(1479,8597047495454515265576),(1480,8596867351469420511256),(1481,8707894651363880632489),(1482,711652858059358238),(1483,1040449725517078678),(1484,65974992961560),(1485,136353804632183),(1486,99510097608728),(1487,1013428127148531847),(1488,7121168378863580069916),(1489,117112082432069),(1490,11363739315200122454036),(1491,138555109081185),(1492,10201341976),(1493,139104999710901),(1494,3088693),(1495,71636529450430094686429320),(1496,139104999612573),(1497,9335106446975810519202),(1498,1126035161941164083),(1499,3416373),(1500,10367606130769331109908),(1501,2793781),(1502,12581201904967103053844),(1503,2352977417163207235219136799080468),(1504,19275996696640531701773557191911440404),(1505,19275915559573569796066474858350149652),(1506,9076766473647195152519),(1507,65977207554072),(1508,217903139613466041255649902612),(1509,6641553030194527731764),(1510,7895931627206777421888),(1511,725165861937872960),(1512,725165861937872926),(1513,16980082797),(1514,3383655),(1515,138003609215111),(1516,1139532766213980314),(1517,15033376864),(1518,12885893184),(1519,16643981377),(1520,102762974708232081482604564),(1521,13422362689),(1522,11274821672),(1523,12886278184),(1524,1008890437224366120),(1525,126451958227017),(1526,139104932921532),(1527,36572293687334791498874900),(1528,703187724824897537175839735820),(1529,1040445326731427912),(1530,16712007911),(1531,2474746160557239841457292339200020),(1532,136892821962776),(1533,138553498476640),(1534,2531625),(1535,1032535084037082625523725967380),(1536,93998336330025013019721750),(1537,8560320698775009566884),(1538,1026930674592751688),(1539,11363716812595618291732),(1540,68915708450501035595899028),(1541,2454463748535957978315108068433945),(1542,11363716799950899028004),(1543,1040455223679312073),(1544,76170960756909156876255428),(1545,2150183033198643116711202311913476),(1546,13872496543862660726837),(1547,2793801),(1548,9335097462319832735908),(1549,11437512784544503603238),(1550,8191210140077483212833),(1551,1396151622304178214),(1552,1139534414541717664),(1553,1396163716931960863),(1554,9335160511064878760114),(1555,102762273731957281459183645),(1556,6937351642940008283642415571984406),(1557,8412616123095850721344),(1558,103366625961301253502320695),(1559,11474298200596664598550),(1560,100067437764742),(1561,12654997889560707645462),(1562,102762421323925919114084425),(1563,810733700538114069),(1564,84628054184646193696653329),(1565,8412616116498780954676),(1566,10330901843836389236756),(1567,8412616117598292582454),(1568,1032478869355459468289500438581),(1569,11363577185613537116185),(1570,11363716799950899027988),(1571,125351372595241),(1572,8301904127413720400020),(1573,11400484171913575432200),(1574,2924873),(1575,13422567496),(1576,11363577184513824161817),(1577,26599504225741491178561561),(1578,2695449),(1579,29319698135447938820988953),(1580,846776245680496677),(1581,756683907134595081),(1582,9335097462319832473764),(1583,56496895906931820138517070394107248660),(1584,93695551328666361425813529),(1585,26598766355970296392130568),(1586,2793753),(1587,16912449633),(1588,1396146123605008409),(1589,2810165),(1590,10957762314144546209800),(1591,26297272838392927807021076),(1592,124825059259460919809728537),(1593,217903744076384856869003640854),(1594,125908377215124),(1595,16913006689),(1596,465545827166514644037136952800634645184599),(1597,15975263202941212065817),(1598,2352987321590326626475598363672596),(1599,252563344724350999821138575364),(1600,84628054247701536751951879),(1601,574472489769213077312093102117),(1602,1044961022799618212),(1603,6715326459403781218327),(1604,9334921792243591536797),(1605,12080390196),(1606,12885696576),(1607,1572961),(1608,8744621485983115149468),(1609,10367592616121956859924),(1610,954868681702907988),(1611,14295908373),(1612,8560320698775009263749),(1613,89464237222577360865640456),(1614,17281748995341499385620519706326933512),(1615,125908376780933),(1616,1008923975550230568),(1617,63475173286816934754680979),(1618,262468981064678267941168398340),(1619,16711360609),(1620,262472003526792244406432153644),(1621,1108007568553975958),(1622,13872496542763149099063),(1623,113260906021007),(1624,123709957996577),(1625,7896161325634938413108),(1626,11474397264393022095380),(1627,14295400595),(1628,2353026940507877404979661744947236),(1629,16913465464),(1630,102762421323924269040902169),(1631,2292130184724220264900957787332628),(1632,89464347903039054343880729),(1633,89464679944432381115809817),(1634,8634089656273022886021),(1635,12214837302),(1636,6715317451105014849557),(1637,130875555151731544973287449),(1638,13422796872),(1639,138555109081201),(1640,16644022392),(1641,900799095143538729),(1642,6896583820305423996690734640431124),(1643,105565935476894),(1644,1121523316177813670),(1645,139104999801005),(1646,9076811512392852299974),(1647,1108009218089869510),(1648,33551491928950896100589612),(1649,118210789040275),(1650,74961592138865116760277112),(1651,74959341208183481526050880),(1652,2810153),(1653,2150190453584585897409895756611588),(1654,102762421305909871135719444),(1655,6896583826352857004366684597256212),(1656,2231322579062941979623303044972566),(1657,99437395434389155948429320),(1658,17281748995341499459303909360840900616),(1659,462803294968600701273900144005811613515780),(1660,14647012062339038109700),(1661,103669226351078687398985736),(1662,886400735277397600362601693191),(1663,16912769137),(1664,123708817088672),(1665,1026899886588960809),(1666,1013428127618302111),(1667,123709756727456),(1668,14228103252),(1669,10604224542),(1670,14362320982),(1671,9187528005079620517959),(1672,115456917310237957067358270),(1673,8412679160296561352741),(1674,936859236700323909),(1675,7221065244830796531410916342513700),(1676,10201538584),(1677,126458065182804),(1678,963880278937100359),(1679,108203214796074646000910374),(1680,5030646720144626139966433471561894),(1681,812122821762932697843544236040),(1682,130307229065376),(1683,41211057931422660685249863994376003623),(1684,1013430327111630998),(1685,812120101089506725772176728081),(1686,125352446599209),(1687,138551350992960),(1688,108203214782563847118823462),(1689,12214345782),(1690,79169199677481),(1691,9335178529859555410082),(1692,65893393982529255817584773),(1693,139104060145787),(1694,812120101642945084477399400456),(1695,227807566732794247322431291400),(1696,1134986279256465449),(1697,1035907085977919529),(1698,954842291477291049),(1699,9150485846462082768921),(1700,10201079832),(1701,103367511432038389325045782),(1702,16912769145),(1703,12080586804),(1704,138550545686580),(1705,15100805215),(1706,9335106449725394895010),(1707,102763306749625409194074141),(1708,9076870068535266418886),(1709,1117019159479066735),(1710,846786653983331405525146026057),(1711,105556404936721),(1712,864770297587703849),(1713,1139548160316448965),(1714,109959283810345),(1715,1130533264211607716),(1716,1139540463466348708),(1717,9298185943824139460677),(1718,232759326963799318555384815636),(1719,16712007895),(1720,119860593524848),(1721,1835073),(1722,262470492037476332790507159556),(1723,812120101421584155593287475268),(1724,108203214782563847118413862),(1725,1130538760830238870),(1726,933442456991607486040481513494),(1727,93091568209844249846685716),(1728,84931208287543697500405808),(1729,11437512784544503349267),(1730,11437512784544503373843),(1731,1116998822607650870),(1732,1117018059497611305),(1733,6247358527968711934142048880492564),(1734,16980082875),(1735,887303695062114436),(1736,11437512786193771044886),(1737,886400735277397602011667947561),(1738,84628054238688839737745430),(1739,1044962122512498852),(1740,26599504225741491111436313),(1741,7261716721353962852075719434764389),(1742,107600485893723258083909700),(1743,4300366067002634613973448747712537),(1744,711654505246302225),(1745,93696104730988573316341785),(1746,16711999717),(1747,12027736547755672788998),(1748,869298093987987519),(1749,7822320299543273734169),(1750,1117009261793714201),(1751,1396180759630766118),(1752,2454463750953809558968432324689940),(1753,7822122094977765023765),(1754,89767096033440752204529702),(1755,13134604256868827963428),(1756,1396146124343336982),(1757,954848886466486293),(1758,123709018349721),(1759,108203214755541699262603271),(1760,84628054382809525573066757),(1761,1067448230181314708),(1762,869298644079050780),(1763,13909241365938074451976),(1764,2454463750953809558968432324689928),(1765,107598678076773038438522948),(1766,1067459227310989472),(1767,107598678058756989990314020),(1768,1139514071965794452),(1769,1139516820744863892),(1770,812120101089506725772310945817),(1771,84628054328766330044620820),(1772,2028486098790218399601680219283477),(1773,2393557092557860909349828527595540),(1774,89464348029139843910148101),(1775,864795044384989340),(1776,767558489697981452630001631241),(1777,15680200863405396246536),(1778,2109588490735310581555671108583432),(1779,65893578449967793822720146),(1780,122060220710935),(1781,2352977417163207235222985291218964),(1782,13134604256868827963460),(1783,93696104699460626340372505),(1784,579421832775745762476176982148),(1785,4219251282054889266484086431613062),(1786,968389382095954055),(1787,886400735277397600362400391175),(1788,37272083036530407170863817060828954498457099845636),(1789,15975276702193544249352),(1790,11363577191111095369757),(1791,84930876147055783683063816),(1792,63145550647122476612680803369643114532),(1793,16980336828),(1794,89464348038150891455676424),(1795,9335183041156771053688),(1796,13208332683068297371689),(1797,122060219670551),(1798,26598397344524330000916488),(1799,118211795853513),(1800,2031713),(1801,17614096571487847391846150224063021060),(1802,70730573144651400432124101),(1803,2941239),(1804,217896187293743957622208512008),(1805,117111478493317),(1806,14430150804),(1807,959381083329708165),(1808,2109588490735310590562870363340808),(1809,65803925462006429270951222267762720800),(1810,609136625549340423124380074134),(1811,14227873876),(1812,2064481),(1813,15301640289),(1814,1482849),(1815,108202698242201285109932073),(1816,11437373172956055117849),(1817,89464348029142593159110664),(1818,5132058759699407531524040141357188),(1819,1860020734655774742),(1820,1693419988130267224),(1821,1139548158974116021),(1822,93696104915640006664953897),(1823,7895918079571503816727),(1824,11474343210751126437896),(1825,16040730798),(1826,15053002578593220976646),(1827,107599010100150317097787465),(1828,1067478469435760772),(1829,63778253305456582278062212),(1830,84628054130599149541924872),(1831,981886983952621719),(1832,4219246330294769081509776649846929),(1833,1013428127551529120),(1834,1013423729102028959),(1835,138549740314664),(1836,11275280424),(1837,138549740380200),(1838,9076811512392851906713),(1839,1008926177124515953),(1840,1026913082138239016),(1841,609136020496080754009288392838),(1842,84628054139606348930883592),(1843,103367622112502831582208031),(1844,84628054382816122173046792),(1845,123156577525800),(1846,756671264898752552),(1847,1121526065091354820),(1848,1108003720128938134),(1849,103366958029716727928627222),(1850,19608344260406572436277187413438677014),(1851,16980476083),(1852,15975276698345052209160),(1853,14430150852),(1854,287230502265566441726428758036),(1855,125908377288905),(1856,812122821762932697843544301585),(1857,124523196739434889154707464),(1858,5801001907481576369783034735730710),(1859,2089338279663635713197134347182097),(1860,129660541019333776495550486),(1861,123709957988553),(1862,123709488226505),(1863,3800484172986658979881),(1864,10957888430329154650148),(1865,257522055762161382530610438152),(1866,13909376486572957155350),(1867,84628054184646193696636945),(1868,84628054247696588479823891),(1869,15348159470078624301064),(1870,609133602644441524198700105860),(1871,84628054238689389493559318),(1872,123709957603409),(1873,12885893187),(1874,15101313057),(1875,123709756276891),(1876,68010268576990810476822670),(1877,89464347790445215167488017),(1878,139104060350660),(1879,123709957595289),(1880,6937351642939786918192336760545287),(1881,123709487841439),(1882,139102516814029),(1883,68010268640041205327192214),(1884,119687567270473414545522717),(1885,93091568137790504300855325),(1886,1040449725517054102),(1887,128452722261108885795127334),(1888,139104060186781),(1889,139104999710877),(1890,14430150789),(1891,76473007658793236243456148),(1892,1031441426750709908),(1893,93998336402091954316001318),(1894,2924853),(1895,10884056418588134064165),(1896,841827035254919523731119710245),(1897,1108007568553951367),(1898,68010305583082145873928345),(1899,2150190453584401461496005454520324),(1900,1108003719927685270),(1901,881444743842984925567394422825),(1902,13208377720165559361609),(1903,11437512780696078508057),(1904,10921215642752396894216),(1905,93696104730988573517668377),(1906,16711999689),(1907,15975272215088604815391),(1908,11474329710398611537961),(1909,255044061059611542252406644758),(1910,11363649245956354228265),(1911,19608344260406572030354224055228612633),(1912,841837009926021082789779775561),(1913,84628054391840913613807624),(1914,881448370657337264749968433157),(1915,262472003526792244403747471364),(1916,123314344738327250707513410),(1917,812120101089506725772176728089),(1918,1013431975439237265),(1919,93091568137792153970974745),(1920,17613609726801645310645872814238875652),(1921,15089828501747556081668),(1922,1328620168083259436),(1923,14462706746241732370438),(1924,505136361888357663348114980996),(1925,8523251546600273920150),(1926,51177630859696522518938014278855327750),(1927,125908376854661),(1928,108203399286036679835312166),(1929,119989023840511190087385094),(1930,84628054391816724358004743),(1931,306081377768358586286541757790171667187799890726109188),(1932,255941821799366587420512686598823307455338054995353621),(1933,556758779173054506858215528194726961496068),(1934,59157542118927522824365464420080042061),(1935,2150170653798582304298478604574724),(1936,2084287482279466974150674265009126922931715168237604880388),(1937,841834289289484093616735010893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695509,get4 s2695509 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695509 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc52a86ed1ae9 0x36dc4314f2584ee 0x129c52a88ab053a 0x11dc7588f2518fe) (w 0x28742f7851108de 0x221c3b5858d0b1e 0x2cd45c689391062 0x14bc1538bd51266)) (q (w 0x17e42e3856b0f86 0x134c4988b3f0296 0x37b479042a78f02 0x227423780fb0a1e) (w 0x24cc59a8b8d18fe 0x4242978937116e 0xe6c54f40fb81fe 0xe6c54044a7950a))) (q (q (w 0x1f843ee8a9b0a1f 0x2b962028ae49e43 0xa0a792c7ad1249 0xa0e15582af0612) (w 0x29cc4af8efd14f1 0x1f543094f278736 0x3cae03c82ae9e53 0x3c0c403806d0301)) (q (w 0x3cbe3ea8b269e5b 0x16ac798c0590555 0xd72799c14900da 0x26ac1c0435d95ca) (w 0x26ae1cd8ae51362 0x3cd63ea839b1509 0x3cde004839b150d 0x2f5422f87d1026d)))) (q (q (q (w 0x24c459f814b0bf2 0x32a222fc78109a6 0xab4127830b1e3a 0x3ccc1c3874d06ae) (w 0x3ec13a893f00da 0x216c443876b08be 0x24cc59a8b8d1272 0x171c2b587c3054e)) (q (w 0x24c459f814b0bf2 0xe1a185c78109a6 0x9d419481f31b52 0x100c07d8f191902) (w 0x2a5c4e2813708de 0x41418586ed1bda 0x52c3e182a70bf2 0x2cfc5ea8f371e42))) (q (q (w 0x221c418885b166a 0x134c49c89331262 0x171c2b587810ed6 0xe6c51a40fb8fc2) (w 0xa9e07d87e1146e 0x8140fd819b01cd 0x201c0418d8506b2 0x3ac427c8837102e)) (q (w 0x17bc288846f08ee 0x16342c78b4f143a 0x15ac3e1852f0ed6 0x1e040a585f90b8e) (w 0x66e11789fc8107 0x26b472d859f1942 0x2e3404180f9020a 0x24e444388311266))))) (q (q (q (q (w 0x17e451c8a49126e 0x134c4988b3f0296 0x26b420186630f02 0x2cfc1538083020a) (w 0x24dc4438831171a 0x134c49c89331262 0x3ec51c8a49146e 0xb241ad40fb8fc2)) (q (w 0x17b4141892504ba 0x125c555884f1096 0x1ff4402823f00fe 0x4fc0a58f030c46) (w 0x2cfc2d2845b0292 0x52c00782d30a22 0x169422d8149027e 0x1f845ee42a7967e))) (q (q (w 0xc2e3ee8a808593 0xd6e587814b0736 0x188a201c7530d39 0x52409f82a70936) (w 0x144459f85a508b6 0xd6e1ad82c8854f 0xb4c6ea852b09f1 0x1164781800f0c46)) (q (w 0x117e2d1813f0296 0x2a5c40bc62b10bd 0x1ee430988e3088a 0x20de2228d2f0c86) (w 0x2a445458efd12c1 0x185c41b8207040a 0xd4157847108b2 0x190c0f9802d10b6)))) (q (q (q (w 0x3c54288845f1b82 0x24dc45b858f0bde 0x1e041b280fb1262 0x1dac2c689391062) (w 0x24cc5c6856b0b8e 0x238a41bc35b09a6 0xe6c3098a7f102e 0x205e3218f350f72)) (q (w 0x20dc40b82051e4d 0x11c46e081f30c86 0xd943c0814b08be 0x24dc45b893101f6) (w 0x3c541ad85ef0c2e 0x144422c89391062 0x171c3b5858d0b1e 0x134c4998b8d0ad6))) (q (q (w 0x2c0477e8972902f 0x7cc3218c1315aa 0x14bc03f807500f2 0x205c2d581811b62) (w 0x163c2f784590a22 0x15ac3c0876b0b1a 0x24e441880fb0b8e 0x24c459f8933171a)) (q (w 0x190e1ad861709a6 0x24cc5c6862b1bf1 0x24c400782d3100e 0x3fc3b587810ad6) (w 0xd940a581490212 0x24dc45b858709aa 0x168c0b985c709a6 0xb8c21e80aa902f)))))) (q (q (q (q (q (w 0xbf40cf81a111ee 0x7441ae81cb0082 0x26cc54f8219081a 0x27fc53689d71522) (w 0x10f63f082fd8de6 0x205c284860d0c0a 0xd6c30b81710f3a 0x51409c810501f2)) (q (w 0x181607d814b0c86 0xd940a4862708bd 0x1e743ea843c902f 0x4e407c861702e2) (w 0x142430f814b028a 0x1dac3028589102e 0x3ec2e3856b0f02 0x22dc4998b8d1262))) (q (q (w 0x4141ad84d3126e 0x278a21ec6430212 0x44a302c217045e 0x99c10b82af085a) (w 0x27544d882430496 0x129c1cd89ab14f6 0x1f54379843b1b8a 0x10f4269893910b6)) (q (w 0x52c08280f901f6 0x44e3218173028a 0x3a8a133c3390559 0x3cca089c11313b2) (w 0x213478b88071512 0xd7413488f6887b 0xbf454f815f02ca 0x3c12e8f3282bf)))) (q (q (q (w 0x2cfc16582d31092 0x9761c183ca82cb 0x13e428487d502bd 0x2a5c30b879d0c4e) (w 0x3e40b88a6d13ae 0xd6c2d5852f020a 0x3fc0898903087a 0x24c459f86430212)) (q (w 0x1e041b2893910b6 0x171c3b5856b09a6 0x1e7412e80fb1526 0xd6a0afc7e102e2) (w 0xd6c317815f0c3e 0x2bf40cd8b1482bf 0x2df4493425d9382 0x1bcc0e5819f0ca6))) (q (q (w 0x26ac3d48269042e 0x26c453c8a73150a 0x9741cd82cb93aa 0x59427c860d1b8a) (w 0xd9459f843d0c2e 0x5962f5843b0ad6 0x3cca169c8eb1e51 0x24e442d893f18b2)) (q (w 0x35e217ec931167e 0x9dc1c3838d0fa2 0x371417ec2fd18fe 0x221c0b282d30c1a) (w 0x16ac29785eb17aa 0x2cfc3b58903087a 0x134c49c885b1262 0x1e042b585c706ca))))) (q (q (q (q (w 0x3bec28682d282cb 0x22dc2c385eb02ca 0x10f408280f9126e 0x42407f876b1206) (w 0x24e442d8931167e 0x15ac2e3836509a6 0x185c16541658f02 0xbf46e2839b0876)) (q (w 0x221c3ea8dc504ba 0x240c2d5852f17aa 0x1e0449c8931167e 0x171c3b5856b09a6) (w 0xb2e3ee8b1e84bb 0x974235862709f2 0x24cc5c681650b12 0x16ac297810501f2))) (q (q (w 0x3fc3b58903087a 0x216c4988b3f0212 0x171c1b284d31272 0x2c020b2c7810ad6) (w 0x18bc0b2425d8c9e 0x190c089815f0c3e 0x188a07dc0fb06b6 0x304a089c02d098e)) (q (w 0x604297802d098e 0x17e42f7815f8b56 0x15ac2c6858f0a22 0x3ee07d8e5882cb) (w 0xb4e12983f106d5 0xb561fd82d5111d 0xbf608587e114a5 0x1e740b880fb0799)))) (q (q (q (w 0xd76010892e86b7 0xdac17987dd0e09 0x20446a78c0b04a6 0x116c78189171272) (w 0x24c459f87810b4a 0x16342c78511161e 0x2e342b585c70ed6 0x3421e5c4d31266)) (q (w 0x219419682ad0622 0x13dc2f6892506a6 0x34630980a30426 0xb4437684290fa5) (w 0x6e45558b3b0de2 0xa0c12680d10c06 0x126c26284970476 0xa9c0898623030a))) (q (q (w 0x204442d88310796 0x52c5b289391042 0x23ac402843b028a 0x224c42788411e06) (w 0x4fc3fc88190ffa 0x2cfc3c085a508b6 0x144458781491262 0x171c3b5858d0b1e)) (q (w 0x134c4998b8d0ad6 0x42c6a740d18faa 0x18cc1ae40d181a2 0x37c32985470176) (w 0x35a44ae87070aca 0x101c4d7826b040a 0x29ac21884550812 0x274c52f8a5914c2))))))) (q (q (q (q (q (q (w 0x37e37981f314a2 0x208c45e84f70c25 0xba41fd888b1122 0x31441b583530372) (w 0x1f54194843b01be 0xd415582af0612 0x11a4288847108ee 0x1d46e0858d0b1e)) (q (w 0xd6c06880250212 0x1dac587814b028a 0x216c41885c70ad6 0x24cc5c689391022) (w 0x3be2068c0fb09a6 0x314437583551e5a 0x57a109cc0b04a6 0x3c5459f8a6508be))) (q (q (w 0xd54492415f88b2 0x59408986f10dde 0x3c7a153c5ab0302 0x97427c42d194ca) (w 0x6142a5852b03e6 0x3c0c311807f1baa 0x3c5430b813f0b46 0x2cfc0af82a708b2)) (q (w 0x144422c85ef1e2a 0x57e2b5858d0b1e 0x1e40f98efd12b9 0x30ec16881811b62) (w 0x11642f7861714be 0x15ac2c6858f0a22 0x24dc45b815f0cc6 0x24e44188933171a)))) (q (q (q (w 0x1e042e384d31262 0x17bc40882130ed6 0x16342c7851108b2 0x24dc45b815f0ad6) (w 0x24e44188933171a 0x1e042e384d31262 0x57e06880fb0ed6 0x3be2109c4090335)) (q (w 0x3ec17e425d8c4e 0x8bc32842a782be 0x30dc52f82a705a3 0x185c07d815f0216) (w 0x1114529415f81a2 0xa9c3ea80de854f 0x37040ea8a1d004a 0x11dc238846901a2))) (q (q (w 0xabc19488310302 0x15ac084858f006a 0x1dac2e38933171a 0x3ec269893910b6) (w 0x32a206fc15f00ea 0x1a2c14140fb952e 0x2dcc4128535109e 0xa9e15582af0612)) (q (w 0x1a2c2188f0b162d 0xa9c3768a7f13d2 0xd4c22082e901f6 0x31441b5834f0e9a) (w 0xabc137830901be 0xd409c85a30556 0x28740c081d50a22 0x37042c6858f0bde))))) (q (q (q (q (w 0x1c000810900ea 0x1e043b580d102be 0x216c41885c70ad6 0x24cc5c689391022) (w 0x1f7c269893117aa 0x159a003ce590003 0xc5c1cc40d19842 0x1f1422a87531766)) (q (w 0x157c6b840df8de6 0x34641d88d4e81f7 0xaaa0afc2c9000e 0x126c13b8623006a) (w 0x125c6ba41138226 0xf5449241d588e2 0xbf61398428854f 0x1f246e886fb1b39))) (q (q (w 0xc601480308613 0xc4637886ef1249 0x1c721adc36502bd 0x13d43d687d30fba) (w 0xf2e3f08d2e86bb 0xdaa196c32d10c1 0x2a5a214c24d07de 0x10841ae443d8fc2)) (q (w 0x44c5a681d5059e 0x94c126891b0c46 0xd440a68ba5100e 0x24e4408885b110e) (w 0x2cfc2d2805716ca 0x144458787811262 0x171c3b5858d0b1e 0x134c4998b8d0ad6)))) (q (q (q (w 0x263c17983fa8227 0x3c921aecb350ce6 0x11bc23581d51bb2 0xf12220c1010ad6) (w 0xf161ad879d0706 0x1f4c13b85310e39 0x10841ab87af0712 0xbcc3824445859e)) (q (w 0x117e129895906d6 0x894253c61501bd 0x94408944c78862 0xf2227acba50227) (w 0x1c68c44f78706 0x14be1d28a808a57 0xc4408945358fba 0x1dac29a8351174a))) (q (q (w 0x24c411c856b0f02 0x44e26989391022 0xbc415780d30101 0x1f4a069c23905d2) (w 0x34c1fd84210f5e 0x369c63f85310a66 0xbc611c87ff111a 0xdb4178846f13e9)) (q (w 0x1ee43b58253061a 0x34c1b6453186a2 0x108443080b9049a 0x142c63f8e3d084a) (w 0x22a4220847b09e2 0x4443ff881f000a 0xd4418882390202 0x1f7422244418ad6)))))) (q (q (q (q (q (w 0xd441268b4c888b 0x24943d287c48a67 0xba41548277047e 0x14cc1b683e707f6) (w 0x8441888531088a 0x223429a8e6706a2 0x1ffc457891b1086 0x43c0888101000a)) (q (w 0x8e43b5852b0226 0x204442d8887000e 0x2d945ea89391042 0x24c459f85a500ae) (w 0x15ac3c085c709a6 0xb2421d87b9161e 0x94c299411382be 0x44c1ad8d5082bf))) (q (q (w 0x26941d28a8486b7 0x13d21e5c3cb0faa 0x13d626989391022 0x1c08983c50795) (w 0x23e405d8066878b 0x72c0e8819f014a 0x9dc178807d12f6 0xabc154806904de)) (q (w 0x10ec10883fb05d2 0x27bc4e583c50466 0xf9c3ea8b09134a 0x2234222815f06da) (w 0x1ffc457891b1086 0x3e40878111000a 0x399c1a8814d09ea 0x44c1ad8f2f0796)))) (q (q (q (w 0x2d942d2849500ae 0x216c4088821167e 0x24e44988139110e 0x1e043b584d3161e) (w 0x1c11c85c70ad6 0xfec17482a880cf 0x19a052c41b070a 0x125c23d40678fbe)) (q (w 0x238c473885f114a 0x8ea089c5110c26 0x8ee24b849b10e2 0x29b2100c201088d) (w 0x2182174c9b10812 0x22fa178c335065e 0xcb2197c60d0c02 0x13c4437432d8666))) (q (q (w 0x163c28886228667 0x102422a435b8b1a 0x4441288ba4870b 0xf2e5518d68878b) (w 0x1116235849d03a9 0x13e42d5814f0009 0x4042b5846b088a 0x269a0a7c62d0c52)) (q (w 0x14c79844f5843e 0x15402782aa8a63 0x2a6a02ac5310b56 0x1c3f089a10a5e) (w 0x14c6675868c8a5f 0x14ce12683f506d5 0x1fe2297c7dd0a5d 0x44c47185ab029a))))) (q (q (q (q (w 0x39a29ac5110c26 0xfac0db815f029a 0xc441e28887126e 0xdbc49f87811262) (w 0x171c3b5858d06a2 0x2e944998b8d0ad6 0x39e26989391022 0x17bc073861f0a69)) (q (w 0x24cc5c6858d0b1e 0x24e440883c5167e 0x1dac3c089310622 0x171c2698351127e) (w 0x9dc63f40e78ad6 0x18b40a785ab071a 0x4041a8856b02a2 0x10843d783da829f))) (q (q (w 0xd441268369169a 0x38f43e8869086d3 0x2e406943db84ee 0x24941ea83fb058a) (w 0xdb4069c3db047e 0x13e4235850b06d2 0x1104313862b0332 0x2f5459f814f0422)) (q (w 0x43c2b583510622 0x1fe4445883f000a 0x1ff440e800f106a 0xc520a7c2390202) (w 0xe341c582770f9e 0x168c26780d2858b 0x6641b4836d058a 0xccc286862f0422)))) (q (q (q (w 0x53c2c485eb0c26 0x208442d88870fc2 0x22dc5ea8933171a 0x1e044988311126e) (w 0x14475810f0ed6 0x20d43fc888b107e 0x4043fe881d001e 0x20441e2806701ce)) (q (w 0x134c1a8893f1272 0x8e4297856b0b8e 0x34e033861f000e 0x39e6e785eb0c25) (w 0x39c2c4847504b9 0x94c2b583510622 0x8e400288eb021e 0x18642ff8f22829f))) (q (q (w 0x143ff814f0c3a 0x34c1298ba50202 0xd441e28311127e 0x15ac3c0876b0a5e) (w 0x19c00382390b8e 0x2e3449c88111262 0x1f542698933166a 0x127403884d4800f)) (q (w 0x34e13b869080e3 0x24920a7c75b0cf5 0xddc52941998f9e 0xc560a68d828423) (w 0x9aa0ccc3590332 0x1bcc17143698e12 0xf16379842c85c7 0x30421eac6f30801)))))))) (q (q (q (q (q (q (q (w 0x1bcc5ab43fb8de6 0x10b63798d548803 0x5a1ffc6f307fd 0x1bcc5d940178de6) (w 0xd1637983448883 0x8200ec6f30039 0x1bcc70a40218de6 0x14be3798df08a17)) (q (w 0xd0a2c3c6f31a6d 0x1bcc5be43438de6 0x18563798cc48bdf 0x84652f8211130d) (w 0x1f744d083b11535 0x1c3f086170422 0x614d80670002 0x2041508daf0659))) (q (q (w 0x2003c2390ffe 0x614d80670c3e 0x25fa033c357054d 0x2065c08997044a) (w 0x249a108c017125d 0x23e2150c0170042 0x156c2f780170042 0x7449442a78abe)) (q (w 0x271a196c0170042 0x13921abca9b042e 0xd4449f46198dae 0x26fc11289a68c3b) (w 0x7410846058c0a 0x84c61b42118042 0x5c01088e88c53 0x190e10e8ba08c5b)))) (q (q (q (w 0x2622327c65b0cdd 0x274a36bca510216 0x9fa376c97f0216 0x14c2d5427f9b7e) (w 0xe7c1ce852a8de7 0xe7e3688d96873b 0x219238ec6890501 0x297a1f7c3e907de)) (q (w 0x16aa3d7c9970216 0x196c33847d1893a 0x26840858a668ce3 0x25f40878986902f) (w 0x42c4cc481d986e 0x54c3e8482594c2 0x2f4427a89be8fa3 0x15ac55a87c289eb))) (q (q (w 0x52c0b248378b8e 0x171c3c0876b0106 0x20fe0a28d948107 0x856321821513ad) (w 0x275a321c1a105c5 0x2752420c219045e 0x7d46d84843844a 0x8a44d94849828a)) (q (w 0x1c74492484b8466 0xe741d78a6c8e3b 0x29441d18a52873b 0x52c587439d873a) (w 0x8400e8022909b 0xbec3e4485f802e 0x21c6664898890df 0x18b2446c03506b5))))) (q (q (q (q (w 0x223e680862d803a 0xb8a150c01d0541 0x20e429548918856 0x210c53c48938002) (w 0x2e3459f80829087 0x24c449b88871062 0x426989391266 0x2296168881c8107)) (q (w 0x157407048a994be 0x38612f82b90156 0xe343e784250e39 0xaec070425f8716) (w 0x31412f834f0702 0x13e44278509003a 0x23dc02688070ffa 0x1361d783830012))) (q (q (w 0xe2c062c41303dd 0x5c171834f018e 0x2a4053816f0702 0x67c026801104c6) (w 0x7440e581a10346 0x4244d98ae51082 0x275c07c810501fe 0x20c54889ff153e)) (q (w 0x2e741d7814b106e 0x1e043b5856b0b3e 0x189c31786170002 0xe0c00489310c56) (w 0x1362698939110e 0x294c4c388a90105 0xe741c18009009a 0x1f7c44986170faa)))) (q (q (q (w 0x20e1d78892809b 0x262c053c84d0739 0x20e02688930106 0x13404180a7130d) (w 0x10bc448404d9126 0x441c804c8107 0x163c01484d4809b 0x11c470940a788e2)) (q (w 0x3fc08488068153 0x163c237816481c3 0x24cc5c680a682df 0x3c72053c937116e) (w 0x67e59a8b8d0cb6 0x97e31986390421 0x2682026c7e10099 0x1f841d442638216))) (q (q (w 0x1f744f542b98a56 0xc2c1d182c88577 0xe76176825a8703 0xae600083810571) (w 0x2a2a1c0c633133d 0x25e27a80970776 0x18cc0f08523133d 0x229476084090c72)) (q (w 0x25fc4c5881d134a 0x25e07c8097132e 0x340401b8dc31e11 0x102410e821b1d82) (w 0x201c28684f8806f 0x22dc05480a7099e 0x199c31140a7926e 0x163c1b88511006a)))))) (q (q (q (q (q (w 0x43c04b8a4a83c3 0xd9400080a703c2 0x20441c180090c3a 0x1f543f08a71171a) (w 0x18ac31387df0fba 0x24cc2b587cb1182 0x168c09c8e31062a 0x1e041a887cd0716)) (q (w 0xae46568939110e 0x29e026876b0b8e 0x274452780371485 0x28f44d68a9b0a56) (w 0x2a407c810f012e 0x4e405385890b1a 0x1f3418a838b1c62 0x43c086270c56))) (q (q (w 0x15ac30e835106ca 0x24cc5c683830012 0x32b449c888714e2 0xae4026876b0b8e) (w 0x1f7c3ee87d50fc2 0x292c1dd82c8806f 0x21343ee80011342 0x2a5a01bc2b9006e)) (q (w 0xdc52487e1075e 0x13601b8a650002 0xd4465683111261 0x18441fc88d0812f) (w 0xe8c21e40a79aae 0x2924026809714fe 0x1e042e38001006e 0x1a72000c56b0ed6)))) (q (q (q (w 0x1a62005c6d50016 0x4144d140378dea 0x144442e404d9392 0x7861308c5c812f) (w 0x281a10dc8db0f85 0x25e215cc55d0ac6 0x2e1c3e1443d868e 0x13d631c8a0689a7)) (q (w 0x194a286c47510b9 0x202c46d452b8a3a 0x20bc46781648c3b 0x188e4408885171a) (w 0xb8a120c2411e0d 0x3b54326471d8e12 0x13ec27f851d0cae 0x123a41bca3b0f82))) (q (q (w 0x1a6c4d048399832 0x233459f8bd50f86 0x15ac237849b0b1e 0x1dd45e048418eea) (w 0x224607084f8909b 0x2382449c8810715 0x66440348a59cf2 0x20a425184f9168a)) (q (w 0x31bc63e85eb0c56 0x15ac1038d6d169e 0x26d2454c14b0f1e 0x102452948bd8eea) (w 0x4cc58d48d1935e 0x239e016858e91c7 0x1e3c3e8849d19f5 0x246e67d87c29207))))) (q (q (q (q (w 0x2a249fcdff0305 0x25345b6497b8c56 0x169446e88cf121a 0x1c66250862b0e32) (w 0x2cac4d5c7e51539 0x276600083af136b 0x27623ddc7bb0cd9 0x1cac33649d9876e)) (q (w 0x27a66668ada8e57 0x27d658487d71609 0x29a2544c7e514cd 0x2a245298001077a) (w 0x2e341b349d993b2 0x15ac517886b11b6 0x196c23785c50ef2 0x18ac02988ac86cf))) (q (q (w 0x236c0c085f90b56 0x602435c56b1056 0x3c6c77c4aa380de 0x2aae2b5886b0bf2) (w 0x281a55ac229138d 0x592587c55b0abe 0x21ec59f882f11aa 0x52c59e816590e6)) (q (w 0x2df63aa867e96af 0x31ca5c0c87502fd 0x240e24e890300a2 0x3a0a5c3c26f0719) (w 0x2e86389849b11b2 0x163a5d9c8871c61 0x336457f4bc18cce 0x302e3bc8dea97a3)))) (q (q (q (w 0x2e62608c4350731 0x1f345d94c138536 0x31661d18a829767 0x3b9a650c0011975) (w 0x2de463e88d703ae 0x42c3bc856b0b1a 0x1f6c54541d7828a 0x33163e68e309953)) (q (w 0x2cf4605846f02c9 0x1e3c08587790ad6 0x5fa664c14b06a2 0x21d459e4ccd83fa) (w 0x34be3eb8a9a99f7 0x1e3c53e4d378fb6 0x1de45ab4d518f16 0x10645a54b578216))) (q (q (w 0x1f945964d5583fa 0x34dc6c1ca9f1af3 0x2e3c8800a9b0b 0x328665083bd1b09) (w 0x35d26c2c3bf1295 0x163a250c4a30942 0x2e341b8835b006a 0x16326bac779176e)) (q (w 0x14342c64d9d8c06 0x2edc5c68dfd0b1e 0xd4089450d8ef2 0xdc42c7858d0b56) (w 0x2edc5c688cf1bfa 0x15ac1c58881110a 0x2cca01ac3510ef2 0x205412d4113944a))))))) (q (q (q (q (q (q (w 0x236c379818084b7 0x224a379c1491056 0x18ac313841b0a1a 0x2f7a286c3510ad6) (w 0x460988158002 0x9f42518c729127 0x289625e86a08947 0x369e5838d0115b1)) (q (w 0x36be72a8633140d 0xd26dfc7e31655 0xd63c786270836 0x268a2a4c54903dd) (w 0x36ba6e2cb071d5e 0x87c56c8dc51b4e 0x11026d7cb071346 0x6e47424dc5867e))) (q (q (w 0x1e1c3178dda9b9f 0x2224446836a9bb3 0x1f02446cbb7171a 0x53e383847f029e) (w 0x2cf2446c7791119 0x44c21f88e11022 0x1e3c0858d6d0bf2 0x2a7221fc14b06a2)) (q (w 0x440a8ddb8746 0x37c63d98ec29bd7 0x354a1fac3f51679 0x2c1a6fccb07044a) (w 0x21926ffc61705a2 0x107c2118bb707ea 0x183c5a5882b155e 0x37fc4e481f51b2a)))) (q (q (q (w 0x2b0c6fc89ed03ae 0xbb416a41d78296 0xc3c0dc83d105ab 0x20441c68b3d1886) (w 0x2de408988e1110e 0x52c0eb8d6d0bf2 0x37ac5418b9b06a2 0x32843dc87790b3e)) (q (w 0x2a744ec88930216 0x31f20dcc001102a 0x11521fac6090412 0x7cc1068413087a) (w 0x102430f8d6d0226 0xd440a583f51392 0x6e41d18a831736 0x224c0858815153a))) (q (q (w 0x1de4000856b0b3e 0xd20dccca113b2 0x107e0a580358a1a 0x42c21ec3c11341) (w 0x14363f281b913b2 0x2a0240ac43d0371 0x201c11f48658756 0x2fdc238846f047f)) (q (w 0x10fa449c7791816 0x276440a8865083e 0x56428687870f72 0x5663f38ca10372) (w 0x10043d984110f89 0xc8c031801d05be 0x1a6400584b90dea 0x1c2438382b119b2))))) (q (q (q (q (w 0x163c2348e6f0cfe 0x1b543c8856b0b3e 0x1f940ac42b18cbe 0x1e9459a88bc82b3) (w 0x15ac517836711b6 0xd9e32d846f0f16 0xdba200c1451999 0x1e74609441f8b26)) (q (w 0x35b43238b788a1b 0x42c3bc86f58c3e 0x332c47048158f1e 0x22f63c7856b0b52) (w 0x288c536878f0de9 0xa6c3ce83ab077a 0x2aaa37ac10b0ef2 0x11dc5a28b3f0332))) (q (q (w 0x302c4398bb708ea 0x42c3bc856b167a 0x2aae31383510f1e 0x7cc1f38cfb169d) (w 0x22f430b86510f8a 0x42c36f87a30ea6 0x1d6c1258c5e955f 0x236c3e28c43171a)) (q (w 0x28bc5498b8f02ca 0x5c43bc856b1082 0x33241f3878f0216 0xa6c5118aaf1516) (w 0x2a1c37a8a910f3a 0xef41d58a6d0a1a 0x3b3c140484193b2 0xe346218421084a)))) (q (q (q (w 0x235c44388111c62 0x198c2378cef1206 0xd443c7810b0ad6 0x2d2e5438a8b1992) (w 0x30640058011091d 0x2e125826f073e 0x188c32f8c43071a 0x1b545a58a9302ca)) (q (w 0x15fc5578841152a 0x2a4408587790b3e 0x288c543850d0dea 0xd443c7879d0536) (w 0x27641de83ab14da 0x123e5ea830c873f 0xdc44b2887308ee 0x1de4129865b0066))) (q (q (w 0x9440af450d86a2 0x1bd661985a882bf 0xaac1868e17000d 0xd441298e8f0066) (w 0x54c251484184ee 0x2d2e3bc841e8947 0x2cfc5ea83db0b49 0x2efa1edc787168a)) (q (w 0x2de63bc825308de 0x21cc59f8d530b51 0x19c0af4bbf8ad6 0x19e46b88cd110e) (w 0x19a5decbbd0b19 0xdbc1b88251047e 0x19e1a888d71022 0x264411fc6d30f45)))))) (q (q (q (q (q (w 0x304e1df899b0f22 0x1ecc29182c7133d 0x8bc76087c503a2 0x20742048ba90f5e) (w 0x30661df836501f2 0x30ce13a849d18e5 0x266462fc6cd0f45 0x1e446098c1916f2)) (q (w 0x2e641a8856b1336 0xdb2609c3bf0f3a 0x38f4210815f014a 0xd44443885b1022) (w 0x10245c88bec814b 0x444080881d1082 0x1e1c3bc83650f3a 0x30662b583510946))) (q (q (w 0x21ec00388d511cd 0x57c1b882a90556 0x220442b8e3d0842 0xd443bc82391aea) (w 0x1942003c50d04ee 0x187c31789970102 0x1c0a686f50c2e 0xd4425187871832)) (q (w 0x2682473c2770ad6 0x29448886910e26 0x43c08887f91116 0x1e1c3bc82390f72) (w 0xd44639814d0946 0x30662b5849b04ee 0x267c4cb8081058d 0x1c1c4d087b30fc6)))) (q (q (q (w 0x92c2348d690f8a 0xdbc1b8858f07ce 0x23f476d89991832 0xf6c46f8873119a) (w 0x304c13b88e70936 0x1e742b58b99077e 0xd72473c3510ef2 0x1fe421088db1116)) (q (w 0x15ac61981131666 0x43c1a887870ef2 0x11bc12981010222 0x35dc46a891286bb) (w 0x263c1b688b310f6 0x54c10a89fd07ce 0x94c237835d02a2 0x1de43dc856b0cc6))) (q (q (w 0x2a2c1cf8a3706a2 0x26cc07c8a951dca 0x2a4a489c61f021e 0x1e444898c1398be) (w 0x22cc02e4913952a 0xf9c09c898f031e 0x2a4c61589fd06ba 0x195c36686170a96)) (q (w 0x2a445e787a30ca2 0x3e408789b31226 0x1e441cf8a370f72 0x17654a8ee51516) (w 0xd442b58b791825 0x2a547728a8b0f22 0x1761cf8a3700ba 0x23dc34987591945))))) (q (q (q (q (w 0x1b6404580910f46 0x16245498469031e 0x172c2ff8a8b1082 0x85446b88e11562) (w 0x4e40a880a513ae 0x1de41b2861f0dea 0x3e413b898b0f0e 0x222c08789b3000a)) (q (w 0x128c11c81110ff2 0x4042b58351146e 0x126c2af8a8a800b 0x23843198c2d1532) (w 0x1bd40a880a513ae 0x194416386570c2e 0x222c0028a91179e 0x44408089b30ff2))) (q (q (w 0x1e1c3bc87b9021e 0x9dc2b583510946 0x28dc11c898b00ba 0x14d2002c39f11ce) (w 0xdbc2c6858f036e 0x2edc5c68803119e 0x1bd444088850c4e 0x15ac001814d14aa)) (q (w 0xe1a887870ef2 0x194416386331531 0xdbc10f83e71842 0xf6c46f887313ae) (w 0x2a4400180070936 0x9dc002850d191a 0x262c51b805d0946 0x1ee42b5835111ce)))) (q (q (q (w 0x1e1c3bc8239073e 0x1e1d38988800b 0x17653e8ee514e5 0x1d4c3ca82e90f89) (w 0x29cc36c8a7a8117 0x1e1df8006814b 0xeb453641b7800a 0x6dc1aec98b042b)) (q (w 0x216c2474005800a 0x94c337890511fa 0x16920dbc3510cb6 0xecc4c3448f91c2) (w 0x172e00283bf0a6b 0x172c4c583b914a5 0xc8466c4005800a 0x39f22e5c723097a))) (q (q (w 0x187c0a58d6d0c8e 0x30e22ffc10b0ef2 0x7fc5084647841a 0x17fc5404759828a) (w 0x11022ffc00514ce 0x237e22a888b8682 0xecc1d387e30bfd 0xa743338a448bff)) (q (w 0x2e340c08c430b1e 0x233c46288311022 0x1bd43d288e111b6 0x52c1a888bd1666) (w 0x199e08587790ad6 0x3a5a473c34508a9 0x3afc46e420d841a 0x52c37a8b330e9a))))))))) (q (q (q (q (q (q (q (q (w 0x298c5288ab304ee 0x2f0a489c7870ad6 0x94c558cb790e9a 0x2f3e53d8c3f14e6) (w 0x42c3bc856b0cce 0x21ac23a858e9827 0x310c43d8bb711aa 0x2edc1298c429833)) (q (w 0x38c4619c8810c46 0x30e608587790296 0x15ac1298b791831 0x52c08587790f0e) (w 0x219c1624b7986a2 0x310c0c0824d1052 0x2b44311816500fe 0x30e4210842516f2))) (q (q (w 0x1e1c2b5814b06a2 0x2f3c313810b0ef2 0x2408587790ad6 0xa0412b8f04979f) (w 0xe346218421084a 0x235c44388111c62 0x15ac237858f1206 0x52c08587790f0e)) (q (w 0xa740c0425786a2 0x1bd44708c431062 0x52c1a88b3302ca 0x240e08587790ad6) (w 0x336260cc8a51665 0x1694155849504de 0x21cc43c8b3f10b2 0xabc42882f098bf)))) (q (q (q (w 0x1c4439948518506 0x1a5c37d82f118fb 0x125426287c90ffe 0x248c2c785a508e2) (w 0x215442d8b8d167e 0xd4c1f3885110ae 0x15ac62f8c5106d6 0x240c32f86830ef2)) (q (w 0x306409f81490cc6 0x20a262fc10b00fe 0xa744338181058a 0x10941c68c43049a) (w 0x30e431181650842 0x1e1c2b5814b06a2 0x390a162c10b0ef2 0x194c66c86970642))) (q (q (w 0x20a459f85ab092a 0x42c3c3856b0302 0x2f3c60943218cbe 0x1e1c3d186d30d9a) (w 0x90446248678d06 0x1e944678051084a 0x306437a81130cc6 0x15ac33388bd1666)) (q (w 0x52c08587790f0e 0xbb412d424186a2 0x310c03b8421084a 0x59436683211c62) (w 0x332412b8a450c46 0x2744112823f147a 0x52c12086170c5e 0x1e1c4338a43146a))))) (q (q (q (q (w 0x24341810b0ef2 0x94c2378ab08483 0xe9c12042578ef2 0x96e16289028483) (w 0x1e1c53c8aff0a1a 0x257a190c0090216 0x1e424a84e70aca 0x219e60c8e7500d2)) (q (w 0x139c319801d0981 0x1e44af85650caa 0xbc2462ce5500d2 0x20441578c5106a6) (w 0x17a4150490390b6 0x231448188e10816 0x210c4ea8d011caa 0x52409f81450ffe))) (q (q (w 0x11a423a847710ce 0x94c32d87131786 0x199c53e80a51502 0x1de43c3856b0b3e) (w 0xc8426180090216 0x14345bc45e98db2 0x1942462c10b10cf 0x219c1624ab19086)) (q (w 0x185c31786271562 0x2408587a30bd2 0x2b4a162c2410642 0x17a612b8a730a1a) (w 0x28ba12dc78704b5 0x3bfc6754867914a 0x1c4c126869116da 0x2044481890d129a)))) (q (q (q (w 0x238446e88cf1502 0x11c43ff87870b4a 0x5243bc849b06c6 0x29cc03f8867027e) (w 0x15ac085800904b6 0x18ac31380a8914b 0x52409f8363114a 0x29cc24d807f10ce)) (q (w 0x17a412d8a7d114b 0x42c3bc856b058a 0x1942162c0090482 0x18bc4e885e9844a) (w 0x1e8c36c86670c2e 0x104c4734bcf8f0e 0x7cc718895b0f6a 0xf9c311807b0f8a))) (q (q (w 0x33241b3886718de 0x52c5e78a3d0936 0x291c4f98a43146a 0x1e1c2b58009058a) (w 0x906120810b0ef2 0x1e1c0a2862f1831 0x239e22c80a8858b 0x297a120c3a70481)) (q (w 0x3bd42504bcf8766 0x221c59a819f14aa 0x1dd432d89111212 0x52c09b8cf10c4e) (w 0x2acc4898a6104ee 0xecc36c8a6314a2 0x1e1c2b5823f0f46 0x18a2250c0090482)))))) (q (q (q (q (q (w 0x1152314c0f90766 0xc5c34c831b0646 0x3b043da870905c6 0x30dc20487c5045e) (w 0x1b3432f83b313ee 0x76c66a43238c52 0x294452c814b00fe 0x18a61d987750cc6)) (q (w 0x18402f80c5070d 0x125466c829304de 0x8945a28b3f0b56 0x6044e986171052) (w 0x1b3432f82c51832 0x2964530814b00fe 0xecc3c3856b14a2 0x299a02fc3230c52))) (q (q (w 0x298c5288a591176 0x2f3c02f80c58766 0x28ca02fc2410942 0x90402f83238766) (w 0x141cf85ff074e 0x199c31388c480bf 0xdaa120c78704b6 0x19bc48288110b26)) (q (w 0x94c32d87c10df6 0x241208a7d14f6 0x2752250c10b0ef2 0xa82314c8431caa) (w 0x18a455886678c66 0x7d4508462993aa 0x23163c381450c5e 0x2292314cd010c51)))) (q (q (q (w 0x96c08587790ad6 0x210c31448a58012 0x22c53e88c5114a 0xc84250866304b6) (w 0x1e5400487910ea6 0x1408585ff00be 0x164c5554321873e 0x52c45e865b06ce)) (q (w 0xd9c2c98b5686cf 0xe7c1908a35148e 0x1e443a98787000a 0xc8602f87950012) (w 0x97e680825f0ca1 0x23141b3c9d3044a 0x1f142048c37135e 0x18bc21381128943))) (q (q (w 0x3141d984a08c53 0x1e543c88753179e 0xc842ff805f000a 0x17e1cf83210646) (w 0x234c408890112b1 0x18843ac40c591ae 0xc8e2998a028643 0x12860a488d71022)) (q (w 0x17fe1d983a714a1 0x1de41a88c330719 0x1bec4ac47598296 0x236c3e48811166a) (w 0x1e1c2b585a911c2 0x244e02f8c8c914b 0x30640b2806d1e19 0xdaa555c10b0ef2))))) (q (q (q (q (w 0x2ccc1f388e11022 0x2ac61298787114a 0x157c51d87b31531 0x2ac430b864d0ab6) (w 0x42c12b8a8b0cc6 0xd4c17e4bcf8ad6 0x2d944928d310fa6 0x256217ec65b17aa)) (q (w 0x23f4609c36b07e6 0x1de412982fd10e6 0x31ac20542fd8e26 0xbf43a487ad18a2) (w 0x201444a84750f0e 0x94c32d8bc308ee 0x9743bc810b0ad6 0x52409f81451e06))) (q (q (w 0x2a6c23a8477179e 0x8fc54a865b1786 0x94c12b82411516 0x2a1c51b856b0cc6) (w 0xe7c002810b0ef2 0x90602f89131522 0x7cc4b088a71515 0x3064508807900fe)) (q (w 0xd54628425d8f0e 0x16ac23484451906 0x2cfc366865f0b1e 0x20ac4148a95171a) (w 0x974313818110ce 0x1de4543856b02ca 0x1fc54987870216 0xe5431c854885fb)))) (q (q (q (w 0x1a5c1488cd90b96 0x126c54a86cd0cbe 0x6142d281f3092a 0x235c4668831167e) (w 0xa463128a8b0b3e 0x1b3432f8c8318bd 0xa442c784691536 0xbf409c82c513ae)) (q (w 0x29b43128a8b00fe 0x2a4c5438a3704b6 0x244c54887870482 0x14085805f073e) (w 0xdba2a4c56b0ef2 0x2db43a68ceb07a2 0x2534126868b0d22 0x233c4088903121a))) (q (q (w 0x126c2d288e111ba 0x1ffc2a48a950e26 0x2a6c148858f08e2 0x29b43c387790ad6) (w 0x52409c8a8704b6 0xb144eb82fd027e 0x2a4c3128a8b00fe 0x28dc4898a910482)) (q (w 0x17c002810b073e 0x168c05483628523 0x4fc148862b0c4e 0x2a2c03f82fd0292) (w 0x15ac1208a930c4a 0x42c3bc8a87146e 0x244c548839f000a 0x86469c424180be))))))) (q (q (q (q (q (q (w 0x1f2417f89fd04da 0xaac67487c284db 0x1a6434b826f092a 0x1fc45d8a950e3e) (w 0x19dc3838a8b1532 0xe84536826d0c4a 0x1ed412582ff05c6 0x2ec46e887c90eb6)) (q (w 0xe7c51b856b1522 0x2b9407c8a9b13fe 0x1408289b30f52 0x1f8c02f824114a6) (w 0x76a136c05f1536 0x76e5458cef00fe 0x29b44b08d5f1d0d 0x2a5432883a10446))) (q (q (w 0x15ac54981db047e 0x8ec0cc8a6c83b7 0x16ac1d0846b088a 0x20a45c68b3f0b1e) (w 0x2a2c03f81811056 0x76c33186250c46 0x185c317862713ae 0x15ac6468a9104ba)) (q (w 0x33620ccc787150e 0xe8424a8a6d170e 0x2a545a28b3f0b56 0x1fc0c088671052) (w 0x1dd454986251516 0x15ac13681990e76 0x294c1cf8a37000a 0x1ec43c3805f0482)))) (q (q (q (w 0x17c1208a53000a 0x76e08587588333 0x20b403c8d5f1bc5 0x7cc111817f12c2) (w 0x18cc75385fc8477 0x39546808a99047f 0x231454589d70476 0x2a6c4d988bb020a)) (q (w 0x2a440ed8a531762 0x29b413b814b1226 0x1dec3c88795152a 0x2a1c0cc87530eae) (w 0xe7c002805f146e 0x2c34237884c800b 0x52c1d38a7e80bf 0x310a0ccc3bf133a))) (q (q (w 0x21cc44081811bc2 0xd4418888c11052 0xef41d38a4914fe 0x42c3bc86ef0de2) (w 0x1e1c1df899d0ad6 0x2a5c0cc83b314ca 0x3102002c0050333 0x1ac44d0423b8ef2)) (q (w 0x9760af83708483 0x2e3462186690b1d 0x2ccc47088db1022 0x42c3bc856b0296) (w 0xa463588a9a84db 0x1e1c136862716f1 0xc4643a818085fb 0x76c0b2829f1885))))) (q (q (q (q (w 0x42c3bc878f0296 0x1435187a283b7 0x1e441df899a853f 0xefc1208b98873f) (w 0x141cf82418f3a 0xbf4523439f853e 0x29f41d983bd14c6 0x1e540048791000a)) (q (w 0x274217ec39f053e 0xef45254549844a 0x1417e86ab0d4a 0x298c12d8a4685fb) (w 0x1e4453e83b3077a 0x2a022d1c7950012 0x76c53345cb8f2a 0x1e5400486b10b96))) (q (q (w 0x86a334c3b30b46 0x1f3c34386850476 0x22f43118e31071a 0x52c3bc810b06a2) (w 0xef43348a351466 0x1dec3a9856b0766 0xbf42d187950012 0x86e14f8005073e)) (q (w 0x2e6217dc2fb04d5 0x1e4454a879d0522 0xa7c10d800505fb 0x2abc40a8a90873f) (w 0x2a2c51b83b714a6 0x2a5400286a90d56 0x29b41cf814b0f22 0x168e14f87950436)))) (q (q (q (w 0x42c1a881651695 0x28dc1db8a530ef2 0x1d4c00285a30522 0x1e4454a80090ef6) (w 0x86c536839f0296 0x160cc829f0f2a 0x45427584b31589 0x15fc4fe818d023e)) (q (w 0x89c20480010cc6 0x5960008dbe822b 0x43c0c6cbbf06e1 0x4544f689c902a2) (w 0x167c5cd8ad91b5e 0xe9454183510ef2 0x29341d88a6904a6 0x59458382330372))) (q (q (w 0x272208ac0011346 0x66607c810f1456 0x2c1c119811504ae 0x6e4526856b02ca) (w 0x44d183b114d2 0x140b241158cc6 0x6643bc818c82cb 0x36bc11989ed02a2)) (q (w 0x1ba42618165160e 0x167c5cd8b1b022a 0x198c1d28a8306a2 0x268c1d88a6904a6) (w 0x1400081b9149a 0x6360a88628822b 0x1ecc0ccc2c7140d 0x3b043e287070437)))))) (q (q (q (q (q (w 0x8ea113c2330812 0x14cc3d28861047a 0x108421288110f8a 0x16a408988e111b6) (w 0x8f608783510ad6 0x8f611e861706ed 0x1f1429387071c0d 0x163c30180a90f92)) (q (w 0x54c0a680670b1a 0x43c3bc856b047a 0x167c5cd82271392 0x29a458983a51506) (w 0x1f3459940678762 0x18ac616423d8716 0x8f40a684450152 0x23543e8858d0c06))) (q (q (w 0x21cc43d8b45167e 0x19c1f38c0b06de 0x36bc11389c9021e 0x594583818d13da) (w 0x8e42b581151626 0x167c5cd81b9149a 0xec453483510ef2 0x44d183a51506)) (q (w 0x9d437a4067800a 0xd440c640a982a6 0x36fa0b2c78f022b 0xda433f423d800a) (w 0x45454142918cf6 0x27b414fc787074a 0x144d1823d1b5e 0xda63648b2a847b)))) (q (q (q (w 0x2caa1cfc0051732 0x8f2259cb130d76 0x268a11ec067073e 0x9a433f439f8762) (w 0xe7c5344487890e 0x268211ec005047a 0x11521cfc9850d8e 0x371422a44eb885a)) (q (w 0x18a63c081148b47 0x3982334cd190479 0x380c6b8468b9a5a 0x4544f58d011caa) (w 0x18b23acca81160a 0x2e546808e551c06 0x1b1c1d48a43022a 0x28f21d4c7810eb2))) (q (q (w 0x18a453c47599aca 0xe941d482330102 0x8f43ac86690fbe 0x1b1c4e343a980ce) (w 0x941ad4629935a 0x23540a9814d0522 0x302c43d8bbf08d2 0x2c14540835106de)) (q (w 0x1eb633183650ad6 0x1a8c1d284510fba 0x43c1f3868b0ed6 0x1e0420486290fbe) (w 0x8e4345865f0752 0xeec334823d00ce 0x1b1c58c43a98cd2 0xeec3e7ca470f63))))) (q (q (q (q (w 0x19a411e80670752 0x299c3638a328753 0x8f4033839f0762 0xeec4c3439f8752) (w 0xe7c14d83a9173a 0xea61dd8982873f 0x299a334c3bb1341 0x19a452547d1875e)) (q (w 0xe7c36586c50cd3 0x2c7a033c23d00ce 0xeec524423d8d8e 0x2c8c000899d047a) (w 0x2922033c067000a 0x3bd4186439f847a 0x220c59a8859121a 0x94c32d87751102))) (q (q (w 0x1f8c6d7481586a2 0xec4534829f13da 0x2caa14fcb2b1346 0x1414f484d8d62) (w 0x1ad43568668853f 0xa7e033829f0002 0x38f4087842104b9 0x244411388871392)) (q (w 0x1c4c3f18691160e 0x128c3bc8b230f16 0xd4413b8c73029a 0x23f476d8b1310e6) (w 0x126c1d28a8307b6 0x2e6459586b70ad6 0x268c14f80670472 0xec4534414d800a)))) (q (q (q (w 0x144d1814d044f 0x5343598000829b 0x27b2033c067053e 0x8bc10b8b070642) (w 0x240c63f848e829b 0x1ffc47580790666 0x52409f8f03164a 0x185c31f88a50342)) (q (w 0x157c23b81cd0ca6 0x163c27d84ff0a46 0x3734062870d0b1a 0x1f8c5838ec10df6) (w 0x1ee42b5859f0366 0x1de456c8ac31646 0x198c59587870216 0x8146f240c584a6))) (q (q (w 0x2f4c4ac41a180f2 0x194a14fcbb7166a 0x23fc137839903ca 0x15943da835f07ca) (w 0x2c1c0d08979164a 0x272446289ed0fc6 0xca42258453018a 0xa6c1e4879915b2)) (q (w 0x215c1298b2b1636 0x5c41b2810b053e 0x51431788a4818b 0x1f8c5bd41a18216) (w 0x27b4218845503cb 0xd941e480c50342 0x2cac03381710536 0xc6c26f40c5800a)))))))) (q (q (q (q (q (w 0xf2451681a18882 0x1b3c0b8829b06ca 0x272446281e48643 0x7963c3810b029a) (w 0x10bc1ca80370d39 0xc840f2803788aa 0x31458986cf0cbe 0xf243cc8ad91656)) (q (w 0x19c0b8829b06ca 0x832062c0051636 0x309c4bc88d71062 0x23144f68b7b0442) (w 0x42c2b5814d1392 0xc8401b414d8f0e 0x5345958d890cbe 0x1e6456c80c50d46))) (q (q (w 0x5c414d83650792 0xde0028b1b00ce 0x1e1c591861f03ad 0x7cc20985a2818b) (w 0x3140ebcd6d0226 0xe8c541814b06a2 0x7963c3810b145a 0xdc5268067000a)) (q (w 0x1f8c5834037800a 0x88607c89fc841b 0x832190c171009a 0x8360b8804d045e) (w 0x22b2190cb2b0642 0x1f0c156847504ea 0x2e3459f88590b1e 0x189c4158829105a)))) (q (q (q (w 0x1e460c81810c56 0x115446f832912f2 0x28b45618b230ad6 0xcce3ba814b0f0e) (w 0x7cc6b6861f19cd 0x221c1ba866e872b 0x44c47088fd0e9a 0x185c5998c1918e2)) (q (w 0x46456285ef0ca6 0x3b0437d89fd024e 0xe6c541814b0f52 0x2eba089c7750cc6) (w 0x1a44bc87c90aca 0x1e1c6b68c19040a 0x27b41e28d530296 0x2c1c08989c9118a))) (q (q (w 0xccc209844b0fc6 0x198c1908b2b072a 0x2a0c3c38ad9145a 0x1401b8a690736) (w 0xd14055411380ce 0x3b043da870703a2 0x3e451684551762 0xc861068171009a)) (q (w 0x6c425680190525 0x31243a987b50c7e 0x1f8c5838bb105a2 0x1343d48321078a) (w 0xa6c0b8859f01f2 0x255c5168b2b0736 0x4ca190c6cf0cbe 0x281c18b831b095a))))) (q (q (q (w 0x1ea476087070882 0x25e2099c6cf145a 0x28b46b682051116 0x156c50343339392) (w 0x53c32983758f66 0x4cc19986171756 0x2a0c22a87e3160e 0x121c1908b2b0736)) (q (w 0xd6a099c6cf0cbe 0xd6403a806d119a 0x6341628c710e76 0x104c1e289ed0c5e) (w 0x255c19083950266 0x2c4c367865f090e 0x28b456180670ad6 0xe6c541878715b2))) (q (q (w 0x36245954133800a 0x4cc3318113031b 0x1401b8a691636 0x44c1d78a4c8227) (w 0xde002803714d2 0x28ec0f384ff16d5 0x169424a86a1064a 0xe64315875f0ec6)) (q (w 0x21ac781813909f2 0x163c301860f08ee 0x2edc59f88d50b1a 0x94c1b5887310f6) (w 0x2b0c591856b1626 0x23144f687870ef2 0x2c6c14687991392 0x227)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,92797499514379624681450173257612252396201908677795846),(2,9335173945988599160896),(3,136902150111256),(4,1491011),(5,2821383227403874763539731930351085418187120677),(6,1139510222064353317),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(24,10920940888539839766533),(25,89767022214937607485693993),(26,92798595707509859617325479124751945554779613520117780),(27,42040750337253195562398297976593776704),(29,11363757332347545362452),(30,1044949476249747589),(35,7342691439533838475398),(36,71335183677961894102401192),(38,9150287705672744869909),(42,56830500705233119050761780671291883527),(46,1121496369619075126),(47,37885188645057900852503848657112080404),(51,76471678930202348856279064),(56,812120101089538250969568321543),(64,869283245211238424),(65,869299743725289634),(69,9335174033398229811228),(71,923348437818286213),(75,2515281263158786803703399991230492),(78,900812294652559497),(79,954862087519273109),(82,9187527987482803634230),(83,2535603292888878097688151082835997),(84,2393557092557860895833533362544647),(88,389300641935207681905832873525591345864708),(89,15100805201),(90,3189150858733424164177580376726053472253952017),(91,1121518367436087431),(98,41209982671520221496135770980275888153),(104,626465669667422616287645532304),(105,886400735498763035595321565225),(111,5131927532009950005767965443883158),(112,15089819494548301324294),(114,4828598669015099560052797649971023293461110822),(115,484619914428539040190036082064241027481628),(121,100067639189659),(122,116010960257179),(125,8302016732800856170608),(137,6985403155102034306581840844977809178904868209400284740792789080238923796),(138,35666558697448434051751967),(146,1031441426146566297),(149,1139536064345972893),(155,13208364209366676987945),(160,8052809885671217246535492279984153),(166,337592178876734345248026992270950137143321),(167,1139538264443166921),(170,689133764974657566),(172,51081027056884454653599809),(173,8560320698774741164228),(175,51509734935509093791522631834990166022),(178,3247018816873397919775),(183,2096708343687157076980366313254206956855244326288335486996),(190,141574247927619700844751997859378682314760),(195,3579051193653321211912),(198,1117018059967373353),(200,11363865449525263376434),(204,9150598490336554909816),(205,76472970819338938503897236),(207,8458052038247732569181269674049613),(208,626467786099367257325945888930),(213,609136625549358441920936198312),(219,2353026940507951205470604561293316),(220,74959636293042663672438869),(224,837758051981418645),(226,1950094376470724646),(234,144294679154210597108698960016868626284550),(235,1551029924276602887291379317815657459491492965317385306132),(236,118211795460249),(237,144297171720381449638656785720373982601241),(238,287228385538451353318900097044),(240,9335097462319832473769),(242,344406965306829627458082309205374282407961),(244,68010268423848631332905102),(256,96716463925156081685487633),(257,12581201908815595192340),(262,614076596096737108025516695573),(264,981897982156111924),(265,9335079445720085012628),(266,1121501870599700534),(269,76473819473166713832603768),(272,9335079425376905306133),(275,1116998820728602676),(284,548888),(285,1032478869355378396349382189109),(286,66527634989097),(287,9224385467181551583391),(288,9187347801166712406040),(299,2109620689267213718255721400049684),(301,17614299403014244670065145186795986969),(302,28320028695955449617202438827066716513288725872646),(303,8301940155661184917556),(305,684608721716158485),(307,89464680084053315413131272),(309,810742502202318980),(310,19608242840928193490152244789146722329),(319,59488916131983744046680402108340305943),(320,10847144907794660253702),(321,6004321182859828938078344638955526),(324,8560329705974398263431),(328,626467786025566774630070681732),(329,609136625549358428175966994566),(330,1035923583082487942),(331,1035927981128999046),(332,1035927981531652230),(335,1032518464258541976166102016020),(336,981897982156128310),(339,9298172442926567202940),(344,17075267792084151680830734621729023717049907803124424405327892),(348,9150598490336890331256),(349,10604191774),(354,26599578147813679740125192),(355,15101190304),(356,1572985),(357,991339),(358,123708951240857),(360,123709957873821),(361,93091014645392451370721300),(362,307041168638452088749129244700),(369,102266259734690),(372,9334903781686459678748),(375,307042983687519092713074475045),(376,14610330271413866733609),(381,851279296895164548),(382,9187591043375480438808),(388,7221164273386064983183097988948036),(389,12214804534),(390,59488956659663841706005026728650768388),(392,11400484168065083408392),(393,108203214796074095909396553),(394,11437512798288868728851),(395,869298093920936096),(398,812119194395110487953636663321),(401,419247152002633912475140212972383449022470),(405,14905446628855839596585),(406,1035947774888738918),(407,119688268305299409180672066),(417,869296994543542434),(418,869296994543485073),(427,725166958697775132),(429,3791284591385592259339281184908107224923029508),(430,1121501864626929688),(432,9224480046622218576019),(433,19275915527383199544317861489042161672),(435,8301940162809351798814),(436,1116958685332578345),(437,1387141674136010772),(441,1121518367436087446),(442,626473529124181722468422590584),(443,123709957873817),(448,68010305529033449633153048),(450,9334921800490532733085),(451,1396149973036613654),(455,1121513960731312182),(456,108505151017481638055821334),(462,10773348932546904498180),(463,92367097782377),(468,106114214813720),(474,1531272257522393141),(482,869299742987010207),(485,762647537465779509494903382036),(487,1108003719927357575),(490,1139514621251829917),(492,1270082716897075218),(493,68623504908037309383305790953674416169),(496,75264118773201901591314632),(503,14905446628856040955950),(505,16979435581),(506,2352999700990719480276698087473172),(509,9298203974172413624516),(511,1139514621721690274),(512,84628054391829918900232212),(513,9261310487124506099878),(517,2096542207671053905721006649448592403062715895584928088068),(522,28317910111549796070685366212282779530186689921028),(523,16040706225),(527,93096623288791425559707668),(532,11363487112520941248532),(534,1139516821281816738),(542,136900539973656),(543,232759326963799324054486687769),(544,1139514071697440930),(546,2150158273491421285300415744196626),(555,1013431975841890449),(559,495510283129988032467235239601061212004372),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124804368744580),(566,107598567378292547061915721),(572,93091568209844249846513669),(573,11953940561512800755716),(574,117112082899145),(576,105565330874422),(579,8560320698774204096645),(584,1026932878649892996),(585,71637415128354257066598598),(592,31149547233130563488077914203203146539888321683476),(593,31133086873891925379137543),(594,12027664488512367419398),(595,626455997559808350312398586006),(596,12027736550504854511622),(601,1117018059967373385),(603,130307430326444),(606,963883583378350214),(607,1035941177416278150),(608,1035945575865442438),(611,626465669077045731788053536918),(616,125908511531209),(617,160630559239959010684460686724348699263001),(623,8781695141208258961583),(628,70125999477814051338330248),(629,76471679389618445088997536),(633,1139548704904274066),(634,74961702855362755492569208),(635,1116991674909917239),(636,15053020595190753755202),(638,923326993851793540),(640,932334193106534532),(642,986377388634980484),(643,119860593524899),(645,8412697195593711812805),(646,257522661737839312978049310740),(647,106115019702326),(649,60487094653075555714904357878188310569),(651,881448370657337264750505599044),(661,1067476821644779680),(662,108203214755541699263078479),(663,65894390187793823386845316),(664,32702415028987521927355516847590045967915260461060),(665,11363433064927097757716),(666,1121502420288307224),(676,8301904120267162320926),(681,123709957595293),(682,17281931556834972879116832989650231304),(688,1616826354777767958),(697,2353017036080536666313911580565512),(702,122060220588179),(707,1139548157497426082),(709,12544200349672429617172),(713,16980590653),(716,13872496534515737878569),(721,76471679389625041823219872),(723,12617996333166656798742),(726,10367493556174091501590),(732,122060220711062),(735,1013428127551529110),(741,136905774465078),(747,9187491976835109216406),(756,123709957873823),(759,1013429776953188487),(760,968391031162069127),(761,1108007568822427798),(764,103367511432038389324652566),(767,136902150111284),(770,869283245211238428),(771,68009715161149554038136982),(778,1013429776952729733),(780,8523332621290513662121),(781,262472608284849956897687650308),(782,849259511784278145045908594756),(785,3467926510924654703377433573605556692495548436),(786,136905708314825),(788,756690507426242588),(790,981897982156013608),(801,6420241645857945133211),(802,14295908485),(803,84628386437713650757320721),(807,107598678076773038438522916),(814,13208377720165559099433),(816,107598382910851808959569961),(819,68010305529033451176714294),(824,107598678058758090038738980),(837,125355600846953),(841,70126147096801536703266948),(842,136905171460325),(845,1612350795918647366),(847,14295670931),(875,6715425574331791884309),(886,6641539518845151330325),(889,1030001779244133835498842128391),(890,2393557092557860895833533362520086),(891,15436906723),(892,2150098843603716468584700197396484),(895,881448370989392170525762625604),(898,13429788193594314162220),(902,130307430383788),(903,138554371571884),(906,1396180210076278806),(908,292185285143085369020371296318),(910,9335119980315284979874),(912,16040902862),(913,16040706222),(915,37887561961829607508515083702670434452),(917,881448370989392170525762658372),(922,99135754568056224505602065),(936,1031441426146336915),(940,900812292571865160),(951,93091900318791571029073940),(959,9187514494832574906515),(979,14430150677),(980,139102919237789),(981,139101979844796),(982,6985349235621883943797124199790893151516256936023134226075900880745832468),(983,8264952076524132671509),(984,1035894441795960873),(987,138555311210682),(989,881451091183166767883663155268),(993,103366404595866019574505497),(999,1035920281392980070),(1000,106114214395956),(1013,15906668685),(1018,15348236069760230293592),(1019,999917328266616967),(1020,1751936540138848260),(1021,1135044007576961088),(1022,1769950938648330244),(1023,1787965337157812228),(1024,139104999809221),(1025,126033542186047456325828627),(1026,1823994134176776196),(1027,1842008532686258180),(1028,107598678076773038304157764),(1029,1032474637598514425730978979908),(1030,255044061096568090691153240086),(1031,3514653),(1032,3547445),(1033,15237542059880044871702),(1034,770030140307300700825265283113),(1035,810731503327289365),(1038,810733705034899477),(1040,3547409),(1041,1751958533056086060),(1042,8412526029114077519893),(1043,16711868521),(1047,3514649),(1048,3547417),(1051,9335178526563302555801),(1052,5132024103121443089838130125373572),(1053,3514655),(1054,126039777491838627939500082),(1055,84628054391823321830498329),(1056,88308679989935549854972083851369005257808004817928196),(1057,7121262956101197283358),(1059,89464347903039054343864345),(1060,20106967047813607907317098882370052116),(1061,1013398437112578076),(1062,1116958685332824105),(1064,402913099930024543022337191212044221743110),(1068,3481897),(1069,3547433),(1070,2515281263158786803703400460992540),(1071,981897982155915292),(1072,1783483730447679532),(1073,14499618272979467206722),(1074,136900539973686),(1075,2089306092920198452017740214599688),(1076,277330607695589446404865884176),(1078,3350833),(1079,139104060022949),(1080,6715317487940734992405),(1082,2531609),(1083,3121461),(1086,1026930671908069381),(1087,1391648022676807718),(1091,3547447),(1092,126033763704625420093005844),(1094,4649841501463635461889897146413960515029188614),(1095,68010121061591063874240552),(1096,2150158272886700134584116373004294),(1097,91302017986270633934625465685317737008822873351143430),(1099,80273342496875),(1101,160950945671151468505186172948),(1102,99135643833552435346219033),(1104,126035128849273411341033549),(1105,124825059259460919339827222),(1106,2821300177236061074461994949456434332703047700),(1107,123708548317329),(1108,711157258988143299667715542268644245380972068164734189572),(1114,3481929),(1115,3514697),(1119,14610298737421724516418),(1120,126035018231867610875183154),(1121,130568490055422470280331314),(1122,26599578147813680008601620),(1123,2271892347914856037619194541916176),(1127,3514711),(1128,9334903780586948034588),(1130,3514709),(1132,1022571721747150195846537592854),(1135,76471679389625041353441425),(1137,74962182511230070920511590),(1139,262470492295739760873408970758),(1140,756685010740740136),(1142,1026900988382969956),(1143,3514721),(1144,900800198816596040),(1146,954843394345042004),(1147,864771401797632064),(1148,1134987379439861884),(1149,80273342496880),(1152,3481957),(1155,2393596711475411687838498813190182),(1157,3137895),(1158,3481959),(1164,963850593599782998),(1165,17281749012675380203244990994883747848),(1166,689132664120836148),(1167,3481969),(1168,71938096822548198350643345),(1170,124826092412252981700476978),(1171,819735405523927094),(1172,1035908187637710950),(1173,684627416702812184),(1174,1008886589873487968),(1175,810728206269186100),(1178,74960817064825511073480744),(1181,657604719426961424),(1182,117111478526085),(1183,2109588500407897874208609993408520),(1184,15348087403687419478024),(1187,3137893),(1188,7932955736241568268438),(1189,10201571352),(1192,684626311486185496),(1195,9335097462319832539309),(1202,257522057164172478927826354196),(1210,981897982155816976),(1213,17614197995917986568886079444981268486),(1216,1108003719121903763),(1222,107598235332395619655786537),(1223,126034354072493372836585513),(1231,981897982155882520),(1236,1139536614101786781),(1237,136352327729265),(1242,16644571256),(1243,1026930674324283433),(1254,900803498021822473),(1260,761165517469425716),(1261,711649014467035166),(1268,16913072200),(1272,126039851215756279643807785),(1274,16913268832),(1276,8744783615018199654548),(1277,419247152002633912475140212974032112369668),(1278,9335079425376905306260),(1280,9335174023512625668244),(1281,419247152002633912475140212974033521770502),(1282,138555109671032),(1283,1117012568181407864),(1284,2454463747326441790823180771172377),(1286,299617156656059775173943246868),(1290,138003005079700),(1292,11437512783995016241190),(1294,84628054391824420939399176),(1296,2064505),(1297,58035154496824818998247447),(1298,4990062091780815740251610734182534),(1299,1026940575633997924),(1301,9335079428125684375700),(1303,103366958002694580072947734),(1309,139104999997644),(1322,11437512798288398827539),(1323,139103523479700),(1335,981901280825409620),(1336,1396163716932083743),(1348,12080128052),(1356,981897982156210240),(1360,8523395679379461947524),(1361,84628054328757533280468999),(1362,7822126636516986896468),(1363,8486403092793753395252),(1365,88307766484496368657793085943800308430404566311444502),(1368,344383037336691058227065364348861931503636),(1369,126455917699124),(1370,1013398437112971292),(1371,1026920778719633462),(1372,139104932765844),(1373,262470492037476332793527459884),(1374,125357748330601),(1376,12618117933655130808342),(1378,1116972980930379896),(1380,126451958227045),(1394,1139514621720789020),(1402,981902380337037398),(1409,1008926177124515936),(1415,9150598490336890790008),(1424,810742502202318997),(1426,9150454357554480742416),(1428,103366736641765694752874521),(1432,1035927977974374454),(1433,103367511432038939215175702),(1434,3416421),(1435,232759326963731751916120752136),(1436,108313439240333),(1437,93091568137790504703533081),(1438,11363577188362450542617),(1439,3383639),(1440,252559716987521837668862312452),(1441,2089320948503085798949074168365064),(1442,3383607),(1443,2547993),(1444,2393542229418190921537392270819348),(1446,3456759802112509794809503356636015011421011972),(1447,84628017489329074735357972),(1448,1139534415481462938),(1449,539803820480350808250998997125),(1450,138552827191382),(1451,160630891486085968999382879855730305179673),(1452,12617996333166656643094),(1453,16846069908),(1454,113643491687329513744179241),(1455,11437512784544503603222),(1456,11437373172956055117855),(1457,102762974726247580644745236),(1458,3383679),(1459,84627943612266493228793864),(1460,93091568025196665124397081),(1461,981885336094474395),(1463,84120693112872),(1464,9297884160865784561694),(1465,262470492037476332793191841836),(1466,945855437818757204),(1467,810732053619703848),(1469,9150310206077084893214),(1470,1112516666678870180),(1471,136899465838632),(1472,11400484171913575448596),(1473,103669669072943054303297556),(1474,36573474423088291454156820),(1476,2548021),(1477,881448370657337257603008897060),(1478,3416405),(1479,8597047495454515265576),(1480,8596867351469420511256),(1481,8707894651363880632489),(1483,1040449725517078678),(1484,65974992961560),(1485,136353804632183),(1487,1013428127148531847),(1488,2292169807873896990894045488398344),(1489,117112082432069),(1490,11363739315200122454036),(1491,138555109081185),(1492,10201341976),(1493,139104999710901),(1494,3088693),(1496,139104999612573),(1497,15975308257629519126553),(1498,1126035161941164083),(1499,3416373),(1500,10367606130769331109908),(1501,2793781),(1502,2352987321590326626487144913600532),(1504,6896306497859711949325325142630420),(1505,19275915559573569796066474858350149652),(1506,9076766473647195152519),(1507,65977207554072),(1508,217903139613466041255649902612),(1509,6641553030194527731764),(1510,7895931627206777421888),(1512,75264081888711604423147616),(1513,16980082797),(1514,3383655),(1515,138003609215111),(1516,1139532766213980314),(1517,15033376864),(1518,12885893184),(1519,16643981377),(1520,102762974708232081482604564),(1521,13422362689),(1522,11274821672),(1523,12886278184),(1524,1008890437224366120),(1525,126451958227017),(1526,139104932921532),(1527,36572293687334791498874900),(1528,703187724824897537175839735820),(1529,1040445326731427912),(1530,16712007911),(1531,2474746160557239841457292339200020),(1532,136892821962776),(1533,138553498476640),(1534,2531625),(1535,1032535084037082625523725967380),(1536,93998336330025013019721750),(1537,8560320698775009566884),(1538,1026930674592751688),(1539,11363716812595618291732),(1540,68915708450501035595899028),(1541,217903139613466045104142041108),(1542,11363716799950899028004),(1543,1040455223679312073),(1544,74355690216367624021074070),(1545,7221300466432589933459888379559956),(1546,13872496543862660726837),(1547,2793801),(1548,2393557092557860909327837691019272),(1549,11437512784544503603238),(1550,8191210140077483212833),(1551,1396151622304178214),(1552,1139534414541717664),(1553,1396163716931960863),(1554,9335160511064878760114),(1555,102762273731957281459183645),(1556,6937351642940008283642415571984406),(1557,8412616123095850721344),(1559,11474298200596664598550),(1560,100067437764742),(1562,102762421323925919114084425),(1563,810733700538114069),(1565,8412616116498780954676),(1566,10330901843836389236756),(1567,8412616117598292582454),(1569,11363577185613537116185),(1570,11363716799950899027988),(1571,125351372595241),(1573,11400484171913575432200),(1574,2924873),(1575,13422567496),(1576,11363577184513824161817),(1577,26599504225741491178561561),(1578,2695449),(1579,29319698135447938820988953),(1580,1116998821802344502),(1581,756683907134595081),(1582,9335097462319832473764),(1584,93695551328666361425813529),(1585,26598766355970296392130568),(1586,2793753),(1587,16912449633),(1588,1396146123605008409),(1589,2810165),(1590,10957762314144546209800),(1591,26297272838392927807021076),(1592,124825059259460919809728537),(1593,217903744076384856869003640854),(1594,125908377215124),(1595,16913006689),(1596,465545827166514644037136952800634645184599),(1597,15975263202941212065817),(1598,111229993457179255739383856),(1600,84628054247701536751951879),(1602,1044961022799618212),(1603,6715326459403781218327),(1604,9334921792243591536797),(1605,12080390196),(1607,1572961),(1608,8744621485983115149468),(1609,10367592616121956859924),(1610,954868681702907988),(1611,14295908373),(1612,8560320698775009263749),(1613,89464237222577360865640456),(1614,17281748995341499385620519706326933512),(1615,125908376780933),(1618,262468981064678267941168398340),(1619,16711360609),(1620,109964048703560),(1621,1108007568553975958),(1622,13872496542763149099063),(1623,113260906021007),(1624,123709957996577),(1625,7896161325634938413108),(1626,11474397264393022095380),(1627,14295400595),(1628,2353026940507877404979661744947236),(1629,16913465464),(1630,102762421323924269040902169),(1631,2292130184724220264900957787332628),(1632,89464347903039054343880729),(1633,89464679944432381115809817),(1634,11437409215496969429017),(1635,12214837302),(1639,138555109081201),(1640,16644022392),(1641,900799095143538729),(1643,105565935476894),(1644,1121523316177813670),(1645,139104999801005),(1646,9076811512392852299974),(1647,1108009218089869510),(1648,33551491928950896100589612),(1649,118210789040275),(1650,74961592138865116760277112),(1653,2150190453584585897409895756611588),(1654,102762421305909871135719444),(1657,99437395434389155948429320),(1658,17281748995341499459303909360840900616),(1659,462803294968600701273900144005811613515780),(1660,14647012062339038109700),(1662,886400735277397600362601693191),(1663,16912769137),(1664,123708817088672),(1665,1026899886588960809),(1666,1013428127618302111),(1667,123709756727456),(1668,14228103252),(1669,10604224542),(1670,14362320982),(1671,9187528005079620517959),(1672,115456917310237957067358270),(1673,8412679160296561352741),(1674,936859236700323909),(1675,7221065244830796531410916342513700),(1676,10201538584),(1677,126458065182804),(1678,963880278937100359),(1679,108203214796074646000910374),(1680,5030646720144626139966433471561894),(1681,812122821762932697843544236040),(1682,130307229065376),(1683,41211057931422660685249863994376003623),(1684,1013430327111630998),(1685,812120101089506725772176728081),(1687,12885925952),(1689,12214345782),(1690,79169199677481),(1691,1572989),(1693,139104060145787),(1694,812120101642945084477399400456),(1695,227807566732794247322431291400),(1696,1134986279256465449),(1697,1035907085977919529),(1698,954842291477291049),(1699,9150485846462082768921),(1700,10201079832),(1701,103367511432038389325045782),(1702,16912769145),(1703,12080586804),(1704,126456051982423),(1705,15100805215),(1706,2393542236369883328221728745922582),(1707,102763306749625409194074141),(1708,9076870068535266418886),(1709,1117019159479066735),(1710,846786653983331405525146026057),(1711,105556404936721),(1712,864770297587703849),(1713,1139548160316448965),(1714,109959283810345),(1715,1130533264211607716),(1716,1139540463466348708),(1717,9298185943824139460677),(1719,16712007895),(1720,119860593524848),(1721,1835073),(1722,4649841501463635461889897146382433668370153478),(1724,16912449601),(1725,1130538760830238870),(1726,933442456991607486040481513494),(1727,93091568209844249846685716),(1728,84931208287543697500405808),(1729,16913006716),(1730,136902150692888),(1731,1116998822607650870),(1732,1117018059497611305),(1733,6247358527968711934142048880492564),(1734,16980082875),(1735,887303695062114436),(1736,11437512786193771044886),(1737,886400735277397602011667947561),(1738,84628054238688839737745430),(1739,1044962122512498852),(1740,26599504225741491111436313),(1741,7261716721353962852075719434764389),(1742,841834288920531196094565294100),(1743,4300366067002634613973448747712537),(1744,711654505246302225),(1745,93696104730988573316341785),(1746,16711999717),(1747,9150508386452532625480),(1748,869298093987987519),(1749,7822320299543273734169),(1750,1117009261793714201),(1751,9150301198877830217752),(1752,2454463750953809558968432324689940),(1753,7822122094977765023765),(1754,89767096033440752204529702),(1755,13134604256868827963428),(1756,1396146124343336982),(1757,954848886466486293),(1758,123709018349721),(1759,16643981409),(1760,84628054382809525573066757),(1761,1067448230181314708),(1763,13909241365938074451976),(1764,2454463750953809558968432324689928),(1765,107598678076773038438522948),(1766,1067459227310989472),(1767,708130115659372115451963482134),(1768,1139514071965794452),(1769,1139516820744863892),(1770,812120101089506725772310945817),(1771,84628054328766330044620820),(1772,26599578147832371840491540),(1773,1116993324244205632),(1774,89464348029139843910148101),(1775,864795044384989340),(1777,15680200863405396246536),(1778,2109588490735310581555671108583432),(1779,65893578449967793822720146),(1780,122060220710935),(1782,13134604256868827963460),(1783,93696104699460626340372505),(1784,139102919336093),(1785,4219251282054889266484086431613062),(1786,968389382095954055),(1787,886400735277397600362400391175),(1789,15975276702193544249352),(1790,11363577191111095369757),(1792,63145550647122476612680803369643114532),(1794,89464348038150891455676424),(1796,13208332683068297371689),(1797,122060219670551),(1798,26598397344524330000916488),(1799,118211795853513),(1800,2031713),(1803,2941239),(1804,217896187293743957622208512008),(1805,117111478493317),(1806,14430150804),(1807,959381083329708165),(1808,2109588490735310590562870363340808),(1809,65803925462006429270951222267762720800),(1810,609136625549340423124380074134),(1811,14227873876),(1812,2064481),(1813,15301640289),(1814,1482849),(1815,108202698242201285109932073),(1816,11437373172956055117849),(1817,89464348029142593159110664),(1818,5132058759699407531524040141357188),(1819,1860020734655774742),(1820,1693419988130267224),(1821,1139548158974116021),(1822,93696104915640006664953897),(1823,7895918079571503816727),(1824,11474343210751126437896),(1826,15053002578593220976646),(1827,107599010100150317097787465),(1828,1067478469435760772),(1829,63778253305456582278062212),(1830,84628054130599149541924872),(1831,981886983952621719),(1832,4219246330294769081509776649846929),(1833,1013428127551529120),(1834,1013423729102028959),(1835,138549740314664),(1836,11275280424),(1838,9076811512392851906713),(1839,1008926177124515953),(1841,609136020496080754009288392838),(1842,84628054139606348930883592),(1844,84628054382816122173046792),(1845,123156577525800),(1846,756671264898752552),(1847,1121526065091354820),(1848,1108003720128938134),(1849,103366958029716727928627222),(1850,19608344260406572436277187413438677014),(1851,16980476083),(1853,14430150852),(1855,125908377288905),(1856,812122821762932697843544301585),(1860,129660541019333776495550486),(1861,123709957988553),(1862,123709488226505),(1863,3800484172986658979881),(1864,10957888430329154650148),(1865,257522055762161382530610438152),(1866,13909376486572957155350),(1867,84628054184646193696636945),(1868,84628054247696588479823891),(1869,15348159470078624301064),(1870,609133602644441524198700105860),(1871,84628054238689389493559318),(1872,123709957603409),(1874,15101313057),(1876,68010268576990810476822670),(1877,89464347790445215167488017),(1878,139104060350660),(1879,123709957595289),(1881,123709487841439),(1882,139102516814029),(1883,68010268640041205327192214),(1884,119687567270473414545522717),(1885,93091568137790504300855325),(1886,1040449725517054102),(1888,139104060186781),(1889,139104999710877),(1890,14430150789),(1891,76473007658793236243456148),(1892,1031441426750709908),(1893,93998336402091954316001318),(1894,2924853),(1896,841827035254919523731119710245),(1897,1108007568553951367),(1899,2150190453584401461496005454520324),(1900,1108003719927685270),(1902,13208377720165559361609),(1903,11437512780696078508057),(1904,10921215642752396894216),(1905,93696104730988573517668377),(1906,16711999689),(1907,15975272215088604815391),(1908,11474329710398611537961),(1909,255044061059611542252406644758),(1910,11363649245956354228265),(1911,19608344260406572030354224055228612633),(1912,841837009926021082789779775561),(1913,84628054391840913613807624),(1914,881448370657337264749968433157),(1915,262472003526792244403747471364),(1917,812120101089506725772176728089),(1918,1013431975439237265),(1920,17613609726801645310645872814238875652),(1927,125908376854661),(1928,108203399286036679835312166),(1929,119989023840511190087385094),(1930,84628054391816724358004743),(1933,556758779173054506858215528194726961496068),(1941,89464347790445215033270289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695509 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0c5918d531555 0x79c3198b6a8267 0x4cc09c839903de 0x2cac19287e3160e) (w 0x29a433186cf09be 0x23144f68787060e 0xa343cc89c9186e 0x2c6c56c83c90226)) (q (w 0xa6c534842d07ce 0x30dc46289ed078a 0x5c420284091392 0x29a40a68a2d080e) (w 0x19c0028037080a 0x3141368b568227 0x6e456183a31506 0x44c52681339646))) (q (q (w 0xf9c2028a690f0e 0xde0028067006e 0x1ed40418b2508a9 0x1e43e487c50e12) (w 0x28b44528c191626 0x129a089ca690216 0x4e40a289ed0862 0x5343c58a2d0226)) (q (w 0x5c414d8a690792 0x25e2089c00500ce 0x1a403c849509d2 0x236c23481810b56) (w 0x94c14f8bc31056 0x15ac3718b130cb6 0x1de414d878b0d06 0xdd20f3ca690216)))) (q (q (q (w 0x1f243e286530e0e 0x129a0f3c84d03ce 0x27b421881e70272 0x185c30f862f160e) (w 0x28b40a683c90226 0x29a40b8884d0536 0x2caa0f3c067000a 0x1d34486868d0e26)) (q (w 0x15ac73986f511ba 0x19c0a5878b000a 0x354c583432184ee 0x3b2c1c643338c3e) (w 0xcca1bac73b0e6e 0xe5630f862f16f6 0x361c002884d0642 0x1f120f3c1e7000a))) (q (q (w 0x1bd446d8685107a 0x15ac0a583511ce6 0x6e462c87790f16 0x6e603380051646) (w 0x19c0dc80c518b1 0xebc53440c5800a 0x79c52680c50373 0xdc0028ad9000a)) (q (w 0xfd42508c26818b 0x2aaa0f3c7790ad6 0x367420543219562 0x21cc43d8b3f11aa) (w 0x2f0c1b5847708ea 0x1e2c2b5865b04a6 0x159472843e58ef2 0x8146b489790e0e))))) (q (q (q (q (w 0x946e0846904d6 0x21ec46a835b0b1e 0x2c4c446882b0646 0x52409f844f07ca) (w 0x1e2c56c856b0642 0x2c1c14d8779080e 0x28b4216830703ce 0x2c8c56183e714d2)) (q (w 0x272461b88c513da 0x5346a984050812 0xc1c0f38b07109a 0x27245348a2d085a) (w 0xf9c2028409186e 0x3140338b231586 0x4ca0f3c005006e 0x1014534806707ce))) (q (q (w 0x79c5268133800a 0x1406280370f16 0xed41aa835a806f 0xa944088b8d18a2) (w 0x238446d807500da 0x1e042b58ac11832 0x42c00086c10ed6 0x1b1c26389ea818b)) (q (w 0x116c22c8b8483cf 0x79e0f38b04854b 0x79a190c6c71451 0x52c0a28a810fbe) (w 0xc8436380c50272 0x1b1c53341e78002 0x374c1178c08876b 0xf96360829b1382)))) (q (q (q (w 0x1d4c6b884ad0355 0x1ea41688bb1029e 0x1a8c3d8865f138e 0xe6c35a86c70536) (w 0x1f7c58283e51aca 0x3e408280010d8e 0x6ae00081e7076a 0x2e341ad8a550a1d)) (q (w 0x1d403682a3110e 0x2b0460c88e111b6 0x1b043b587810ad6 0x40f383b50d8e) (w 0xe6c1da42a3854a 0x1b1c0a58a8103ce 0x6ae0d580010546 0xa6c58282d10c51))) (q (q (w 0x76c54041e78d8e 0x68422a41db8012 0x2c444f582250862 0x18bc30f8b0503b6) (w 0x1b0435187b1047a 0x419086b50d8e 0xc6422041a18356 0x3c42798baa83b7)) (q (w 0x6cc0ed81ed03de 0x8941e2845503ce 0x2c444f5865f12ae 0x185c35a86a30f62) (w 0x2c1431781a1076a 0x1b1c19081ab0c3e 0x271a0d0c0010d82 0x365c58841ab8812)))))) (q (q (q (q (q (w 0xd6c234802504d6 0xc8c43d88d50b1e 0x1f3c1cf8149027e 0x1a8c3b5856b018a) (w 0xc1c36386c10536 0x299c00086b5054a 0x2c12062c0010d8e 0x30dc46289eb0bd2)) (q (w 0x187c0d58409080a 0x30dc0d580c50c2e 0x101c2048405085a 0x1b1c19081a107ce) (w 0x7447840c58002 0x75a0d0c021002e 0xe8c540814b06a2 0x3143c0810b1496))) (q (q (w 0x51442141ab94ce 0xebc52541d78296 0x28a406281ab03b7 0x7cc6d441ab8fba) (w 0x310c1ce8b3c83cf 0x220433288c0847b 0x1f343e58e3117de 0x15ac1a8814b0f02)) (q (w 0x194a151c76b0002 0x211411e42a5844a 0xa8c3118cc4847b 0xebc0a5881714ce) (w 0x292c55f83a31502 0x1dac3c08171163e 0x6ae3ee81ab018a 0xda18cc7dd1451)))) (q (q (q (w 0x1a2a0d5c0670356 0x9b455b435b8cc6 0xe8c35c878114ce 0x2ada136c0010cc6) (w 0xe8c1368a670546 0x433186b906b6 0x2c7c5ab426d986e 0xc2a151c7dd14ce)) (q (w 0x24151435b8746 0xdaa151c7810706 0xa8c1ad439d90ea 0x10241f3826d1cb2) (w 0x19c0d580c5080a 0x1ab45854037806e 0x1b0c12b40c59622 0x95e18383228357))) (q (q (w 0x18e475b426d9022 0xe7e51684a68547 0x2d8c23585ed03a9 0x235460588930b4a) (w 0x21cc43d834f167e 0xc1c14683230732 0xf9c204842d1392 0x28b45618b230ad6)) (q (w 0xe7c58d87990ef2 0x306409c8149027e 0x2a0c218814d0f0e 0x2c8c2b581ab04b6) (w 0x1fc16289ed1586 0x140338a690216 0x9b44e441d5806e 0xf9c204842d11c2))))) (q (q (q (q (w 0x52424d81130b4a 0x1b241998c1903aa 0x15ac03f814d1656 0x2b0c5918787006e) (w 0x29a40858779145a 0x792089c067000a 0x1e1c03380050266 0x145348113149a)) (q (w 0x13342648b848227 0x4ce0a580011832 0x220431186ef1181 0x4cc3e687cb1c62) (w 0x1e1c2b5810b06a2 0x52c00086bf0ed6 0x2a02099c3830012 0x1b2c525814d8746))) (q (q (w 0x299c09980010d8a 0x19c08980010d8a 0x30840cc4113806e 0x2cac10687e3160e) (w 0x5c460c804d0f52 0x52c03f84050f0e 0xdc0028113072a 0x140898d8700ce)) (q (w 0x29341d7811280cf 0x76a033c00500ce 0x19c00086c50d96 0x2a7201bc0370226) (w 0x16002803717ba 0x245c22f40378fce 0xd5440889011e36 0x16345de88d711a6)))) (q (q (q (w 0x196c5e1847508ee 0x42c2b5877904a6 0x205471e40678d56 0x4ce20d86ab0227) (w 0x24040ccc6ab0c9d 0xdac3e088790df6 0x226a0eac77904a6 0x4e40ba83990826)) (q (w 0x10440d980e71562 0xabc15482e504de 0x23ac48b832b0a26 0x19c78d8db7100a) (w 0x2404379835506a6 0x11dc5fb8b3f10b2 0x21cc43c8bb708b2 0x2f0c3af87a50f6a))) (q (q (w 0x1aac32d81d506d6 0x10ec3dc856b04a6 0x1e1c002877907ce 0xcac65c40678216) (w 0xfa41aa880519d6 0x20441b5842918a2 0x1f2437d8199120a 0x196c3bc8bc308ee)) (q (w 0x215c12988db00aa 0x1aac2b58005053e 0x3bcc77b85a480ab 0x2e344188b3f0de6) (w 0x1e1c2b588d7119a 0x16940a4897a81cf 0x11143c3856b0b56 0x2edc59f836f06aa))))))) (q (q (q (q (q (q (w 0x180c0c2882b1052 0x280a0eac779040e 0x35cc00241db8852 0x8367728ad683cb) (w 0x2a02136c7010829 0xb164d0829f875a 0x832195c6ab0a19 0x4cc162420d8fca)) (q (w 0x128c13643339632 0xd4440a8277036e 0x9b64e18d511362 0x19a1a7c7e50009) (w 0x143402a8a810f2a 0x2afc58c83330d56 0xd3c3c38005163e 0x34043198a2680ab))) (q (q (w 0x19e10c85531caa 0x2c4202ac64100a9 0x83402a83958fca 0x28ea02ac1e5000a) (w 0xcca1cfc7c11a4a 0x45453d43338fca 0x209403383ad13ca 0x1e1c106833315a2)) (q (w 0x79402a810b000a 0x1af4772826c80cf 0x26e44e089c5075a 0x8e4033881d138e) (w 0x154085810f0222 0x15600287790ad6 0x340416386330c59 0x1932033c2190aa6)))) (q (q (q (w 0x292a136c55b0c72 0x15602a834f869e 0xed603c820b1bc9 0x1f021f2c7b50e39) (w 0x35d444043f58e0e 0x1f043ad80488817 0x96c2e58624882b 0x96e3318b1f157e)) (q (w 0x10a631287950785 0x2f8c00287e504b5 0xc205425b800a 0x106c13b8e3d0152) (w 0x2c7c1628b1906a2 0x1e1c00287b90ad6 0x1d4c2c940038472 0x143f280028153))) (q (q (w 0xdc12d86d917ea 0x87c4f540038cc6 0x102e3bc8b050f5a 0x110653c8eaf13a9) (w 0xc31787e50815 0x1d543ca83c30152 0x1421d86d90f46 0x96c11c80370f0e)) (q (w 0xe02a800517c6 0x87c72a823f0c59 0x53c51a811513a2 0x10a43a987570f2a) (w 0x28f452186d90c4a 0x1421d80370006 0x35c2001c78700aa 0x27ac13686510c66))))) (q (q (q (q (w 0x271c08a822907ea 0x1d4c3c382c5160a 0xf0c3f286d90f46 0x10ec36c87a30f2a) (w 0xdc085810f000a 0x154002800317c6 0xc54480048007 0x15628e8a3a8007)) (q (w 0x271c1148da5073d 0x195a054c10f102e 0xf943e441158452 0x357211cc3d50f8a) (w 0xf74208423f8f16 0x15602a87c084b7 0xa421cfc28d1821 0xf5600a82431072))) (q (q (w 0x140d58da50729 0x7545b143dd8ad6 0x6144158b8d1112 0x26841f8807f040e) (w 0x1de458f8abf138e 0x21bc62e41d58fca 0xe5400243e58e12 0x8fa0d5c56b0356)) (q (w 0x184c4398627167e 0xfbc4728b6303b6 0x11c440287ff01ce 0xd8c0a4813f08d6) (w 0x126c03f830710ce 0x2c644d082390d6e 0x15ac5148b1f157e 0x6ac3bc80050f72)))) (q (q (q (w 0x190400287e50366 0x9dc0e288e081cf 0x2c64540823f06a2 0x194430b87e50293) (w 0x1407383ad0452 0x75400240e78ad6 0xf6c4398dfc8357 0x2a0435b849b06a2)) (q (w 0x7162b58b19138e 0x7120eac3511bf9 0x39c0d583ad0fca 0x39e00281e507ba) (w 0x140d5c7e5102d 0x34aa0edc0e7038b 0x158c4c789771166 0x27f42a58d7107ce))) (q (q (w 0x8a42378115058e 0x2a44e38b110f66 0x1a8c6d2810f01f2 0x140ed87e517ea) (w 0x354a054c1e501ce 0x1f944e381490452 0x79405481c5075a 0x142b580e7021e)) (q (w 0xa42054c00517ca 0x31c441440e788d2 0xc0548a888293 0x9341b64003800a) (w 0x369c10d87c48153 0x76e58389a30452 0xc10dcbdf0009 0xd8e3cc839e847f)))))) (q (q (q (q (q (w 0x31c06183251449 0xc960218d8e8187 0x2632090c1211549 0x1aec236439f8d56) (w 0xf763b68cac87b7 0x3bf218ac78f0629 0x1e246c843ef8462 0x117e3b68c448817)) (q (w 0x11e222ec45d1949 0x175450e446d8eee 0x123e3bc8b3a88f3 0x2d72250c7971c49) (w 0x1e3471e44a38eda 0x34e3c680d2898f 0x2ca2266c7751de9 0x1dd477844df8b9e))) (q (q (w 0x14363ba857289d3 0x1112289c5df1411 0x1dcc053444588b6 0x25e22c8096814f) (w 0x1c6222cc1431aa9 0x1e341ba445b8f0a 0x30e18f80c286eb 0x362a2b9c78b1ce9)) (q (w 0x1dd45e145938eee 0x16ae35589068b4b 0x219a0dbc6ab036d 0x1e3c37a45cb8ba6) (w 0x18a63ba8cf68c27 0x3bba186c2530619 0x7dc05a462b8f16 0x4ae4d4812a816b)))) (q (q (q (w 0x2052019c7770065 0x1ddc0db41f78d56 0x193e03f8a1c836f 0x172a332c46f19d9) (w 0xa2e5c07f0296 0x308415046698742 0x1a1669980048cdf 0x22a473985eb10b9)) (q (w 0x67c467858d099a 0x22044428b8d166a 0x196c355838708b6 0x2c0457e82770eea) (w 0x1f9c20d856b15fe 0x1f9458c419f8296 0x354a2f5c00508b7 0x233c5a78e7303e6))) (q (q (w 0x9dc1c38885105e 0x140a5841b0bd6 0x67e00287b9033e 0x13b22f5c7e51609) (w 0x1a424a89530aca 0x6043e1820b040e 0x221441788cf169e 0x2ec422d8277070e)) (q (w 0x1b640f286250ea6 0x242b58ee5033e 0x1a140a580050836 0x67c5f18004833f) (w 0x13b63a987a2833f 0x1a1600283b91a91 0xd3c0018669033e 0x141d08d32833f))))) (q (q (q (q (w 0x2c3466c8b168cd3 0x9bc2c78495088a 0xe1c18a87150f86 0x2e345a28b3f0cca) (w 0x306441588290c4e 0x106c0a5864f0b96 0x142b5807f0cd2 0x2c6218ac6850f0e)) (q (w 0xd3a222c6c90d6e 0x67e001819f062a 0xc5600287e510c9 0x1bbc461434f833e) (w 0x38c401a88870de2 0x15ac1a88779087e 0xe0c004841b0f0e 0x38da01ac14b0fce))) (q (q (w 0x2d3c63788290d0e 0x2764531825f03e6 0x297c52c89d31dca 0x52c3f38dd9006a) (w 0x10fe002841b0f72 0x10fc00283c11a91 0x67c1db819f069e 0x1bac377805e869f)) (q (w 0xeac4c4405f82b2 0x1ec0c2443f8782 0x1b6c02f45cb8416 0x2a2202fc56b0d46) (w 0x143dc8315006a 0x265a18ac43f006b 0xd414d83c1178e 0x1aec21e443f833e)))) (q (q (q (w 0x2c1b8443d806a 0x235c4438811183e 0x59432f897f0562 0x26644cd83510ef2) (w 0x167c2bf83c1130e 0x2682005c0050876 0x56421e800b0d5e 0xc5421f83c1133a)) (q (w 0xd3c02f84c3006a 0x67c1db8005033e 0xdbc1f38bec8017 0x131c4408035976e) (w 0xb1c680838080bf 0x35220acc2190aa6 0x1f9416241658b92 0x34043338440833f))) (q (q (w 0xcca158c21f1caa 0x20da162cee50f0e 0xb145f243158f66 0x2f8c00585c91512) (w 0x2662162c00b0b8a 0xac21a7c9910852 0xd4402f42b183a6 0x116c3bc819f0836)) (q (w 0x2c2e48be51dca 0x1b641ca405f9512 0x68202fc2c500be 0xb1c3e28c210f66) (w 0xdbc4dc83e70452 0x131c4408bb71bfa 0xd4420d8da515a6 0x29645398ad10ef2)))))))) (q (q (q (q (q (q (q (w 0xd3c1d6805f147a 0x171421d8d73058a 0x2a4202fc00b0b92 0x2164186419f877e) (w 0x168406941a197aa 0x9dc4408909071a 0x268401ac713006a 0xd441958b910482)) (q (w 0x3b944cd83a71312 0x26144c8898b0ef2 0x17c2cf857f1966 0x1e1c00585c50b92) (w 0xb161df8a6c8483 0xcac54a4381875a 0x9041c083bf16fe 0x294a1c0c05f1dca))) (q (q (w 0x9041c08429877e 0xefc545438180be 0x17c1208381087b 0x2a6a1c0c00b0b8a) (w 0x294c3bc8351006a 0xefc5bf82fd152a 0xeb416287870f46 0xefc54940358b92)) (q (w 0x10f477280350db2 0x171402f82410702 0x59400540358016 0x17c1d9898a80bf) (w 0xee401a800b0b92 0x35245cc4035806a 0xd414d800b0b92 0x17e2ae89668017)))) (q (q (q (w 0x2e01a83c10015 0xd64d185c90435 0x5963a9875f0731 0x86a120c63309e9) (w 0x375c52642c58016 0x10fe70b868e8703 0x20a2220c20702fd 0x9441b844f59026)) (q (w 0x2542b28d148b43 0x2f7a04ac9790b22 0xe944d146278016 0xb142e48627153a) (w 0x2c404a46678016 0x12540ed89c91b9e 0xdc42d7824d04a2 0x2edc5c6883b119e))) (q (q (w 0x2d841f38881110a 0xd44213815103ba 0x15ac3bc86671506 0x2b644d18ac31646) (w 0x27b43178787149a 0x17242e18b071b5e 0x89c00582c50b8a 0x17244d18627153a)) (q (w 0x2e6204ac00b058a 0x2c614d8b2b0fca 0x2c16285c9012a 0x134c3a68c728017) (w 0x265a04ac14b0f1e 0x1972113c5c90b86 0x792162c2770ac2 0xee400141e5844e))))) (q (q (q (q (w 0x35cc0cf44d383ca 0x67e0f284d30b86 0x67c58385c3006d 0x1ed417f8726806f) (w 0x10343d487c91ba2 0x1f944e3419f9762 0x3524002810503cb 0x67c1dc800509a7)) (q (w 0xc01b800b01f2 0x194c0f98e188ac3 0x1a6429f853704de 0xa4a2d7c71f0d2e) (w 0x16bc00e80211c6a 0x1420d8be300fe 0xe1a149c14b0706 0x9dc22d45af9c82))) (q (q (w 0x2f8c03f84450b5e 0x140a582930836 0x1d4c3ae875b0f52 0x8e46a48be51762) (w 0x9a431287070cee 0x1d4c3e482430496 0x145d8840d1ba2 0x2c07c866909a6)) (q (w 0x15840018005006e 0x262a001c0030772 0x264477283a70666 0x1b5c21381128527) (w 0x266c37686ab0526 0x20743c38ee502b2 0x26144c88999130e 0xefc1068a8a8227)))) (q (q (q (w 0xc5431f41599dca 0x190453982b1041b 0xa4e11482c70ca2 0x1024158c7e511ed) (w 0x35c400b801d0042 0x167c680831513fa 0xe32199c229058e 0x9dc0a9c84102a6)) (q (w 0x404088835103ee 0x2b4452c8ad30d56 0x172407c833315aa 0x832199c5850b8a) (w 0xa4c1998a3d00ce 0x194416381591aa2 0x44c1d6859f0452 0x26c2033c5c90b8a))) (q (q (w 0x29620acca51021e 0x270a106c9b9021e 0x2702149ca63021e 0x26ca199ca61021e) (w 0x299a269ca53021e 0x15863c787e50266 0xd440fb89c502a5 0x172408781010222)) (q (w 0x9dc3c785850b8a 0x109c1c841538d56 0x274c09b862f02a2 0x54c5e58ab304be) (w 0x56432082770ac2 0x8347728293075a 0x2dda09bc3330b8a 0x19c09b89ad021e)))))) (q (q (q (q (q (w 0x172401b800b0226 0x262a033c0030b8a 0xd9429a81139a92 0x19c1dc85c9026f) (w 0x1d4c76140678006 0x26441a781538c4a 0x34cc17441598cc6 0x83622d8a9483ef)) (q (w 0x35c459c85f70391 0xdb412587e50cfe 0xd4460f8881176e 0x3b9a0e4c2771512) (w 0x1ccc4eb8923084e 0x258438986331abe 0xbf45298a9b1532 0x6cc0fb820d0392))) (q (q (w 0x152c1638da5075a 0x4542b286d90ca2 0x340466d8755077e 0x1bec3e283e70452) (w 0x72631287530f82 0x5640e48be516dd 0x2b5c3f2843c8393 0x7920acc1590392)) (q (w 0xefc2698a89021e 0x172407c8159103a 0x19c00585850b8a 0x2a2a033c003006e) (w 0xee409b415997c6 0xe00185c900ce 0xd2033c3b11369 0x157450340358006)))) (q (q (q (w 0x76c20489b4826f 0x43c4e4823f0b8a 0xdc320800b14d2 0x19c001803502e2) (w 0x2a001c003006a 0x6ac5cc4035838a 0xa6c00580350b92 0xedc00183c10006)) (q (w 0xd610d800b8006 0x2c01a85c90161 0x26dc51e40038006 0x171c3f080048017) (w 0x1ad452540038006 0x1afc52240058d5a 0x1d62005c9b70016 0x27ca01acd651cda))) (q (q (w 0x18cc32840378642 0xffc6c682e280cf 0x286c3538a1e8163 0x31656480c48357) (w 0x298a0e2c75b0f89 0x2b4a0e4ca670d5a 0x304a0edcad70d5a 0x7de1298bb7166a)) (q (w 0x2ffa10dc5ad02fd 0x3b94574423f976e 0xa4e3d18b2a84bf 0xbf615781f710ad) (w 0x281a190c7b31475 0x46c65b434f8aee 0x10f61d38a7487ff 0x1ff42a584731df5))))) (q (q (q (q (w 0x7cc09f884f0cae 0x3c540c281810506 0x7dc41588571166 0x2a4c2e9807f04a6) (w 0x134e5438a911516 0x174c03f81f71281 0x14d61d38a7b14e6 0xb1c75a83210541)) (q (w 0xe9c53a8a790cae 0xc269853503e6 0x29441d38a528643 0x3264022859c8a6b) (w 0x2dec4534561891a 0x2b6403c814512f2 0x29341c0818502fe 0x9043284381960e))) (q (q (w 0x2c1c5bd89ed1a02 0x25e411a88a68b0b 0x16140a2817b00f2 0x29341c085d315b2) (w 0x7da2d6ca9d160e 0x25e22d7cb131b12 0x161432b81fb0aca 0x19822e1c1f3160e)) (q (w 0x11cc48084d90e5e 0x213c1b887fd10f2 0x2144141813f06a6 0x22cc78a8181055e) (w 0x1ddc129882b10ae 0x2b0c5918b130b5e 0x10b209fc6c900fe 0xa34171425784ae)))) (q (q (q (w 0x18e406081ee8507 0x11ce09785968183 0x1d743d9847d140d 0x17de29b86a08b8f) (w 0x19142778577161d 0x3262242c4850126 0x1242132c65f04ca 0xd4c1b746278a36)) (q (w 0x10942b88b408cc3 0x2cfc63888a30b52 0x52c1c180090f1e 0x1c2c09b80e28ccf) (w 0x1f141e287b3060a 0x4de51688df0f92 0x14e4193864303d9 0x1ddc6bf46438a76))) (q (q (w 0x1ce42b8825c8cd3 0x2430f84210b52 0x1e3c1c682750706 0x3ad4316425d86a2) (w 0x8940338657058e 0x39a2b8ca3f13a2 0x12f436484d50022 0xa4c34c84950a82)) (q (w 0x2bf432f86cd19b2 0x2b3a073c4c30f22 0x34044cf42939dca 0x195c75a899e897b) (w 0x25fc0408067058e 0x220453880818c82 0x26644c283c303ee 0x1e8c6d286a30daa))))))) (q (q (q (q (q (q (w 0xc4c989870706 0x14fc35045418f22 0x1d6c3d9863f0a8a 0x17546a346778ea6) (w 0x1a1e2a58cb08d0b 0x141c00e802108c1 0x166a246c48d0912 0x5c285802108ca)) (q (w 0x60a285c507003a 0x20c46f468f83e6 0x10240e88dc31672 0x8bc76087c5142a) (w 0x1642d346a78812 0x2cfc0a588a30cce 0x1ae66d28a568ccf 0x311c56b86bd15a1))) (q (q (w 0xf1446f8b388d7f 0x278c30281d11b86 0x7464df8409142e 0x321a302c8290305) (w 0xadc34b46cf8296 0xade3a9875b0d42 0x109621282711835 0x1f143e0835f1921)) (q (w 0x24b21afc1650732 0x36a36bc1170246 0x1ce40ee40bd817a 0x1bb623085948dc7) (w 0x16521b1c36305c5 0x3ad43ae86ef8922 0x62c3668657106e 0x1ae43d18ee50246)))) (q (q (q (w 0x1ed41b146b98f22 0x1f243e287090ebe 0x1bc67748b6086c7 0x2a6a2e6c5cd1b7d) (w 0x1f8c379c9a1077e 0x19046b985cf0b9a 0x16ac3928cb88b9b 0x1bd632d82530eee)) (q (w 0x228a380c5770b29 0x13d40bf471984ee 0x1c760a5835104ee 0x2434334810d0619) (w 0x22044418bb710b2 0x21d422f410d86a2 0xea44f9472582fe 0xf261b283c88753))) (q (q (w 0x1ce41b747278706 0x2edc59f85a916b2 0x3654397c82b1052 0x268c39dc1450206) (w 0x1cbe397817e8eb3 0x221238cc1510e31 0x1d8e0a88e311d12 0x1c7608182090e39)) (q (w 0x109c0a88c2f16c1 0x15a43a58d168f53 0x1ec60fb882a8f5b 0x30a2382c9150e09) (w 0x24e44988887167e 0x1e7a3e5c7810f3e 0x191a409c3751afa 0x1ec56c46478296))))) (q (q (q (q (w 0xb6c21c481592f2 0x4c724443985ae 0x1e8c33a8700902f 0x5fc3a18bb8904b) (w 0x4bc2cd472f8e5e 0x8400b801d08ca 0x20e6383848d0a0e 0x1f043228e490b29)) (q (w 0x21060868c22907b 0x2e643b1c4270ec5 0x19a2421c9d1135a 0x241442d88110062) (w 0x1aac12981b70332 0xc613b83510eee 0xf9c17481030e5d 0x25fc420897c836f))) (q (q (w 0x2e0433442e984ee 0x31c2420c1030412 0x2edc5a28b3f04ba 0x375212ec82b1052) (w 0xe740c24845916a 0x21361f88103073b 0x21463a987571079 0x9dc018872d0de9)) (q (w 0xe343a5843e8deb 0x1ec4327443f98e6 0x11a42aa89768f63 0x27e42cd81f30456) (w 0x1afc03f87b101f2 0xc458c8ee515ae 0x3b0476186fb0eba 0x2c4442089c70812)))) (q (q (q (w 0x2b5a2aac14b06a2 0x1c7440689c702a6 0x193a0a9c5550296 0x9760a5861f04ba) (w 0x1c7c38ec7b31ae1 0x12411c8ec30e0e 0x97408183e5138e 0x1b3434a865f15ae)) (q (w 0x15540a98b191dca 0x2c7c30f87870de6 0x1265258a9b1452 0x2a020a9c8451059) (w 0x1f8c54d8049074e 0x19046b98e110b9a 0x1f8c1de8a9a8093 0x19046b98c8b0092))) (q (q (w 0x1d3c21f40499c22 0x38b40244095812a 0x976010812e8093 0x20c44088f150645) (w 0x5c12e43239272 0x10fe3ae859484bb 0xdaa2aac62f0e75 0x2c842cd45cd9d9a)) (q (w 0x109c3e546958d02 0x2b5a39dc1510c5e 0x2e8c18447cb8c9e 0xc265d5875d080a) (w 0xe02422c5d51091 0x18bc0fa84270292 0xe1c1378d268703 0x1ce43d6438782a2)))))) (q (q (q (q (q (w 0x17543c085548e73 0x38c40f38db08aab 0x305449c88870296 0x117a0f3c7810baa) (w 0x17444c847ad8206 0x18bc3d445d18baa 0x21263b189c88f53 0x1bba432c1450e5d)) (q (w 0x126c2b946ef8c8a 0x544600840a8ae7 0x2560a5809490cf 0x124435cbdb160d) (w 0x9dc24d809490df 0x141c00e86ec9117 0x1d7409181171d6a 0x20dc52b8657062a))) (q (q (w 0x1c7451d43158466 0x40c10989c68ddb 0x20de58881f701f2 0x10145d587ab087d) (w 0x24cc376883714ce 0x2c444d087690f3e 0x1f7434587811496 0x22362cf886f062a)) (q (w 0xc5444685d51a31 0x2f2446c86f0b3e 0x2f62828085810a 0x10b42b38117068a) (w 0x19142cb832507fa 0x1f147618cdb1cfe 0x35c43d985770e02 0x8cc32b8eb51452)))) (q (q (q (w 0x3052449c2c90fba 0xc1c081876d0646 0x10b44e38a67006a 0x3b0c5d58e7f07ce) (w 0x1e043d985770f8a 0x28a458f8abf1496 0x1d7434a43238baa 0x1f0420384050eb6)) (q (w 0x123438386958f92 0x1f744d083231ae2 0x21bc164888d1126 0x1f2c13689ea8647) (w 0xe6c07c8a81108a 0x299c0958309138e 0x24cc4188b35106e 0x1da42ea879f1272))) (q (q (w 0x1e045258b111342 0xb243ee82cd0d16 0x6ba184c32310de 0x31c0f781ed01e2) (w 0x27ac1128639078a 0x10b44e38a670aaa 0x101c204840507fa 0x1556514850307ce)) (q (w 0x6040f9813901bd 0x1a9c4e340df830a 0x20c06f80f90206 0x24e441884f71502) (w 0x28a43c08a67182a 0x1d7c3e487090baa 0x39fc56b807f006a 0x268452587c50eba))))) (q (q (q (q (w 0x9dc68e809481bf 0x3b1c6e940958b3e 0x1a823e5c7c50eba 0xa3e38f828f0972) (w 0xa3c58c80950a1d 0x1f2c096811d0a02 0x39fc171803501be 0x1c243a9875d0f6a)) (q (w 0x15543e487c5038a 0x292c51489a10baa 0xb243ee82cd0f02 0x37e43783230612) (w 0xc264e387ad14cd 0xc520edcbeb03b5 0x102418443239126 0x894287c5a307ce))) (q (q (w 0x104c3ee873b13d6 0x24e444388111c62 0x1e041b2876d182a 0x167c1918d190baa) (w 0x1f423d6c86f01be 0xd6c06f87ad0fba 0x89431f47ad81be 0x3ad468084ff0c9a)) (q (w 0x1eb455e87dd0dda 0x1eb643783190b3e 0x89471884130a1d 0x24e44f588871022) (w 0x1db460a835b0e76 0x17543c087dd14ce 0xc642cf83231a32 0x143e43780df075e)))) (q (q (q (w 0x229c2d384c915ad 0x38c423c89770f9a 0x2cfc41781f3040a 0x21cc43d8725168a) (w 0x10244e383090206 0x1f7453385d507ce 0x34640a583af0a1e 0x21bc06f859f0646)) (q (w 0x1f14383871c8613 0xc240a643238f92 0x37c3d687dd0646 0x79c07c8a56829b) (w 0x1da41d78a6706b6 0xd0c3ee85551622 0xc6427d8a3b0f6a 0x53416680df1a32))) (q (q (w 0xf142d141e790de 0x1c2439d89eb044a 0x299c3e4876d06b6 0x79c1d787dd0aaa) (w 0x37c68c85d50632 0x79e437814d059a 0x156c34b85450c99 0x31455e8309895a)) (q (w 0xa1c34c40c58d46 0x39fc17181db0e3e 0x1d743da80c50e12 0x1f243e281c50ea6) (w 0x79c35187dd0aaa 0x53416683191a32 0x31616480df10de 0x15ca06fc0e9025d))))))))) (q (q (q (q (q (q (q (q (w 0x222a0a6cad90d0a 0x79e3c78ad90d0a 0xc8e73f8e8b069d 0x13bc24285791269) (w 0x1aec5268ad908fa 0x1545898d890a3e 0xd3e3518b2b1476 0x25e218ac2cd0629)) (q (w 0xab403c82c7046a 0x19dc3e9826f0e52 0x221c58d8859129e 0x29341c382c51106) (w 0x268c0a58b130f0e 0x2cac3f28a9d062a 0x1e943ad87530b3e 0x109c29f85450c2e))) (q (q (w 0x1ecc503863913da 0xd6e062886f1476 0x2c6a1c3c70d0f91 0x253c3e98713056e) (w 0xebc5348e31110e 0x14fc4f6842706b6 0x1e1c30b86390a8a 0x1f9454e83151346)) (q (w 0x281c3d2859f1656 0x3144378a3b0f66 0x194c29d869686b7 0xe045628b7b0972) (w 0x374c07c812d023a 0x27243e4870d05fe 0x2c6c27b812b080a 0x2a7452686e903ce)))) (q (q (q (w 0x3a2c342875b0ea6 0x268c51d87b3140e 0x5345d989108703 0x52c32d87131dba) (w 0x14dc15b447995b2 0x2dea15bc6530a76 0xadc242c22f1092 0xebc53484791636)) (q (w 0xd6c74586850702 0x12451d87b3140e 0x2a7418a89a31626 0x167c4378b2b0fca) (w 0x105c34c42b7818a 0xb8c1e2831708aa 0x7143a987b50e16 0x10145d58b1b0f92))) (q (q (w 0x28b437484f703ce 0x13ec2cf83151346 0x6021adca4d044a 0x21ec333882f00ee) (w 0x2724081836f10e6 0xd440a583e70812 0x168c38583c48703 0x1ddc23c83810f92)) (q (w 0xd6c14d83af14d2 0x8942c28ad90d0a 0x12430b863f03a6 0xc544d18b13145a) (w 0x21bc59587e5153a 0x13fc27d80c50b3e 0x7d430241d3856e 0x18bc21389c918e2))))) (q (q (q (q (w 0x13dc03f89ed0256 0x52c56c868506b6 0x29342cf83151346 0x105e2af864c86b7) (w 0x1f340818cb51c61 0xf9c20483811392 0x1214329438186a2 0x11e41c087c90a3a)) (q (w 0x2b6458980490eee 0x167c18a89a30d0a 0x74c20b835b0536 0x2cac3f28a9d056e) (w 0xd6c0dc886f018a 0x2a7415b81d3082e 0x3144378b2b0fca 0xabc3988dd48373))) (q (q (w 0x2444487885b116e 0x74e03f8edd0936 0x3e408186a71391 0x28b412981d3027e) (w 0x2b640dc8a831626 0x2a7418a89a30d0a 0x21bc2cf8b2b0fca 0x29a209fc0c5149a)) (q (w 0x2a7409f82b78736 0x6e45418b2b0fca 0x1f9454e83a3018a 0x3140dc8a831656) (w 0xd6e2d782b6827f 0x2a7452685ad1056 0x170c52b80f90746 0xc544d18049027e)))) (q (q (q (w 0x21bc59587e5153a 0x3140dc8a830b3e 0xd040428460827f 0x19142168325022e) (w 0x1f1466d8ec30b2e 0x281c3d985770e02 0xb3432b8eb50ace 0x13dc042ca2d0466)) (q (w 0x21bc59587e5153a 0x3b8433f41b9818a 0x11a432c873110aa 0x2d0c0a68ba111b2) (w 0x185c12089ed028a 0x1c4c526807f0d0a 0x159a0a6cad90936 0x129c29e842d017e))) (q (q (w 0x152c5d0813903de 0x2dec4f686530862 0x2b6454e8b2b145a 0x2e843438b36862b) (w 0x53418a862f028a 0x124341849b0dce 0x268c03f8685027e 0x2cac3f28a9d010a)) (q (w 0x3145268ad910de 0x1ed41418676829b 0xc563e487c50e12 0xf9c20487591391) (w 0x185c12089ed062a 0xc563c38a2d0b3e 0x281c146871f18f1 0x1ed43d982e30106)))))) (q (q (q (q (q (w 0x1f243e287090ebe 0x1d6441483e7167e 0x197c4d18a2d107e 0xa3c503428d8c5e) (w 0x46c09487b3158a 0x28b476186a70472 0x17da192c7990cbe 0xe5c2b3834b0636)) (q (w 0xd8c46f84550e12 0x10c43cc865f0f92 0x13cc1c987668637 0x7b40f780f501e2) (w 0xc6c21683fd0186 0x2dec4f686530862 0xc5419289c9051a 0x53458d865f0f32))) (q (q (w 0x167c53481b91506 0x4fc3c38a2d0092 0x2a7404289a30d0a 0x3144378b2b0fca) (w 0x79c0a68a828187 0x281c171828f1636 0x1ecc0968ac50e12 0x1f240e287530f6a)) (q (w 0x10145d587cb023a 0x268c09f8a2d0186 0x2cac3f28a9d010a 0x30e0628a4d10de) (w 0x30c38384890d29 0x31459587e5153a 0x1c8449040c3827e 0x4dc2ae842d0892)))) (q (q (q (w 0x1a403d8979068e 0x904329854b1742 0x1ea41378b7b13da 0x1a0c389849b0c56) (w 0xd4454e8b2b145a 0xc5c20140f58296 0x8bc2048ec30472 0x1d8c3d489c9092a)) (q (w 0x36a09bc65f145a 0x69405f8ac5010e 0x159c3d985770bfa 0x14ec1934087940e) (w 0x2bc043c087018e 0x10b4204844f050e 0x9041e286530b46 0x78409b8b7b13da))) (q (q (w 0x2c6c32f86d104ca 0x1a1456c8a2d01ea 0xebc53480851346 0xaf433d40bf953a) (w 0x12243e08d690eb6 0x376c54180bf0e0e 0x1f9443780490186 0x2fe09f80c51656)) (q (w 0x14fc1668e1f025d 0x1c1c1918a070a72 0x15e43e08ec31756 0x39fc24187010eba) (w 0x21bc09f80bf18ea 0x31459587e5153a 0x9040438652817f 0x122433d4087815e))))) (q (q (q (q (w 0x113c14380870e0e 0xf142d1842d0812 0x2a0c09b8b7b13da 0x9941d18a6907ca) (w 0x2c4c34283af0cbe 0x1aec4d18a4d1636 0x2b6404286c90d5e 0x1a8c54e8b2b145a)) (q (w 0x1d6c18485c6810b 0xd3c3e040878ea6 0x2c4c3528b1b010e 0x4ba043c6a31656) (w 0x2eac2b08a07059a 0x1d842bc85771d86 0x31d473f814f0eba 0x2fc3518085010e))) (q (q (w 0x31459587e5153a 0x73a042c04910de 0x10c4fe80879bce 0x26fc24884090026) (w 0x1d7407c81030b36 0x10e51d87b30f6a 0x74c02187b10641 0x290c1d98a5f04a6)) (q (w 0x174c582843b15fa 0x2b3c04283bf132e 0x10e04283bd0092 0x102476187ab1429) (w 0x1ec407c8103137e 0x297c1df89970ba6 0x2bf40428a430766 0x10c04283bd0092)))) (q (q (q (w 0x29e2021c049159e 0x21402180bf874e 0x35cc54840438092 0x10e02480430187) (w 0x265a062cc930c9d 0x39c57f40db877e 0x22d41c6826f04ee 0x167c414882d168a)) (q (w 0xd443c78a430f3a 0x12545e840e794be 0x74431787a9101a 0x8e418b875d0b36) (w 0x26fc2048ec11d86 0x60c07c810303e6 0x285c0a580e70c9e 0x290c03f85d30cc6))) (q (q (w 0x10c06d80bf14be 0xecc0248085159e 0xef40248a91010a 0x35cc02480851522) (w 0x297c37a8b048087 0xeb41dc8a4314f2 0x3b044df40db8782 0xc41c686fb021a)) (q (w 0x1e2c0a5835104ee 0x2bfc52183b314be 0xef41d38a791dca 0x1e2c06d89970186) (w 0x10c57e8ee515fe 0x64206dc049010a 0x2edc3e2859707ce 0xd4420580e79102))))))) (q (q (q (q (q (q (w 0x2a4207ac14b0eee 0x9ac6b9810d877a 0x3b24022870906fe 0x1d5c5be81378cf6) (w 0x120c36c87a30eaa 0x214024804301b6 0x290c3648b048087 0x2140248d73021a)) (q (w 0x3d454840db8086 0xedc1de899714be 0x1e743558a4317d2 0x1e5453c87570ea6) (w 0x300a07ac6a30f46 0x3d457e8483026e 0x1e8c57f87550eae 0x1a8c06d8acf0526))) (q (q (w 0x10e04280490086 0x1502003c00706b9 0x3e435c898b0766 0x167c00386e514ae) (w 0x1bba003c8510f46 0x114432b40db8eba 0x4363e2805501eb 0x165475a80f50f55)) (q (w 0x4de086875d0dde 0x295c34180f909a5 0x294c1e183830dca 0x1e8c0248137146e) (w 0x10c003817110a2 0x392421f4007810a 0x4b409fc7c90f8a 0x64652b814d86fa)))) (q (q (q (w 0x1ae46a44007800e 0x21443d1859f0dca 0x6e600380850086 0x7464b1897319d5) (w 0x74e69a89cd055d 0x193432b82230c7d 0x1bbc3d984fb1d6a 0xe46f941e7907a)) (q (w 0x377c09783490022 0x13ec32b8223045a 0x28ec02a83030a46 0x1d742bc87c50f82) (w 0x74a01cca5703ce 0x2f9412981f710ae 0x3e401c8a8902e2 0x167c0dc817114ae))) (q (q (w 0x644003843b0086 0xe63f28a92800f 0x10c0038b11026e 0x15475a80da800f) (w 0x174c24d821a81b7 0x262c5118a8b152a 0x86c3f28d0e8323 0x34cc0a58be30ba6)) (q (w 0x185c0f981911a92 0x3e406d864d0cae 0xef41e086d514ae 0x1e8c003829b0756) (w 0x10c3ce859f10a2 0x28042cb4007810a 0x109c1c880d28323 0x18cc4eb871302a2))))) (q (q (q (q (w 0x2a5454c82770936 0x2a6c51b8a6d1516 0x1b8c43341b98c2e 0x106c58c89eb0936) (w 0x1f9448e41d38fca 0xf9c246863303a6 0x34cc5f187c50522 0xc3d187530eaa)) (q (w 0xeb46a8812301f2 0x194430b82c71b4a 0x10c04281910316 0x1ecc41287c083a7) (w 0x79c3f28d7083cf 0x3ad40dc81d30f42 0x62c3288657058e 0x6446d283ad077e))) (q (q (w 0x6e60428043000e 0x28cc51a85d31085 0x7720e9ca3d130a 0x9dc0a8842706ea) (w 0x26244cd80810e26 0x1f141f383a71342 0x252040c7a30ea6 0x25656b8b190ba6)) (q (w 0x1c4c1c6837501cd 0x1d8a073c35104ee 0x2b4c4e189e70ba6 0x1d5c3a9809501ce) (w 0x174c0fa81b6812b 0x2540458a7313aa 0xe9c6a880810d9e 0x114432886171d86)))) (q (q (q (w 0x2063d187530f8a 0x261c531814b1dd5 0x74c040853514b2 0xb1c01086170c66) (w 0x1144383812f0ca2 0x1f143e08ec30ac2 0x1e743d187530eaa 0xe9c0c880f91b4a)) (q (w 0x1ecc6b187008103 0x1f1433a843e8117 0x3ad412e40958f92 0x10242288657058e) (w 0x644040808b012a 0x123441c8eac8103 0x7cc43289d681cf 0x54630b82c70c72))) (q (q (w 0x2a642ca875d07e9 0x152c0a941b7891a 0x5440f9864d030a 0x2541f381b7058e) (w 0x1fc24d87a30116 0x294c54a87950ba6 0xf0c4c58a371516 0x64407c8da50102)) (q (w 0x54628384648103 0x3c3c3ae83f5003a 0x1234073859507fe 0x54e3f289ea81cf) (w 0x5142d3872f154d 0x6144148b3f02a6 0x2f8c5f285d300fe 0x6de30b86391a92)))))) (q (q (q (q (q (w 0x22d46ea849b08b5 0x174c03f8185105a 0x152c6a48be317ca 0xb1c0f981b70c9a) (w 0x22c04a83e701ce 0x10ec1e187950f46 0x3e46d281b90102 0x21402180070322)) (q (w 0x1f1404a84ec8103 0x133c0f980b2836f 0x236441488b102fe 0x288c2e9849b0e26) (w 0x2a6c4c58a8b152a 0x10640a484008373 0x18e4319848c8293 0x52630b814902a6))) (q (q (w 0xa6416180d90699 0x4bc49f801900d2 0x7cc0e3854b1bbe 0x174c0a486510c9a) (w 0x35246998be30296 0x165423486790372 0x1d5c3e0856107ca 0xef43d187530eaa)) (q (w 0xa6c36d83ab0782 0x3e40db837d0102 0x1e740038da50322 0x2b4a003c0850086) (w 0x2062228ad70d62 0x292c51e86af148d 0x1abc54a40d98102 0x8da0c8ca9b1516)))) (q (q (q (w 0x39c2ae853d03e2 0x96c07580e917b2 0x194432681c7025e 0x34cc5f185d30292) (w 0xf041de81911a92 0x38ec2ca80f901b2 0x1f142b083e50b2e 0x1d543ab879510a2)) (q (w 0x1a8c5fa87a30ea6 0x1e0428043000e 0x1d4c3ab847d1475 0x28ec270843e8293) (w 0x266a0c8cd010cae 0x261c4c2898905d2 0x251c3e941b99332 0x196c38984270cda))) (q (q (w 0x291c51a85710eee 0x74e5228a4b1466 0x77644180791bc5 0xc41c6896f1a06) (w 0xb120f3c27706a2 0x299c4e981f1884e 0x3a6a0f3c1e714c2 0x90619d821b80f2)) (q (w 0x257c12dc1f704a6 0x29ec5408a5104bb 0x7dc129821a84cb 0x2c2c53189711a86) (w 0x75c0e9826503ce 0x138432686170372 0x1f242ca86fb08d2 0x8d46a8875d0f4a))))) (q (q (q (q (w 0x434228822f044a 0x3b9400183a70766 0x1e8c0c8818b01f2 0x387a0dcc14914ae) (w 0x13ec09780110982 0x1f1451d8361038e 0x10dc1af41d38dee 0x377c1c341d7852a)) (q (w 0x8413681d705ae 0x295c097801901d2 0x2a6c12d896083af 0x7420f3ca9314a6) (w 0x37741a9835500f2 0x215c4b28cb902f6 0x196c3bb82531056 0xe54544845b03ee))) (q (q (w 0x79c0a98d35028a 0x1f2437d870d05ca 0x75c0e3822d0432 0x11f42ca864508d2) (w 0x74c3ae87b50f66 0x7cc07c859f0c96 0x3b940898be70786 0x6440c580490372)) (q (w 0x10c0a48a570f46 0x79a0a2c085000e 0x193437685650fca 0x44c0a28e8b082e) (w 0x6440c580f917ce 0x6e40a48a570f46 0x1240428043000e 0x151c06e8236828b)))) (q (q (q (w 0x1934230801d04da 0x138c16c82f9060a 0x11f42ca870d09c2 0x1f243e2875d0f66) (w 0x4ac08e837d025a 0x62c02481b9028a 0x52452b87a30322 0x1a8c0428043000e)) (q (w 0x1c04281490f46 0x1b7c0a487a28087 0x10e00380850086 0x10c73f87570c49) (w 0x264a003c085000e 0x389c56f4043877e 0x2b9a024c003000e 0x47657480858fba))) (q (q (w 0x1bc20a2c0070006 0x1e3c445414986a2 0x8bc11041538ba6 0x5244dd83e70f62) (w 0x28fc36184270ec6 0x174c001800715c2 0x40c51589ba8293 0x2b8436187b101f2)) (q (w 0x8942e98003000e 0xc51f814913be 0xecc52d4149800e 0xc1df89930292) (w 0x1f945734149800e 0x5240dcca8d0323 0x1c00181451596 0x1c0a2843d0092)))))))) (q (q (q (q (q (w 0x1c00181b90006 0x5263f28a8c8093 0x1c0e8cae7077a 0x1260a280490006) (w 0x10a0e9c6b702a5 0x51457386c902a6 0x1c0018a3f1596 0x10c6d28ae28087)) (q (w 0x1c0018049028a 0x5140038003087a 0x10e00180070372 0x12600380030109) (w 0x74602481d115d1 0x10e00380030086 0x39642d827701c9 0x2ba20ebc6bd0de9))) (q (q (w 0x1bd452d41e78fba 0x5147728ae30766 0x2b8435e80430f1e 0x1c0018a3f15ce) (w 0x29d41d381e6828b 0xc573814503cf 0x2edc20f4145800e 0xdd4081838d1102)) (q (w 0x52c68d89bb06a2 0x1ac44c98ec314b6 0xefc3a983b304ee 0x2ba412f862515c6) (w 0x28fc021878f0092 0x514003800315ce 0x1c0018ae703ce 0x10e00180070372)))) (q (q (q (w 0x10c003800303a1 0x94c6db80e4800f 0x1266e6870c8087 0x1f12072cae511a1) (w 0x9dc4094145887e 0x52c74f41b98e26 0x41c07e880683a3 0x86e063832683cf)) (q (w 0x19ea132c6dd1805 0x271a136c51d0a36 0x1192146c9b90d8a 0x152451b428f802e) (w 0xa5641b8a668527 0x9aa14cc1230d25 0x11a46b440418082 0xb160818db0857b))) (q (q (w 0x3a6a16bc33b1e55 0x1d3c2d242e580fa 0x94c361846f12ca 0xbe62ba85b685d3) (w 0xe9c54b87e5163d 0x1e7a165c2cb1646 0x11443e443099b8e 0x3060b480c0862b)) (q (w 0x1632165c2cb14fd 0x9c4780431b980e 0x167414c85948643 0x28628c80a08533) (w 0x18441b788770f79 0xc8e1fc8773021e 0x5ba192c7891dbd 0x15ac41788d5119e))))) (q (q (q (q (w 0x80c6ab416f8b8a 0x19ca101c771021e 0x70c0d443418d7a 0x3c60ef80f107be) (w 0x121c56243498f8a 0xd2e5cf84dd00aa 0xd3627f85030acd 0x1ecc1a68e7f00a9)) (q (w 0x336c1a58410869b 0x17cc2dc87550f8a 0x2d441a481a5034e 0x89410c87b309fe) (w 0xd321a5c64d0ca2 0xd3e574834d8aee 0xc57c834b0acd 0x193427f8503069e))) (q (q (w 0x2bda1a5c6510446 0x1e4c1a7ca8f0fca 0x159c1aec0550c4a 0x1c3d984ff0a06) (w 0x88c112864d0696 0x1fcc57b434b8ca2 0x90c134850486bf 0x136c26e85f316fa)) (q (w 0x2a3a134cb9f0b72 0x154134836186be 0x694326834b000e 0x8640d3841103be) (w 0x1f041818651044a 0x140c2b387b30f8a 0x1934328822309fe 0x6945a88360834b)))) (q (q (q (w 0x1944112834b000e 0x1ecc27f8a3a834b 0x70c5a8835e834f 0x8dc00187b30f8a) (w 0x194421d864d0aca 0xb840d441df834a 0x19fc1bd841084d3 0x1f1402a8cdb07be)) (q (w 0x16e43aa84db09ba 0x15ec5a883490b76 0x8a432687b309fe 0x77c1af83038ca2) (w 0x2f320efc0030876 0x194432083770606 0xd7e0a18db08697 0xc1b1c7dd15ed))) (w 0x5fc0a18b3086f7 0x24cc68c85df182a 0xdac43d8bb7105e 0x6ff))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,92367097765991),(3,2072663),(4,1491011),(5,1026930677478531177),(6,1139510222064353317),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(24,3984960646211910934569),(25,10957829906074121445417),(26,109962438058089),(27,92369916469353),(28,125357211394148),(29,11363757332347545362452),(30,1044949476249747589),(32,810742502202318989),(33,71951727255945049576276603850111492137),(35,7342691439533838475398),(36,8744783623816507539616),(38,9150287705672744869909),(42,139104999997649),(46,1121496369619075126),(47,8301976199304294498320),(51,123709756276895),(56,812120101089538250969568321543),(64,126457259827241),(65,869299743725289634),(66,14228070484),(67,4422043195277604745055464609431692),(69,1139538814199095509),(71,923348437818286213),(74,1139538814199046332),(75,307041169819187842248950194204),(78,900812294652559497),(79,954862087519273109),(80,9887945740058032709636),(82,9187527987482803634230),(83,309521886043736398337828888605),(84,93091568025196665124528169),(88,1139510223205400738),(89,15100805201),(90,389300641935232441916208542080267184160785),(91,1121518367436087431),(94,36391186522030295863961056291794813060),(95,1121519465470361654),(96,557138005079033241083753783441),(97,15033958496),(98,157905641524019472509724351905037805625364),(104,626465669667422616287645532304),(105,108202919607636518030991401),(108,126457260343401),(109,1139536064346202312),(111,6641530511650326749316),(112,15089819494548301324294),(114,1139514613868953628),(115,76473007681312884855832728),(120,103914654621847),(121,100067639189659),(122,123709018349757),(125,8302016732800856170608),(134,1139548159980871873),(137,12886147096),(138,123709018054809),(142,16644735060),(144,707149264137011284),(146,1031441426146566297),(149,139102516584605),(153,292184982837829966172917243945),(155,9335079445721427542209),(159,9335079439123485261956),(160,8052809885671217246535492279984153),(162,139102516707516),(164,116561118371924),(166,9335079439123485204629),(167,1139538264443166921),(168,65894242622850078675615876),(169,31435871731112846156963865),(170,689133764974657566),(172,13423345736),(173,8560320698774741164228),(175,51509734935509093791522631834990166022),(178,1130507972356915350),(183,583944150102290214421471279212986682753044),(190,141574247927619700844751997859378682314760),(195,3579051193653321211912),(198,1117018059967373353),(200,14227767361),(204,107598678076772488547999780),(205,76472970819338938503897236),(207,76472970819332340091953300),(208,8621046651157975999391358970568708),(210,1139534415682822303),(211,16980410587),(213,1035953269560516713),(219,1139547610292068540),(220,2454463750047115261842243193217046),(224,837758051981418645),(226,16980402364),(228,1035926878462746676),(232,693273021577825671729526317081),(233,3800421132487614603289),(234,11363577191111229612061),(235,35667481106718509660282921),(236,118211795460249),(237,126457259958377),(238,93997819614000074572636177),(239,626465670147096509544508596289),(240,9335097462319832473769),(242,10469515292),(243,15089733919008555704326),(244,68010268423848631332905102),(248,34155954888286260038983702),(251,126039851215756278637076500),(256,96716463925156081685487633),(257,309511609325692411255598759965),(262,15436611686),(264,981897982156111924),(265,9335079445720085012628),(266,1121501870599700534),(269,71938724074897649618436255),(272,9335079425376905306133),(275,1008889885388103765),(284,1139536611484385437),(285,1032478869355378396349382189109),(286,7870337527507329603326250598998020),(287,126034501659974902867107860),(288,125732454672478996179132433),(299,230496074347453553538259678404827256250228228980113414),(301,5131729435608548904197351566114833),(302,344395998181840620671560496828869754691604),(303,1040448075644993620),(305,684608721716158485),(306,8449626716386238996644),(307,89464680084053315413131272),(308,734173611150237842),(309,810742502202318980),(310,1044961022799651021),(319,59488916131983744046680402108340305943),(320,10847144907794660253702),(321,8523233532201361793186),(324,8560329705974398263431),(326,900805695502098460),(327,65894242622850079749456006),(328,626467786025566774630070681732),(329,8301791526421677801502),(330,69291141294487130860468851881210617881),(331,1035927981128999046),(332,70126147105808735958007961),(335,136899466231862),(336,981897982156128310),(337,8301967182756507279510),(338,1013431975909269663),(339,9298172442926567202940),(344,864771401797632113),(347,1116998822741868596),(348,9150598490336890331256),(349,10604191774),(350,1139540463466086469),(354,20106967047813607907163977044795269142),(355,15101190304),(356,1572985),(357,876598),(358,123708951240857),(360,123709957873821),(361,93091014645392451370721300),(362,307041168638452088749129244700),(363,89464680084040120937947153),(369,102266259734690),(370,125732122491477929585049617),(372,250093509865237177021342490644),(375,307042983687519092713074475045),(376,14610330271413866733609),(380,1108007568553976006),(381,851279296895164548),(382,5131707151779376492692357985239048),(385,626465670147096517246459576473),(388,2454463750953809558968432324673544),(389,12214804534),(390,7261835529744121302002566739337220),(392,11400484168065083408392),(393,108203214796074095909396553),(394,139104060186785),(395,869298093920936096),(396,1335417),(397,6896781871368011104488712401494036),(398,812119194395110487953636663321),(400,2150098843603716459575852614696964),(401,37783433354946639397535773),(402,1396146124611641369),(405,31133566480215799031472148),(406,1035947774888738918),(407,119688268305299409180672066),(409,8412526031313100775445),(416,881448370989410184922258546724),(417,869296994543542434),(418,869296994543485073),(420,1139548155484004503),(421,626465670147096509546656088128),(422,1139531116543877264),(423,14362869846),(427,725166958697775132),(429,69291141344005639126262289046589218836),(430,76473782584173369746784342),(431,20106967047813607907172984244184227860),(432,117660630065238),(433,14362288214),(435,8301940162809351798814),(436,1116958685332578345),(437,1387141674136010772),(441,1121518367436087446),(442,35365138975855109248172054),(443,123709957873817),(445,139102583201877),(447,2564833448651926488132993534226958828087533588),(450,9334921800490532733085),(455,1121513960731312182),(458,15301640257),(462,217895582757038166813528195080),(463,13134545706772720951337),(468,106113811152920),(474,2109588495873503591855074194915345),(482,869299742987010207),(484,1116992774421545013),(485,762647537465779509494903382036),(487,1108003719927357575),(490,5132024103121443089838128984555683),(492,1270082716897075218),(493,13134590742770001485897),(494,13872496536165005320245),(496,75264118773201901591314632),(503,1013431975439179921),(505,16979435581),(506,139105000005837),(509,9298203974172413624516),(511,14295474323),(517,1396151622304178198),(522,76473265998789105920868520),(523,123709957972169),(530,11437512780696078639145),(532,1121495273529933876),(534,1139516821281816738),(540,105015575683230),(544,84628054292730935486103572),(555,1013431975841890449),(556,292180448775620523464566497305),(557,15435874369),(558,32039670540121858879045636),(559,11363739317949035880468),(560,887298196832829572),(561,896305396087570564),(562,950348591616016516),(563,124804368744580),(566,11363649242107861958661),(569,64383048337723666600181892),(573,11953940561512800755716),(574,117112082899145),(576,105565330874422),(582,1031444175731146949),(583,11363577188362718978073),(584,1026932878649892996),(585,71637415128354257066598598),(592,70126220933327874010955926),(593,113643491687314119574593577),(594,12027664488512367419398),(595,626455997559808350312398586006),(596,12027736550504854511622),(601,1117018059967373385),(603,130307430326444),(606,68010121061591063337304088),(607,1035941177416278150),(611,11437445230550093045801),(614,107598235323386772274356229),(616,125908511531209),(623,12618009843414642122777),(628,102763306808175503287689289),(629,76471679389618445088997536),(630,16846364904),(634,10367601624420723245078),(636,15053020595190753755202),(638,923326993851793540),(640,932334193106534532),(642,986377388634980484),(643,119860593524899),(645,68916815457829984342179988),(646,257522056942897136030431387656),(649,299617156656046268773577433113),(651,881448370657337264750505599044),(661,1067476821644779680),(662,108203214755541699263078479),(663,65894390187793823386845316),(664,32702415028987521927355516847590045967915260461060),(665,11363433064927097757716),(681,123709957595293),(702,122060220588179),(707,1139548157497426082),(709,12544200349672429617172),(713,762617007808613081687085219860),(716,13872496534515737878569),(720,93091567993669817861308421),(725,292187098531873319065309487142),(732,122060220711062),(735,1013428127551529110),(741,84628054328779523714351121),(742,1607818055877165076),(744,900803496478711895),(747,9187491976835109216406),(756,123709957873823),(757,15033172033),(759,1013429776953188487),(760,968391031162069127),(761,1108007568822427798),(764,103367511432038389324652566),(767,136902150111284),(771,68009715161149554038136982),(777,232759326963785807757710770198),(778,1013429776952729733),(780,8523332621290513662121),(781,262472608284849956897687650308),(782,849259511784278145045908594756),(785,3467926510924654703377433573605556692495548436),(786,136905708314825),(787,1026935627428962436),(788,56494340006368608151984496294695583748),(790,981897982156013608),(801,284510456374389121731173684360022534103182),(802,14295908485),(803,693275741697957409080779939857),(807,693273021577906737622934560788),(814,13208377720165559099433),(816,11363716799951167463444),(818,102762421305909871135760404),(820,11363649242107862130708),(823,626465669999464003016945041462),(824,107598678058758090038738980),(834,1117002664724062233),(837,125355600846953),(839,10330901809197545078792),(841,70126147096801536703266948),(845,1612350795918647366),(847,14295670931),(863,125357748199465),(871,819741999438700567),(875,8265100695865148883040),(887,1026937827123364040),(889,136896714375192),(891,15436906723),(892,2150098843603716468584700197396484),(895,881448370989392170525762625604),(896,14698586308),(898,14610379814311725465644),(902,130307430383788),(903,138554371571884),(906,1396180210076278806),(908,1022569605757963434224976732191),(912,16040902862),(913,16040706222),(915,1116985076765614133),(917,881448370989392170525762658372),(922,99135754568056224505602065),(924,107602256925267323051991076),(936,1031441426146336915),(951,93091900318791571029073940),(959,9187514494832574906515),(979,14430150677),(981,139101979844796),(983,8264952076524132671509),(987,138555311210682),(989,881451091183166767883663155268),(993,103366404595866019574505497),(999,1035920281392980070),(1013,15906668685),(1018,15348236069760230293592),(1019,999917328266616967),(1020,1751936540138848260),(1021,1135044007576961088),(1022,1769950938648330244),(1023,1787965337157812228),(1024,139104999809221),(1025,126033542186047456325828627),(1026,1823994134176776196),(1027,1842008532686258180),(1028,107598678076773038304157764),(1029,1032474637598514425730978979908),(1031,3514653),(1032,3547445),(1034,9150485859658302169097),(1035,1067478469435760787),(1038,810733705034899477),(1040,3547409),(1041,1751958533056086060),(1043,16711868521),(1047,3514649),(1048,3547417),(1053,3514655),(1056,2048763556934763688188181169250326),(1059,89464347903039054343864345),(1061,1013398437112578076),(1062,217897093914312685100265054216),(1068,3481897),(1069,3547433),(1070,2515281263158786803703400460992540),(1071,981897982155915292),(1072,1783483730447679532),(1073,14499618272979467206722),(1076,277330607695589446404865884176),(1077,16644833376),(1078,3350833),(1080,6715317487940734992405),(1082,2531609),(1086,1026930671908069381),(1087,1391648022676807718),(1091,3547447),(1092,126033763704625420093005844),(1095,68010121061591063874240552),(1096,2150158272886700134584116373004294),(1099,80273342496875),(1101,160950945671151468505186172948),(1102,99135643833552435346219033),(1104,126035128849273411341033549),(1107,123708548317329),(1114,3481929),(1115,3514697),(1119,14610298737421724516418),(1121,130568490055422470280331314),(1123,2271892347914856037619194541916176),(1127,3514711),(1130,3514709),(1135,76471679389625041353441425),(1137,74962182511230070920511590),(1139,262470492295739760873408970758),(1140,756685010740740136),(1142,1026900988382969956),(1143,3514721),(1144,900800198816596040),(1146,954843394345042004),(1148,1134987379439861884),(1149,80273342496880),(1152,3481957),(1157,3137895),(1158,3481959),(1164,963850593599782998),(1165,17281749012675380203244990994883747848),(1167,3481969),(1170,124826092412252981700476978),(1171,819735405523927094),(1172,1035908187637710950),(1173,684627416702812184),(1174,1008886589873487968),(1175,810728206269186100),(1181,657604719426961424),(1182,117111478526085),(1183,2109588500407897874208609993408520),(1184,15348087403687419478024),(1188,7932955736241568268438),(1189,10201571352),(1192,684626311486185496),(1202,257522057164172478927826354196),(1210,981897982155816976),(1216,1108003719121903763),(1223,126034354072493372836585513),(1231,981897982155882520),(1237,136352327729265),(1242,16644571256),(1254,900803498021822473),(1261,711649014467035166),(1268,16913072200),(1272,126039851215756279643807785),(1274,16913268832),(1276,8744783615018199654548),(1277,419247152002633912475140212974032112369668),(1278,9335079425376905306260),(1282,138555109671032),(1283,1117012568181407864),(1286,299617156656059775173943246868),(1290,138003005079700),(1292,11437512783995016241190),(1296,2064505),(1299,1026940575633997924),(1301,9335079428125684375700),(1303,103366958002694580072947734),(1309,139104999997644),(1323,139103523479700),(1335,981901280825409620),(1348,12080128052),(1356,981897982156210240),(1360,8523395679379461947524),(1361,84628054328757533280468999),(1370,1013398437112971292),(1372,139104932765844),(1373,262470492037476332793527459884),(1374,125357748330601),(1378,1116972980930379896),(1402,981902380337037398),(1409,1008926177124515936),(1433,103367511432038939215175702),(1434,3416421),(1438,11363577188362450542617),(1440,252559716987521837668862312452),(1442,3383607),(1443,2547993),(1444,2393542229418190921537392270819348),(1446,3456759802112509794809503356636015011421011972),(1448,1139534415481462938),(1449,539803820480350808250998997125),(1450,138552827191382),(1453,16846069908),(1455,11437512784544503603222),(1458,3383679),(1459,84627943612266493228793864),(1460,93091568025196665124397081),(1461,981885336094474395),(1464,9297884160865784561694),(1465,262470492037476332793191841836),(1466,945855437818757204),(1469,9150310206077084893214),(1470,1112516666678870180),(1473,103669669072943054303297556),(1476,2548021),(1477,881448370657337257603008897060),(1478,3416405),(1479,8597047495454515265576),(1481,8707894651363880632489),(1483,1040449725517078678),(1484,65974992961560),(1485,136353804632183),(1487,1013428127148531847),(1490,11363739315200122454036),(1491,138555109081185),(1492,10201341976),(1493,139104999710901),(1494,3088693),(1496,139104999612573),(1498,1126035161941164083),(1499,3416373),(1501,2793781),(1504,6896306497859711949325325142630420),(1506,9076766473647195152519),(1508,217903139613466041255649902612),(1513,16980082797),(1514,3383655),(1515,138003609215111),(1517,15033376864),(1519,16643981377),(1520,102762974708232081482604564),(1521,13422362689),(1523,12886278184),(1528,703187724824897537175839735820),(1529,1040445326731427912),(1530,16712007911),(1532,136892821962776),(1533,138553498476640),(1534,2531625),(1537,8560320698775009566884),(1538,1026930674592751688),(1542,11363716799950899028004),(1543,1040455223679312073),(1546,13872496543862660726837),(1547,2793801),(1549,11437512784544503603238),(1550,8191210140077483212833),(1552,1139534414541717664),(1554,9335160511064878760114),(1557,8412616123095850721344),(1560,100067437764742),(1562,102762421323925919114084425),(1563,810733700538114069),(1565,8412616116498780954676),(1566,10330901843836389236756),(1567,8412616117598292582454),(1569,11363577185613537116185),(1573,11400484171913575432200),(1574,2924873),(1575,13422567496),(1576,11363577184513824161817),(1577,26599504225741491178561561),(1578,2695449),(1579,29319698135447938820988953),(1581,756683907134595081),(1584,93695551328666361425813529),(1585,26598766355970296392130568),(1586,2793753),(1587,16912449633),(1588,1396146123605008409),(1589,2810165),(1590,10957762314144546209800),(1593,217903744076384856869003640854),(1594,125908377215124),(1595,16913006689),(1597,15975263202941212065817),(1598,111229993457179255739383856),(1600,84628054247701536751951879),(1602,1044961022799618212),(1604,9334921792243591536797),(1605,12080390196),(1607,1572961),(1610,954868681702907988),(1611,14295908373),(1613,89464237222577360865640456),(1614,17281748995341499385620519706326933512),(1615,125908376780933),(1619,16711360609),(1620,109964048703560),(1621,1108007568553975958),(1623,113260906021007),(1629,16913465464),(1630,102762421323924269040902169),(1631,2292130184724220264900957787332628),(1632,89464347903039054343880729),(1633,89464679944432381115809817),(1635,12214837302),(1639,138555109081201),(1640,16644022392),(1641,900799095143538729),(1643,105565935476894),(1645,139104999801005),(1646,9076811512392852299974),(1647,1108009218089869510),(1648,33551491928950896100589612),(1649,118210789040275),(1650,74961592138865116760277112),(1653,2150190453584585897409895756611588),(1657,99437395434389155948429320),(1658,17281748995341499459303909360840900616),(1660,14647012062339038109700),(1662,886400735277397600362601693191),(1663,16912769137),(1664,123708817088672),(1666,1013428127618302111),(1667,123709756727456),(1668,14228103252),(1669,10604224542),(1670,14362320982),(1672,115456917310237957067358270),(1673,8412679160296561352741),(1676,10201538584),(1679,108203214796074646000910374),(1680,5030646720144626139966433471561894),(1681,812122821762932697843544236040),(1684,1013430327111630998),(1687,12885925952),(1689,12214345782),(1690,79169199677481),(1691,1572989),(1693,139104060145787),(1694,812120101642945084477399400456),(1695,227807566732794247322431291400),(1696,1134986279256465449),(1698,954842291477291049),(1700,10201079832),(1701,103367511432038389325045782),(1702,16912769145),(1703,12080586804),(1705,15100805215),(1708,9076870068535266418886),(1709,1117019159479066735),(1711,105556404936721),(1712,864770297587703849),(1715,1130533264211607716),(1716,1139540463466348708),(1717,9298185943824139460677),(1719,16712007895),(1720,119860593524848),(1721,1835073),(1724,16912449601),(1725,1130538760830238870),(1728,84931208287543697500405808),(1729,16913006716),(1730,136902150692888),(1732,1117018059497611305),(1737,886400735277397602011667947561),(1738,84628054238688839737745430),(1740,26599504225741491111436313),(1741,7261716721353962852075719434764389),(1743,4300366067002634613973448747712537),(1744,711654505246302225),(1745,93696104730988573316341785),(1746,16711999717),(1749,7822320299543273734169),(1750,1117009261793714201),(1752,2454463750953809558968432324689940),(1753,7822122094977765023765),(1754,89767096033440752204529702),(1756,1396146124343336982),(1757,954848886466486293),(1758,123709018349721),(1764,2454463750953809558968432324689928),(1765,107598678076773038438522948),(1768,1139514071965794452),(1769,1139516820744863892),(1770,812120101089506725772310945817),(1774,89464348029139843910148101),(1775,864795044384989340),(1777,15680200863405396246536),(1778,2109588490735310581555671108583432),(1780,122060220710935),(1782,13134604256868827963460),(1783,93696104699460626340372505),(1784,139102919336093),(1786,968389382095954055),(1787,886400735277397600362400391175),(1789,15975276702193544249352),(1790,11363577191111095369757),(1792,63145550647122476612680803369643114532),(1794,89464348038150891455676424),(1796,13208332683068297371689),(1797,122060219670551),(1798,26598397344524330000916488),(1799,118211795853513),(1800,2031713),(1803,2941239),(1804,217896187293743957622208512008),(1805,117111478493317),(1806,14430150804),(1808,2109588490735310590562870363340808),(1809,65803925462006429270951222267762720800),(1811,14227873876),(1812,2064481),(1813,15301640289),(1814,1482849),(1815,108202698242201285109932073),(1817,89464348029142593159110664),(1820,1693419988130267224),(1823,7895918079571503816727),(1826,15053002578593220976646),(1827,107599010100150317097787465),(1828,1067478469435760772),(1829,63778253305456582278062212),(1830,84628054130599149541924872),(1831,981886983952621719),(1833,1013428127551529120),(1834,1013423729102028959),(1835,138549740314664),(1836,11275280424),(1838,9076811512392851906713),(1839,1008926177124515953),(1841,609136020496080754009288392838),(1842,84628054139606348930883592),(1844,84628054382816122173046792),(1845,123156577525800),(1847,1121526065091354820),(1848,1108003720128938134),(1851,16980476083),(1853,14430150852),(1855,125908377288905),(1856,812122821762932697843544301585),(1862,123709488226505),(1863,3800484172986658979881),(1864,10957888430329154650148),(1865,257522055762161382530610438152),(1866,13909376486572957155350),(1867,84628054184646193696636945),(1868,84628054247696588479823891),(1869,15348159470078624301064),(1870,609133602644441524198700105860),(1872,123709957603409),(1874,15101313057),(1876,68010268576990810476822670),(1877,89464347790445215167488017),(1881,123709487841439),(1882,139102516814029),(1884,119687567270473414545522717),(1885,93091568137790504300855325),(1886,1040449725517054102),(1888,139104060186781),(1889,139104999710877),(1890,14430150789),(1892,1031441426750709908),(1896,841827035254919523731119710245),(1897,1108007568553951367),(1899,2150190453584401461496005454520324),(1900,1108003719927685270),(1904,10921215642752396894216),(1905,93696104730988573517668377),(1906,16711999689),(1910,11363649245956354228265),(1928,108203399286036679835312166),(1929,119989023840511190087385094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695509 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72452885df06bd 0xaec3b5837f130e 0x15433f83e70496 0x1e6c26d84dd0f8a) (w 0x16e440e87550ef6 0x8dc1a48bab0b76 0x19342b2865103e6 0xdfe0e187c48393)) (q (w 0x15ec5a88c0f0392 0x1ecc0ef834b06f6 0x72600181a50ca2 0x6a42dc8019097d) (w 0x3c63e283df01e2 0x1ecc328837f16a1 0x177c2ed899083bf 0xd8600183608697))) (q (q (w 0x3c43cb83490be5 0x8b41b08b5101e3 0x140c0e48567046a 0x194432687b309fe) (w 0x140c07841c9834a 0x2d440d286510f66 0x1f9454740f183be 0x3c42b38af7046a)) (q (w 0x193432884ff0a06 0x11443e241df8006 0x2cf21aec35d06c3 0x2eac53483251712) (w 0x2a0c1f381c3046e 0xd242dd879b0f8a 0x27b457c857b16a2 0x77c2b2835d1346)))) (q (q (q (w 0x69432686510f66 0x2be20efc1c90006 0x19443d9835d0606 0xddc0e480030c9a) (w 0x77c118856703be 0x193432884ff0a06 0x77e0038adc8393 0x702181c007151d)) (q (w 0x15dc2cb85fd07be 0x3c43e281df0f66 0x7240d286510f66 0x8dc5ba841081e3) (w 0x336c3e2856508a2 0x70c3ee87b309fe 0x69432885fd07be 0x7242b2834d15ce))) (q (q (w 0x1ecc3e2864d01e2 0x6942bd81de834b 0x19340788565069a 0x3aa41e640f18392) (w 0x10d41cc8285063e 0x91c1248766834b 0x82c0fe89548383 0x275c0fd89608387)) (q (w 0xe8c51941c38386 0x7d43be830900fe 0x72652c89d3135e 0xe62123c01f04d1) (w 0x1e4184406580ca 0x18c407842698efa 0xc7e20387c8850b 0xd2652d800314b9))))) (q (q (q (q (w 0x95a1aec7b306c1 0x1b440887c507ce 0x284c3cf83091272 0x29743b681031552) (w 0x1b1c57b406d9756 0x7d403389e084af 0x95c4ca85df00da 0xd321bbc7b315f2)) (q (w 0x179c32b8acd0aca 0x18cc4f081f500da 0x95c1bb8add01e2 0xe9c4ca8af90efa) (w 0x1ecc1c182cb074a 0x26f414283a31482 0x37c4003835d050a 0x3c625585b680db))) (q (q (w 0x95e2ba8ec508e5 0x8bc3d582c70a0d 0x283c73d82570812 0x11821a6c01f1426) (w 0x383c6fa852f19c6 0x15d473d8ec5026e 0xd8c57c435d80da 0xd761d3835d06ef)) (q (w 0x40c0fb8d451d35 0x8bc4b489bb00f2 0x3a345378d01046a 0x1b0412985e71596) (w 0x40c10989ba86ff 0x1e7c49981f701f2 0x2b84360877706fe 0x28fc52d8ae90efa)))) (q (q (q (w 0xe9c1ae8add1326 0x1b4003839b069a 0x35a420380408427 0x11fc38385250f92) (w 0xe9c57440418abe 0x18d4073435d810a 0x2be42ba8ec519ca 0xbe42be8e9c86ff)) (q (w 0x15d476280e70c6a 0xd8c1bf43818f36 0xd740368381074e 0x1b41cd834d0426) (w 0x1c1c3e44213800e 0x84e1d1821286bb 0x15fc2ef8dad15b1 0xe1e2378dca86ff))) (q (q (w 0xe46362807b0611 0x84c00183a706ed 0x7ec1d389ec8727 0x3ac0d843978862) (w 0x8e44fc8305039a 0x3ae2168ec1045e 0x1f24384835b1655 0x6c6217842d0106)) (q (w 0x20aa078c63501e1 0x3ac02681850362 0x84c0368397074e 0x10bc041842b0862) (w 0x1c4469040eb80f2 0x3754399867f092a 0x9bc691855708d2 0xcec74682ad15b2)))))) (q (q (q (q (q (w 0x1bec3838b2b140e 0xf9c12587c9038a 0x1de403c836f18a2 0x42c0fb8b13176e) (w 0x6c648f88b510b2 0x2b64350855718f9 0x197c5038e8d096a 0x35a458d86fb0e0e)) (q (w 0x934128826f1dae 0xcec16b82ad0496 0x1d3c2c784691656 0x2b0c42c891f0362) (w 0x2c4c5c6877900f2 0x129a0d8c10b03ee 0x81409c89c90812 0x20b40c2818103e6))) (q (q (w 0x3ac03c806d0362 0xe9c1cd8a690216 0xb2c1d183930f36 0x5920d8c2130706) (w 0x7bc3e2853d195e 0x272431b84090ca6 0x7ec102813913da 0x20ac0c2818103e6)) (q (w 0xe6c534810b0362 0x25e407580790426 0x195a075c393074e 0x3ac03682b9046a) (w 0x302075c3a7145a 0xb5c59540c18862 0x2c4c12981f710ae 0x25e41b2810b0082)))) (q (q (q (w 0x3a345038d01046a 0x3ac109837f00da 0xe4c1d383a3149a 0x281a075c3a7056e) (w 0x1b2456c814f1d1a 0x1a8c526818d1656 0x15f401e846482cb 0x156c25580f10fee)) (q (w 0x3aa01ec6350f36 0xe8c03689a302ca 0x2792075c393074e 0x8140fa896f0182) (w 0x1df4082830903e6 0x2b4403f876b1382 0x1df40fb87f48183 0x26144cc8987031b))) (q (q (w 0x18dc1128ea08363 0x22dc0e48a59113a 0x6c4499893703ee 0xd2c005839b103a) (w 0xe4c07582130ed6 0xd2c3b58e390746 0xe8c10980eb0016 0x27942b18d04856f)) (q (w 0x7cc10281f512de 0x289c3be807f0612 0x1b415b8ad11382 0x2c1cd881d0362) (w 0x3ac109876b0696 0x2022182c3a30726 0x2cd43e4858f0df6 0x24cc1f3835b971a))))) (q (q (q (q (w 0x1df4237879f0a26 0x1dac5198a3d148a 0x30418243978016 0x20740d88397056e) (w 0x84c1a5876b0726 0xe8c1cd80eb0016 0x24cc3ee82948183 0x6c41cb877d0f3e)) (q (w 0xd2c1cd876b0016 0x88410983a301d6 0x2e0608409045e 0x129c0e581691c9d) (w 0x8400b8083026a 0xe4c2bf806d0a0e 0x1c1c11782130736 0x1f143da8ec10e12))) (q (q (w 0xfc05540c18812 0x5a472781cd0396 0x194c2ae85370b82 0x1d743da80c10c6a) (w 0x8bc3e287070e12 0x1e6c03684091d82 0x36544aa403f8726 0x20c46d88da112a6)) (q (w 0x1df468c879f1272 0x2ae2e0813902d2 0x3063cd87c50eba 0x197c35082450505) (w 0x12c34980aa826b 0x22241b584690496 0x1e7c49c89331022 0x2b409a86e70efa)))) (q (q (q (w 0x3041f383fd080e 0x157429d8537013a 0xe9c3cd8653006a 0x27c075834b0ed6) (w 0xe6c01f881d0afe 0x13ec10983a30016 0x28f2025c3930c6a 0x34641848c5b139a)) (q (w 0x8d43be809d806a 0xd2c3b5804b03e6 0xe6c01f881d01d6 0x12e10983a30016) (w 0xdac444824b0579 0x24cc3e4881107ce 0x267c25187071272 0x2ae1a589851322))) (q (q (w 0x24e423488110795 0x1054351879f0a26 0x1dac3e483e7080e 0x25d4102809c815b) (w 0x2ac056870710be 0x1df440e834b0ed6 0x3063be80ea813b 0xf9c3df8bb51419)) (q (w 0xd4232846711be 0x7401080170106 0x2b438387090a0e 0x27411a80c10156) (w 0xe4c3cd806d0096 0xfc40e80eb0696 0x84c1d1800b0736 0x2dac0d2842c8097))))))) (q (q (q (q (q (q (w 0x10c40b481eb094e 0x1b2c0e48637044a 0x261c4fb8a3314b2 0x1b401f881d0096) (w 0x1dac1c983a70f36 0x2c1cd80eb0696 0x2b5a005c2130746 0x9a44ba403f8fba)) (q (w 0x104025ce8d0c5a 0xe8c036839b103a 0x177c005876b0726 0x8d40f980eb0426) (w 0x1dac0254083845e 0xe6c61b404b8bbe 0x25bc0c6895c813b 0x196c13f40ab84d2))) (q (q (w 0x2b624a84af148e 0x16f4273875d1001 0x2f544028853015a 0x1ac03981390276) (w 0xc246d8893100d2 0xa4c4ad877d0f3e 0xe6c0558a39148a 0x20c04e804b0abe)) (q (w 0x10ec0f98235045e 0x1e6c1d1806d0706 0x177c1c9800b0ed6 0x3992025c0eb0426) (w 0x229c49d406b80f2 0x4e441889db00d6 0x16dc2de89390c6e 0x1df429784650f3e)))) (q (q (q (w 0x141c00e8021002e 0x12c6808e530c5a 0x1dac3cd83a300da 0x84c2ef83930016) (w 0x53c588404b81d6 0x1a8c36386c11ae2 0x18b40a7868a80d7 0x1a8c01b803d00d6)) (q (w 0x2c07583a300da 0x12c68c400b8726 0x2e1d280eb0016 0x29d201bc5db007d) (w 0x351452d8ae31d1e 0x12fa01ecae1147e 0xf7201fc537003a 0x1db47484037806e))) (q (q (w 0xefc1258ae9055e 0x1b247498ae11ad2 0xd441f38ae71a8a 0x308428e851b00fa) (w 0x28fc4b48a5b14ea 0x36f40058acb14de 0x8cc3288631058e 0x146c6b483328097)) (q (w 0x26b442f8eed0a3a 0x117c1b6810f0496 0xf9c20483510ef2 0xdc49c881101a2) (w 0x59201bc035058e 0x8cc3288631077e 0x35a442c8ee080d7 0x3a4c1b78b1310f2))))) (q (q (q (q (w 0x2cac4e4833b021e 0x146c03e83e70812 0x25e456c8c210a3a 0xdc0358a4d140e) (w 0xb1c6de83bf06a2 0x1de411986510c62 0xc2c54140378096 0xefc005803700d7)) (q (w 0x1b66a78a68806f 0x8442b183bf006e 0x194431882c71b7a 0x1f746b840738466) (w 0x1cc01b82b90ac6 0x36f432882c70c62 0xde2bf83bf0466 0x8428384611cf5))) (q (q (w 0x158c30a8a6f003a 0x12c75a856680e7 0x1944163863100e6 0xde11980371b7a) (w 0xda025c63508ad 0x281a01bc3bb0762 0x394c1428d010fba 0x35c41df8233006e)) (q (w 0xdc72982851a02 0x1ab416240378466 0x4e44ba8929040a 0x217c2b28d710f2e) (w 0x154c68285b70b72 0xc944ed8637044a 0x1e2401b892b050a 0x18b2041c00b124e)))) (q (q (q (w 0x4e40dc809d875e 0x5b2055c6ad0f12 0x2e5c2db80ad8c6e 0x318404e40c18f2e) (w 0xa1431b89db084e 0x2c49380371256 0x16e40558d70813b 0xa14041892f013a)) (q (w 0x2c49380c11252 0x1ab46b84083806e 0x20c5a289310f3e 0x1e2449585df0ed6) (w 0xa142ca8a6f124e 0x2c01b80c11252 0x16dc05685bc8107 0x14040418a070f26))) (q (q (w 0x14bc01b800b08c2 0x1db452d4083850a 0x177c6d8409d8ed6 0x2b6746801c8157) (w 0x5b2041c2850106 0x141c72985bf044a 0x2b423240d18036 0xdc00580d10106)) (q (w 0x7dc4404083850a 0x2b8408180ad864a 0x28fc53a89df1376 0x2c4a068c99314b6) (w 0x27b45268a69015a 0x1eaa056c9a31506 0x157c02d84e708a2 0x432075c4b11a02)))))) (q (q (q (q (q (w 0x2b43c985bd0eba 0x89401b800b0082 0x2edc59e40419a02 0xc943d5888107ce) (w 0x2a0c4f68a6909ce 0x10436f808d1346 0x157c01b800b103a 0x12c4680822f044a)) (q (w 0x2b63a98d7a8083 0x1e4c31286df0079 0x2c0208ae904be 0x2eac68082351c1e) (w 0x1f0201ec4b1015a 0x177c1844041815a 0x34440e8d19021b 0x2c01e877d013a))) (q (q (w 0x8bc11281f3006e 0x1a8c0568bab1a02 0x1a470787070926 0x10428f84e7011a) (w 0xf607584b10abe 0x314459e82ed0169 0x22044428bb71076 0x374c4978351064a)) (q (w 0x8c1218143084e 0x225c47a89db1276 0xf427e892b124e 0x8d411786170262) (w 0x34042af864d044a 0x2404185091c1e 0x1e7a01ec0370016 0x5c01e40838bbe)))) (q (q (q (w 0x30f42df408d8042 0xa14046409d9ca6 0x346008816c811b 0x2e9a075ce8d0119) (w 0x12342ca4131800e 0x2a61fb80a8826b 0x4ee23184650b6d 0x2a320a7c6cd0cfd)) (q (w 0x1d2c33241658fb6 0x1c52e418d85d2 0x27fc01e8a30834b 0x1f7c3f087d5142e) (w 0x35ba0d8c015003e 0x6c15841b98db2 0x726514801f002a 0x72e2968499099d))) (q (q (w 0x1a8c3598c031415 0x3c4a0e6c2490486 0x127c34841018202 0x12fa0f5c78d04fa) (w 0x16e42a180cb07de 0xb7400d863703de 0x7be1df8a2c8197 0x104c0658a170fbe)) (q (w 0x7244e7821d0d06 0x55400d801f1232 0x27ca065c983002a 0x32c26382138776) (w 0x722065c1c91306 0x260a110c9830776 0x1e7a122c1c9077e 0x914516425f8d6a))))) (q (q (q (q (w 0x884474825f04d3 0x1de40658b451262 0x5400d801f0f1a 0x1a0c0e681aa8197) (w 0x34c38988fa8357 0x6c00a801f092a 0x18ec31e8134839b 0xeec47481cd0b72)) (q (w 0xefc56281ab0aea 0x7c00a89830392 0x10c10941cd8036 0x2cd45ea81cd11da) (w 0x1e7c49c89331262 0xefc56281ab0f1a 0x7c00a89830392 0xefc562876d0036))) (q (q (w 0x24640aa80cb11ea 0x260c00d8015003e 0x8a065c9cf0392 0x8844f940238ede) (w 0x24cc59a89390086 0x6ac3cf893117aa 0x48401140438f1a 0x6c00a801f01f2)) (q (w 0x11a469e88f08047 0x63c2ce8c7500d2 0x8c00d8015003e 0x204445b80431436) (w 0x28c43cf8939126e 0xd443c680070356 0x7244c189cf043a 0x7244c181ef0afe)))) (q (q (q (w 0x260c3b681ee8047 0x8e01180438392 0x6ac3cf82771d29 0xefc1dd8ac511d2) (w 0x260c00d8015003e 0x8c09c878d0392 0x8e06583510086 0x72400086b50751)) (q (w 0x32c0118a0f03de 0x282a000c1c91306 0x109c26340238362 0x97c49c88870087) (w 0x7244c183bb11d2 0x2b143b680010f1a 0x6c00f8015048a 0x285c2f080228003))) (q (q (w 0x7c0038919006e 0x7244c1801b002a 0x14dc25f40239a9a 0x9a401180008197) (w 0x41d289268003 0x260c00d8015003e 0xec44fb40018392 0x64c181c90002)) (q (w 0x1c3c12482431909 0x92412182d90cfa 0x70428187b68047 0x15d4170879307c2) (w 0x556085818c8243 0x2462011c6d90045 0x300c50780031ade 0x21cc0d08878831b)))))))) (q (q (q (q (q (q (q (w 0x7c0c6418f86a2 0x924121801b002a 0x1f0a011c0230db2 0x1e340eb418d98d6) (w 0x2fd40d5c9290343 0xecc49783a7124e 0x6c00a83bd11d2 0x1b4c0d541b1803e)) (q (w 0xe9c49789270362 0x6c00a88e90766 0x5520d5c3bd003e 0x2eec62141558bba) (w 0x33fa0d8c25302aa 0x249c0d888f5026e 0xe9c497892b11d2 0x23c41d983bf077a))) (q (q (w 0x5400f88ed0356 0x6ae3f18a170036 0xb8409086310f6d 0x4863c985750382) (w 0xecc09082850699 0xef447481531232 0x249c357800102e2 0x15fc6d283a71252)) (q (w 0x8c47887e3142e 0x7c00d80150356 0x141c05683f48243 0x18dc31a816d097e) (w 0x7c494800102e2 0x54e142801b002a 0x34120e0c3610ca1 0x5b406581c9844a)))) (q (q (q (w 0x7020e6c5bb0b6e 0x1e840a981cd0eba 0xc1de83d51232 0x285c124800b0766) (w 0x24a400081710fc6 0x6c00a81ab0046 0x33fc0908a0f003e 0x7c15881ab1b4a)) (q (w 0x4fa011c01b002a 0x36c0978657038e 0xc64562412194ae 0x6c00f80150046) (w 0x6e25780c0802b 0x3a5a011c54f08b9 0x158c07140c18416 0x1d2c5e9866c827f))) (q (q (w 0x16da0a9c66507ce 0x1f7456241ab8f26 0x75e3eb88f8839b 0x75a0f7c07f1cd1) (w 0x2a643f18b030016 0x13f428285010fca 0xefc0b64213802a 0x118c0d586370b7a)) (q (w 0x14043f28a9908ca 0x1e4c00a84fd0a0a 0x14142808e5f0426 0x7340d5c01509fa) (w 0x2bd400381d6839b 0x141427e8501039a 0x1b641fd41cd802a 0x193c632866483af))))) (q (q (q (q (w 0x3b4a109c5c50ad6 0x18c4769421d8c6a 0x90e0038b2e8443 0xfea122c0071409) (w 0x2cf20adc4e502b6 0x6362e4856b031a 0x1622101c3f90405 0x1dd45c68b351716)) (q (w 0x97e63682ae8493 0x312134c2071099 0x18ec2f940c586a2 0x9f427a818284ff) (w 0x114148428380de 0xa4e03f8e048523 0xa563cb84b519b9 0x78e06e81e301c5))) (q (q (w 0xc82158c65b12c9 0x94c15842b787da 0xb1c07381368563 0x37c117803d050a) (w 0x15d42cb80e91d8a 0x1b543bf81208573 0x3b141e383c31ade 0xe6415a809a857b)) (q (w 0x335c00c80cd01ba 0x95c6ef823705ee 0x195c3da81c70822 0x165c3e087c91cee) (w 0x146c27d8ec51c92 0x18dc73d86ef0a42 0x4dc15e879b0b76 0x18c42f940cd8aea)))) (q (q (q (w 0x53e32f814e81bb 0x29e3a4874f014d 0x71e29784ab002d 0x95e2b1855d0421) (w 0xad653387e50851 0x19340c485370b71 0x29aa15ec635058e 0x120c0eb42d9800e)) (q (w 0x75e3ab875508fa 0x298a16ec4ff16a5 0x28cc0a18a6103e2 0xef42ff86d90da6) (w 0x1e4c1df87a3130e 0xb861b381f194ce 0xb8417bca8914a5 0x15fc1a48c8b14be))) (q (q (w 0x16f2170ca5914d6 0x383c655863b038e 0xb6452e43058aea 0x58432281aa85b3) (w 0x299c4e98305178a 0x27dc3c9857503e2 0x6941708a5b14b2 0x4ea0d2ca6b05ee)) (q (w 0x4ee550816702c2 0x3b020d5c011025d 0x15d42ca86451c92 0x89470689d283e3) (w 0x7cc4c383830786 0x1e4c37287a285c3 0x29ac261857f0692 0x69414d86630d06)))))) (q (q (q (q (q (w 0x5ac0b1892e860b 0x4dc0668ec50786 0xc1452d800714ba 0xad40d284c30536) (w 0x198c5358c8b14be 0x48408d80de860b 0x33676280cd1572 0xbda090c2231a09)) (q (w 0xc161828a33077a 0x39c76c82b90785 0xae614285750702 0x3944e981f51c19) (w 0x8443288c210c6e 0x9dc170843b050a 0x694519807f0bfe 0x1e4c3d186db130e))) (q (q (w 0xc1453082d914d6 0xb1c6458a5f056a 0x1fc2ff827705c2 0x1b6c4c381a51466) (w 0x298416c87930f46 0x322c52f82b5060a 0xae452d85dd05ee 0xb643c987a30db6)) (q (w 0x6944fb830514c2 0x297c15a898714d6 0x7ec4ae40e59916 0x195c31b825713a6) (w 0x84614281f30ca2 0x18dc2a58c9d13a5 0x327212bc6510cae 0x8944ae89d30aae)))) (q (q (q (w 0x299c2ff8257046a 0x177461d82110d46 0x130c6d280cd14b6 0x2fd436a8a3300fe) (w 0x298c0038a5d034a 0x297c15a898701ca 0x39617b8a6b1916 0x6962ab81fb127d)) (q (w 0x84653387d701c9 0x95e3cd81691955 0x13d215ac6a51b95 0x1d3c640814704ea) (w 0xcec75542d98e82 0x16ec2fa876685c3 0x3562076c0e901da 0x1e4c17c42f78f2e))) (q (q (w 0x140c31883e085f3 0x16c440084e6860b 0x2460488e4a8633 0xa22057c301015d) (w 0x3af2144c65f0da2 0x3a423143018976 0x2de17c80b706e6 0x17f20d5c0190355)) (q (w 0x3872023c595008e 0xcce2ba8645016e 0x8a4009811f05b9 0x197c36881e0823f) (w 0xb766d6899283c3 0xd264ca81031379 0x1d2c4b2434d94ba 0x5600a8a2886cf))))) (q (q (q (q (w 0x23ea1b9c7e1153d 0x15ec61241cd839a 0x68c31981e88703 0x17442f38acc8347) (w 0xe4e3428af903d3 0x916164824515f1 0x99e520826715ed 0x7321cbc1fd134d)) (q (w 0x265208cc119024e 0x2902093c9930006 0x35821ccca3f0006 0x273415683a39a6a) (w 0x29341b48ad8874b 0xc57c4035806a 0x8d4025436995d2 0xeee0818e4c8753))) (q (q (w 0x1f3a18fc70b063d 0xbd40504005800a 0x95e31b82568143 0x8821c9c1710725) (w 0x1dd41c342218af6 0x1ce2ae8072870f 0x2a2041c76b0105 0x1e5c09d40a98ee6)) (q (w 0x7be2ee81ee8277 0xc321e3c5cf0c8d 0x1adc149430d86a2 0x92623782488527) (w 0xed2158c6ab0561 0x1e3409943b5866e 0xb163b682c48267 0x246a086c76b0219)))) (q (q (q (w 0x1dac05543cb8ba6 0xf3629e86428157 0x6921c8c5e70721 0x51c14141a580f6) (w 0xc663ae83188507 0x28821eac5c90c45 0x42c53543e18006 0xf541c643e5934a)) (q (w 0x29c10143ef86a2 0xfee00b81cc814f 0x1006577800315c1 0x6140c1814701c1) (w 0x201c0708e988807 0x1be201807700de 0x100e3b983f916d1 0x55e0ab815d1259))) (q (q (w 0xf4e1e983d10715 0x101e3b585db0f3d 0x63c016802912c9 0x9dc0198c0d0556) (w 0xa6129865b06a2 0x2c620c7c7ef14d9 0x2bc2208cb1b0fba 0x8bc1064415800e)) (q (w 0x107e3f28a948833 0xcb461084090419 0x10541428419058e 0x16dc2af84be841b) (w 0x1d4c27d864d17ae 0x1c527432d8eba 0x10661dc80e4882b 0x330a214c3bf1b05))))))) (q (q (q (q (q (q (w 0x2cb46a08b1d04ee 0x10ae1298b151b4a 0x602217ccf31d01 0x10c603d8e8118aa) (w 0x10de2b58b83145d 0x199221ec3bd153d 0xef46c1443f8216 0x1b0c7194445949e)) (q (w 0x27bc5b88eb288bf 0x4d2231c6410286 0xea418284658aea 0x7bc2158b1515d6) (w 0x216441782931936 0x118c1c68883110a 0x2bec1d98a6b06a2 0x2694261807f03a6))) (q (q (w 0x1a0c6bc8a9f0852 0xc1622282770f1a 0x220c03a890d0619 0x94c019838d0556) (w 0x2c541a8842b8d56 0x118e1d9862514d6 0x2a7c21489a50f26 0x111413b878d1af2)) (q (w 0xc32233c30515b6 0x22045db8669020e 0xc36441890d10b2 0x2692072c3b301c9) (w 0x35e454f842908c6 0x2b6c22282770f1a 0xd440724463860a 0x1e346bc8a9f071a)))) (q (q (q (w 0xf52239c44504ee 0x75c1ba8aeb07ca 0x2b1c59387130d62 0xc1456d82770f1a) (w 0x2c54231846715f6 0x29ac2398351061a 0x26946bc8a9f0766 0x75e59684450852)) (q (w 0x1e4c06e82a70391 0x52c0a18afb13de 0xc1456d81d70272 0x35e454f8429134a) (w 0x75c7728b1c83af 0x146c2bb850a854f 0x195c16385970b3a 0x3e408189cb045e))) (q (q (w 0x3162e980c4860b 0x4ec0e480670c29 0x2bec19289ef0c6e 0xabc6a08235018a) (w 0x21cc43c8b4510b2 0x1ddc57583050cd2 0xd4436181b104a6 0x28c46d280e5162a)) (q (w 0x75c58e8d79153e 0x11141538adb00fe 0x31ea062c429134a 0x55417488d70e9a) (w 0x5562ee810b04a6 0x3145428d790ff5 0x6c62bb8e7e818b 0x72613b878d0b55))))) (q (q (q (q (w 0x3140ebc7e31611 0x3141f08b2e854f 0xc163ef8b2e85d3 0x1e2c0a5827707dd) (w 0xba40eb43758ef2 0x60414e8c4283af 0x184c47088311022 0x15ac0a5810b1666)) (q (w 0x2cb214ec3510f1e 0xec41b941d783ae 0xba658480c5165e 0xba617483b90609) (w 0x16342b6856f11cd 0x133422e43058b16 0x1d2c16c852906e7 0x22d4332889d063a))) (q (q (w 0x20b43078b8d166a 0x81c0c28d3f1056 0xf5603f846f0d86 0x1eea1f2c60d118d) (w 0xfbe2c586650e96 0xcf21f2c60107c9 0xb9c6dc80cf0fd2 0x1bc13a82ad0556)) (q (w 0x13e43ff8cf910da 0x227418e8529117e 0x2e3445088b709d2 0x24dc443883110b6) (w 0x29dc2cc89391266 0x2bec1d98af90736 0x2aa47168aed033e 0x1b0c331829b15e6)))) (q (q (q (w 0x3e403f85dd08de 0x42c52e80ff0212 0x1be5478105137a 0x33e1638c2115e9) (w 0x67c08c80bb0346 0x25ac4de89e1081a 0x7cc10381fd0272 0xa6c0c281810182)) (q (w 0x38b4576807f0bba 0x20c4331815514ba 0x26f205dc7db15f6 0x2ec07c8105033e) (w 0x2bb414d87db15f6 0x198c0aa8a5d1c5a 0x38b40cf8aec8177 0x42c0828a5d137a))) (q (q (w 0x306331829b01f2 0x15b4294855110b9 0x22d4332889d063a 0x34fc415882d171a) (w 0x1fc2ee846f030a 0x1ecc06741198c82 0x4640f981a39762 0x6cc0608af31552)) (q (w 0x2bec0aa8a5d081a 0x8b420681a28233 0x55452e811912d6 0x19c067411995f6) (w 0x4340f981f513c2 0x2c1d98af91736 0x26f403f86c3080a 0x29747168aed0232)))))) (q (q (q (q (q (w 0x33e57d80c102aa 0x1d0420383a115f1 0x235c49c8a770cca 0x33c54780bb07aa) (w 0x38b45768119137a 0x1b0c5798afb0182 0x3060aa8a5d0bba 0x2ec46b890507dd)) (q (w 0x177423786c30eea 0x2cc44e40cf8182 0x4661d98af88167 0x2cc45b8937080e) (w 0x1d0430889bd045e 0x11bc36186650b16 0x38b457680c10bba 0x33c547815514ba))) (q (q (w 0x1d2c72383728347 0x166408c42e78d86 0x2e34499839b14ee 0x17740678a8f0346) (w 0x30d2067c15514ba 0x15c17387ff065e 0x241444e831d0a52 0x1bc05d88b911ae)) (q (w 0x2bcc55480ff0212 0x15e06085dd08de 0x196c24f8e471121 0x68e0708e448233) (w 0x391c306874b1869 0x220c42c826685cf 0x2be41d08a77071a 0xa6c3a6873f080e)))) (q (q (q (w 0x15c0aa8a5d00fe 0x4640d180591272 0x30448288d709d2 0x22742948af30d86) (w 0x2ec45c831d1552 0x11bc2ee80cf00de 0x82c19b8e2084cf 0x99c33686fd0ab2)) (q (w 0x16417388631192 0x13a429481190346 0x235c482889d063a 0x15c05d8e2d1172) (w 0x297406080cf00de 0x2aa42ee807f02aa 0x11bc361877515e6 0x1c5c139868c80af))) (q (q (w 0x1be245859c80b3 0x12a205dc2190cad 0x135426c88af0a52 0x1362060c17301c2) (w 0x51c55140cf80ee 0x1b6108806c8233 0x5ce03d81fb1b91 0x26820d1c507038d)) (q (w 0x3b0a108c9c7020a 0x10140364219942a 0x15e02b8adc84cf 0x2d1449b87150f3d) (w 0x9ce3c18829105e 0x876110821d0039 0xb9e51083b3165d 0x22e219bc5750ddd))))) (q (q (q (q (w 0x155c74080d71042 0x45c0e640d780f6 0xcf62ba85971d8a 0xdce57d81d715d5) (w 0x39fa1f7c3b300d9 0xdd43128ae70eae 0x9dc1c6830d1622 0xd440818abf163e)) (q (w 0x3b9458c43758296 0x271c4d08375080f 0x17246a9829c86eb 0x6c41868b10853b) (w 0x9dc2af8d71071a 0x3b9458c8657058e 0xd440a5829d15ce 0xfbc3c383a71502))) (q (q (w 0xef452583bf1342 0x1e3c1ba429d95ae 0x195c31880fa86eb 0xa7457b8e530ca2) (w 0x1e443440fb95ae 0xbcc1558425053b 0xcc747830d1432 0xd4413b80310052)) (q (w 0x1aac3c283a71502 0x94c3bb8b1f0876 0x2c441de84071496 0x56a179c7930c4a) (w 0x120c7648c030522 0x137c2fc849515ce 0x18943aa87570c3e 0xc344678b110db2)))) (q (q (q (w 0xd9413b838d110a 0x52c3c783511496 0x2bdc1d38a81080e 0x2c141de89a105e6) (w 0x4a408d81cc82b7 0x2b5c07d815a8523 0x10aa07dc3ef077e 0x1c542415b84ee)) (q (w 0x109450c829c85e7 0xa415586eb05d6 0xc47478033061a 0xd443c282530d56) (w 0x42c195429d84ee 0xd4418684c685d7 0x100c43a83ba861b 0x1e8c3c98af08853))) (q (q (w 0x11166b78a408857 0xc92231c6170fa5 0x27aa233c829168a 0x8bc1ba447398a6) (w 0x2cb21bac3bd1496 0x20ac5db8403000e 0x2684036835103a2 0x20a438c840683a3)) (q (w 0x27ac4bb8621078e 0x7444e383570456 0x10ec1ba8b050b9e 0x2a041de8a4b03e6) (w 0x26841d9806d074e 0x3ee07d8ad7077e 0x56e1a8878d02b5 0x1ddc772829d1631))))))))) (q (q (q (q (q (q (q (q (w 0x3ec57b81b91622 0xe9c54083bd1496 0x2b5c4d083b300da 0x35c207dc43b077e) (w 0x7461428e0f1d1a 0x2bdc5828ae71442 0x8ae2ea85e50bbe 0x894680809d1ae1)) (q (w 0x30846b8409d850a 0x11ca14ec2851ca6 0x2b9c14e81f3044a 0x2744f5437583a2) (w 0x21ec5a2882f064a 0xf9c0858b3d10e6 0x2bdc0e8837515ce 0x28843ef8b05000e))) (q (q (w 0x3ec56b8b2b0456 0x1c0e88af6813b 0xc3c16a41d19442 0x8ae1c6838b07a6) (w 0x28821bac0fb1c21 0x28821e3cb05006e 0xf1c57b83d3800e 0x2cac04e89a106ea)) (q (w 0xec4036409d81f6 0x3ec1e98b2a8763 0x2884202829c878f 0x27403683c715ee) (w 0xa7607d8b2b15ae 0x121e3c7b91441 0x71434e4005875e 0x20a45a28c6904de)))) (q (q (q (w 0x1e5c257814302fe 0xf1c5968405000a 0x84457b80ab0d46 0x74457385df07c2) (w 0x8bc11289eb0286 0x1b43c1829d03e6 0x2b5c04e83b11342 0x2c12002c0fb1656)) (q (w 0x16002809d86ea 0x1b2055c00b1441 0x2ac54041c58736 0x58c0e640ab9656) (w 0x2ac04e41d182d6 0x36ca002c0fb000a 0x71a04ec06d186e 0x1e6c0b18ce301ba))) (q (q (w 0x166c40b80868157 0x73c3ae85fb07c6 0x58e17489a4810f 0xd8a0e7c7df17f5) (w 0x305c2c5429d800e 0xd8e1f4848e85d3 0x29e21bac0c51611 0x1fbc542439b8902)) (q (w 0xf4e36a8bf4878f 0xcdc73d837d0f55 0x8fa19bca771572 0x6146f2882b0e5a) (w 0x29e44d885e30412 0x4dc1298c9703e2 0x15d419b806d0786 0x29cc003807f14ee))))) (q (q (q (q (w 0xf4c51a86bd1dca 0x5c46d28a7b1502 0xbca19bccc7150a 0xbce5408a6d0fde) (w 0xf8e2ba83010679 0x29dc1f1815d0679 0xcdc4c483bf05e6 0xcde2b1865685e7)) (q (w 0xa86118804b0542 0x1f415789f110ad 0x94c14282a112be 0x1b4c02e8c3f0736) (w 0xbcc53a86bd0d06 0x29b43f78a850672 0xf4c51a8a81077e 0x369453d817117f2))) (q (q (w 0x34438405d97ea 0x216c2e5884701f2 0x3a0454288b91062 0x1b42ee86bd0fde) (w 0x3619c898902aa 0x163c44e874b0e55 0x20b45c68b35116a 0x21c410381851056)) (q (w 0x1dd435e819f1362 0x55403685dd00fe 0x67e51a8a7b1312 0x1dd40c2835b1055) (w 0x7cc025866e8543 0x67c07c837d0542 0x177403f86bd050a 0x29b4006895f00da)))) (q (q (q (w 0x28d44c481550bfe 0x29e453b83c714f6 0x17fc536806d1c5a 0x29cc61f898902aa) (w 0x2a041e98a7b146a 0x1741798a751b4a 0x75a006cee514ee 0x63a02ec0030fda)) (q (w 0x229c4af418f877e 0x26c442b822f05ae 0x29c11f83c314e6 0xd9412981550216) (w 0x63c4c486fd0d7a 0x75a053ca79146a 0x29b40cfc0030fde 0x1742e480a70bfe))) (q (q (w 0x75c2b5818f1312 0xbcc53a800d0006 0xf4c5408da514f6 0x1761dc806c801b) (w 0x2a4a053c1670601 0x254422f41678fde 0x18dc2a9418f939a 0x2b740aa8acc855f)) (q (w 0xbce1cc8aef024e 0x52401c815502b1 0xe6089806d17ce 0x2a4c54681551515) (w 0x36941d080388293 0x3400583ad07a6 0xe63eb80c51dca 0xe8477283ad0199)))))) (q (q (q (q (q (w 0xce442b8846867b 0x26546898acd03ee 0xcf4520838f15de 0xe8435180f900da) (w 0xe43d18ab9000e 0x1f5c06283ad1dca 0xf4c0068da50f22 0x55419e8ae68073)) (q (w 0x1c4d08ad715ee 0x1b458883ad1dca 0xe9c3ed8a9a8673 0xe845258339018a) (w 0x341e98da50072 0xce61d38c8e8073 0xcf601c800d160a 0xd6e4dc81551381))) (q (q (w 0x19a21cdc7e30679 0x1fac04343b99896 0x10247618ec113fa 0x2a3c56e8afb069a) (w 0x1f94548408781f2 0xe419e839b074e 0x1f6c1ba400d801a 0x1b219ec0070073)) (q (w 0x5244c5434d8742 0x2b340aa89948293 0x5544ee439b95de 0xf1e3ed80c48743) (w 0x27941d0c3a113a1 0x1d1422187bc87c7 0x232c2ac8e470e06 0x1c424b80e107ca)))) (q (q (q (w 0x24044a1831d113a 0x1dd446988d5116a 0x1c610586c30bba 0x3802070c5d30c9d) (w 0x82e3bb86fd07f2 0x2652037c06f002d 0x2ff42c943e5877e 0x27344a8881d08be)) (q (w 0x264421d8235045e 0x158c0c743e980da 0x21641638657133e 0x63e4c8859310f2) (w 0x63c07c8a2b1039 0x1b46d2899907d2 0x15fc09383b3050a 0xf4c4c2843b0f3a))) (q (q (w 0x1b3409b418f9dca 0x3b940c787a31326 0x36141ba83bf132e 0x5341e1418f8f22) (w 0xe0c7728ab91b4a 0x63c089414d801a 0xc0c10f8eb287d3 0x34bc1ba43039522)) (q (w 0x106c21389d70606 0x171430e4303801a 0x2a4c5458c2b1a96 0xfa40c78302880b) (w 0x101e0c780c28607 0x16ec3ae80550c99 0x110c0c486508887 0xfc455a8c208313))))) (q (q (q (q (w 0x34d4223447387ce 0x25da223c1f30462 0x195c2b18d350402 0x3bb45db8899088e) (w 0x18dc6b889eb08e6 0x2c4414281890c6a 0x2f9c00387e515ee 0x1e4420c83511b4a)) (q (w 0x195a0c4c00d0f72 0x62401c40db81b6 0x63c1f48303080e 0x63c697818987a6) (w 0x263c19d82e48403 0x30842b183e712c2 0x1ecc5468a991856 0x454163805501b6))) (q (q (w 0x1afc54589b31096 0xb9654982531536 0x4e422186171a21 0x2d94480838b0682) (w 0x21cc43c8745168a 0x43c547866912ca 0x1afc3c880031856 0x1ddc1a88a9b1dca)) (q (w 0x1e246d28a9304a6 0x62c06d4341801a 0xd04546418b9572 0x369420c82e50316) (w 0x28dc1008a9f1dca 0xfa418184070312 0x323c0c4c3d3031e 0x241fb82b6831f)))) (q (q (q (w 0x63a100c36d0706 0x4e476c418f877e 0x26843f18188856f 0x11bc51f4189831e) (w 0x52c71f418f947a 0x156c2f7828e85cb 0x5c0a8428f8abe 0x2c143f7837482a3)) (q (w 0x2ae4181cc771522 0x1a7c0e6812d0766 0x2a4419e8aec825b 0x15d41a0cc8f067b) (w 0xf3c1a0436d8766 0x1edc16f87230d42 0x1d9c27d84ff0f56 0x16541bc837d0922))) (q (q (w 0x4b4008836d0b2e 0xd063c883b30d9a 0x147c3e083b30605 0x1d6c3b085950922) (w 0x4b400886cd0682 0x315418e430397ea 0x2bb457e80e10ba6 0x347168a43159e)) (q (w 0x12ec24a83b70312 0x1654234812d0606 0x36941b6859701f2 0x4b669b837481c3) (w 0xedc0c48171029a 0x1b477280e10c82 0x34ba070c06d0766 0x741fd414d878e))))))) (q (q (q (q (q (q (w 0xc7671680c28607 0x2c141a0c7d706e9 0xde608283d486db 0x195218ec31d00d9) (w 0x152c41586170d1e 0xcbc286880b080a 0x12743ff87ef152e 0x42407f83cb092e)) (q (w 0x24109846f0dfa 0x1fc0a5878f0706 0x3b940b3856b0ba6 0x75c0c4831d0d46) (w 0x59e3668003001a 0x30d446b80711bf5 0x125c24e87ff065e 0x11bc08480ff0796))) (q (q (w 0x2a6c58f8b110426 0xc0eb856b02ce 0x1b3435183830012 0x340a5831d0c82) (w 0x1c60c485d300fe 0x2b9c3f7800706e9 0x19040708071151a 0x67c5654071863a)) (q (w 0x3b940388a8b15ae 0x15c577407181c2 0x3fe010830280af 0x3e412f824b1ba1) (w 0x27ac1508d350286 0x147405d81f3045a 0x1d7414a8d711842 0xa142068bb10f92)))) (q (q (q (w 0xcda05dc189001a 0x12c07f4109845a 0x12e11681091a0e 0xde44e380bb078d) (w 0x1fc23787e5163e 0xe540c485dd001a 0x6440c48be300ae 0x2e205dc6cd0d46)) (q (w 0x206c40f80a309e2 0x3540a18cf9020a 0x240c180d7030a 0x208441885570706) (w 0x28e2ee8e811172 0x28c0f98eb30385 0x377413a8271049e 0x22e442d8cc3108e))) (q (q (w 0x344b08d5f1d02 0x1fc2ee8a931536 0x3acc4eb40a38312 0x2e60f9818903ea) (w 0x2e406ac04b1365 0x2e635186cd0146 0x60c64080c10309 0xe0c004882b1166)) (q (w 0x2ca060c07f0bba 0x4140c2882d116a 0x1fc2ee804b1366 0x2ce3668a930312) (w 0x24fc12a82d90045 0x50c0be858f0c1e 0x26cc4eb8105197a 0x2e34059822d0446))))) (q (q (q (q (w 0x1dd405180b90182 0x30ac54785dd00fe 0x2a345458a9b1526 0x1a0c03880bb152e) (w 0x1b40c480e11dca 0xc7436686a3001a 0x8e03683b717ce 0x1afc52586bb1489)) (q (w 0xecc0118bf480e3 0x178c565402380da 0x740a840a38bb2 0x2e60aa8a428167) (w 0x2ee12c83671791 0x2c44060c1551495 0x2214417818081af 0x54603f83b881c3))) (q (q (w 0xf0a0b3c3110cd1 0x341c18bf50daa 0x8c1b2818902e2 0x5140948e4882fb) (w 0x10247728ab91d82 0x389c331817d028b 0x8243f189c6833f 0x1cd407d42138312)) (q (w 0x21e445a87e312ee 0x1144227836f01c6 0x12443e4852107ce 0x11a43138e490136) (w 0x387473d864501f2 0x341a88171014e 0x8c3bb86630312 0x2fd43518ee5077a)))) (q (q (q (w 0x50c42040e38aea 0x271c4f58a4b0bc6 0x8c1a8818901f6 0xef407187e3001a) (w 0x29042f1815081c7 0x3b940718acd010e 0x341a8843b077a 0x8c1b280070f72)) (q (w 0x84c331818902e2 0x542043c17d033e 0x28fc7728acb0146 0x2740068351077a) (w 0x26ec104802306ca 0x32540c4819f010e 0x195a043c08715ce 0x272039c23500e6))) (q (q (w 0x2edc33480f90336 0xb5c749885707ce 0x94c03989691a8a 0x2b2c0be8a3f00fe) (w 0x2fd477286a30daa 0x2b745738adf050a 0xd94003800d06a2 0x21c33181890046)) (q (w 0x26c29081e280e7 0x39ec32286270922 0xca44b680a70666 0xc9422f82d713c6) (w 0x21cc43c8b4510b2 0x1fc12981030cd2 0x2c1452189bf0aea 0x4dc3518aed159e)))))) (q (q (q (q (q (w 0xef40a28ee517ea 0x8c003800d06a2 0x198c00a818902e2 0x1ce043807302fa) (w 0x3694772813715f9 0x3694715408782fa 0x36945704087810e 0xbca039c073010e)) (q (w 0x8c00383bd1dca 0x1cc2bf818902e2 0x26e21d817c810f 0xe3404ecb4703dd) (w 0x24430832119f2 0x302071c3510706 0x2b5c54d8b11077a 0x6240118ee50fc6))) (q (q (w 0x26e04d8da500e6 0x2e657e80b9159d 0x3fc14a875d1475 0x89475940c1850a) (w 0xf9c0f98c20828b 0x20bc59e8dab02fe 0x22044428bb703ee 0x15fc1d08143064a)) (q (w 0x27419241518216 0x2b44522819b8286 0x3040a2815113ca 0x2fd404386a30172) (w 0x3401183bd1b4a 0x5f404d80730312 0x157c07f40739dca 0x28fc0c68a40810f)))) (q (q (q (w 0x41c03a81668137 0x2044100838c8183 0x5463b98351110e 0x28403d80fb1515) (w 0xf643de87ed0fe2 0x3c3fc88351032 0x50c09e8147004e 0x6140bf8bf10376)) (q (w 0x2044417880f128a 0x100c1fc860b10f6 0xd441c180090ee6 0x8c0818ee5001a) (w 0x388a007c1890412 0x1dc265846b19f2 0x23bc0c2817f0b16 0xe0c004882f11aa))) (q (q (w 0x3b9456d8189001a 0x293a013c073164e 0x2b6c0c4807f077a 0x35aa03bc0731dca) (w 0x1dc0c38469029e 0x37f46218a9f0496 0x2bac304802710f6 0xd4410480a3001e)) (q (w 0x40c7728073001a 0x277a007c0230312 0x9e56f8add1d66 0xe6c05c85d707c5) (w 0xf5c60d82810536 0x2840de819d059e 0x1ff440d8833109e 0x1bec737887d19f2))))) (q (q (q (q (w 0x15a42b684690646 0x80c2c587410e8e 0x51c0f980270c22 0x61409c8143027a) (w 0x2434184290302 0x40c77281710706 0x20bc4398b4507f2 0x100c43d88d5101e)) (q (w 0xd44039800f06ea 0x9e0c4800d0046 0xf5c03c8b411835 0x20cc0ce80a1059e) (w 0x33e40dd81bf1036 0x240a1814702ea 0x2d141fc81030706 0x100c43d880f10e6))) (q (q (w 0x1bf407d407786a2 0xc3c5a0807f15a2 0xe345af8c2b00a2 0x1bec73780770882) (w 0x15bc234802d0646 0x162c3a087470ada 0x2434186110406 0x2d140818ee50706)) (q (w 0x21ec46a882f10e6 0x3401183510806 0xef40b240518312 0x144565807f147e) (w 0x3c1ba8ee5004e 0x2a32013c18900e6 0x1fc6d583bd0816 0x3b9400680231596)))) (q (q (q (w 0x2a2a028c18902f2 0x2d1477283bd0816 0x8c1a8840310e6 0x2b5a03bc189001a) (w 0x82a050cee50fde 0x369456886bf04a6 0x28454580a381f6 0x18442ee8077147a)) (q (w 0x2d14772817900a2 0x251443c890110e6 0x3c1ba84031022 0x34011835100e6) (w 0x28f2028c0270312 0x2d9c03b8a8b0146 0x20bc43c89011dca 0x100c408894510f6))) (q (q (w 0x624006802306a2 0x1bf419140778c22 0x2b5c28a83d908f6 0x1fe42c88833113e) (w 0x175c012856919f2 0x6ec0df86370276 0x4f40a3817713ba 0x282c03b81390286)) (q (w 0x18442ee8acd159e 0x40c77283830012 0x235440783f90ee6 0x3c1ba840310f6) (w 0x34011835100e6 0x342402880270312 0x3e039800f06ea 0x342a012c0150665)))))))) (q (q (q (q (q (w 0x340128637064a 0x2d1468680230312 0x341a8840310e6 0x3e00780230312) (w 0x3c58280730681 0x1cc714807306ea 0x7fc233817e801f 0x29c18089ef0272)) (q (w 0x165c07c811b11f2 0x2b6c2f1800d0046 0x15d40c480731dca 0x1f9c21e40279d8a) (w 0x2b6c58a8155149e 0x1cc0c480231dca 0x9c0398aeb1b4a 0x9e3ec80731396))) (q (q (w 0x9a028c07f02cd 0x12c4b34027801e 0x94c11f885705ae 0x28f435f8c0515a2) (w 0x26e407d83bd1b4a 0x3b940c48023159e 0x279203bc07306ea 0x2792050c1431d66)) (q (w 0x20a45a28eb3064a 0x340aa80a103de 0x28611781890046 0x50c0fd8071127d) (w 0xe8462d895b0a96 0x177475981090cae 0x18b2038ca4508de 0x341c0508071058e)))) (q (q (q (w 0x8c772800d045e 0xd6c4d640718312 0x1dc77280b900e2 0xef401181890216) (w 0xc944f140719b4a 0x24b443980a7168a 0x290c07c811b0cd2 0x15d476283bd0b2e)) (q (w 0xd4456f89bf15fa 0x1c40c4800d0046 0x189c32b40779b4a 0x3b942ba85951d8a) (w 0x271a050c22f1a12 0x1dc05080a38fae 0x1cc1ba80711b4a 0x1c4039812c80e3))) (q (q (w 0x902013c00f004e 0x42407c896b047e 0x189c380801d0b3a 0x1c657783ff1232) (w 0x1914094857700dd 0x2bdc57786fd00e2 0xb1c3518a411a26 0x1e8c1de8da50cae)) (q (w 0x3b940c480230f22 0x26f4117807315f6 0x2902007c00f004e 0x6240078057077a) (w 0x36947728027159a 0x1cc3ed8afa801f 0x3e013800f151e 0x3c576807316a9))))) (q (q (q (q (w 0x21d401d400f804e 0xc44201402782fe 0x1f5c153403b8206 0x1cc596405780e6) (w 0x1b54525406f80ae 0x1f64037407180ae 0x1de02b8b1e80e7 0xb4430b87390b51)) (q (w 0x5444e388e1120a 0x2a6c01d80f901fa 0x144060825315ce 0x2c4406b87db00fe) (w 0x1b543668071160a 0x174c03b8bf50d46 0x52c3c7802306a2 0x15c0068189001e))) (q (q (w 0x32a2006c07300de 0x15c772800d01f6 0xedc036400d80de 0x3141de814c801f) (w 0x279431b8aee8047 0x1461de81588077 0x1e8c3c98007069d 0x8c02886df077a)) (q (w 0x2b8c001842a8047 0x337a02bc00d163a 0x208c11e406f8f26 0x9ec0c7847110f6) (w 0xfdc639843702de 0x75c3b8810b07da 0x28fc1cc809b0ad6 0x1e342618a491472)))) (q (w 0x290424d814b06a2 0x186030829680e3 0x18b432b8eb51cad 0x1c403386510c72) (w 0xecc51a85d300da 0x10ec2cf83a71732 0x292c0068a470f3a 0x71844a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10939588632),(1,16979255381),(2,12952928328),(3,2072663),(4,1491011),(5,139103321989303),(6,2040039),(7,16711491636),(10,163),(11,119860593524869),(13,4685793756448725631176386666446982),(14,119860593524871),(16,119860593524883),(17,136904298537032),(18,136904097587413),(19,2535519096039289704697708442468372),(20,287233524986002379870711488553),(24,3984960646211910934569),(25,10957829906074121445417),(26,136352864993385),(27,1139534415212847257),(28,138555175993409),(29,8412728730129971986462),(30,76472860093842898354847876),(31,8486484173537817460935),(32,1139540462526840982),(33,11437445226701668032543),(35,5071152112486908197570549644435590),(36,8744783623816507539616),(37,123709487816849),(38,9150287705672744869909),(40,136902620815432),(42,139104999997649),(43,1121523864792170598),(44,886400735609443500039457857577),(46,16711360564),(47,8301976199304294498320),(48,1035927981128999063),(50,74356280566225577106915463),(51,123709756276895),(53,16644489270),(54,1474612),(55,1121520016971980998),(56,616562148762672604397139730472),(64,126457259827241),(65,13872496543862660702233),(66,14228070484),(67,1013429776953229513),(69,1139538814199095509),(70,76472860093845647872565441),(71,923348437818286213),(72,7785431311701242953865),(74,1139538814199046332),(75,307041169819187842248950194204),(78,93997118750321861565030422),(79,954862087519273109),(81,10470006812),(82,9187527987482803634230),(84,11363757328498919055401),(85,68010010372119423368839315),(86,138003139313814),(87,918838238302544004),(88,1139510223205400738),(89,981900731069595794),(90,389300641935232441916208542080267184160785),(91,75263823593770421912248452),(93,2109620689267213655194331299086341),(94,36391186522030295863961056291794813060),(95,1121519465470361654),(97,15033958496),(98,138555177050236),(101,1035942826683719814),(102,5132066192780510457893617891967128),(103,812120101089506725772176596997),(104,6715326495144419672197),(105,108202919607636518030991401),(106,8302003212652030459932),(108,126457260343401),(109,9335079445721427542176),(110,1108009218089869462),(111,6641530511650326749316),(112,11474271144359921614856),(113,10779756630519066279875238405321336348071161905156),(114,136902150684724),(115,76473007681312884855832728),(117,9335065929424383320257),(118,74357276821027540949966995),(120,9076811512392852299977),(121,100067639189659),(122,123709018349757),(125,136902150586440),(127,14631420108),(128,14647097636781151133702),(134,299617156656046248980019052552),(137,12886147096),(138,123709018054809),(140,84628054328774026156212231),(142,16644735060),(143,8301958157964865118341),(144,1013428127618293905),(146,1031441426146566297),(147,1139528367697231896),(149,139102516584605),(152,136347495702615),(153,31133566480221296723927081),(154,1031444175731179726),(155,9335079445721427542209),(159,68009641311114617072746632),(160,8052809885671217246535492279984153),(162,123709488111775),(164,564564738362135384879714967593),(169,3969995471396651779237712911663761358972231700),(170,3726625148993387438105),(171,8265109703064537825376),(172,13423345736),(173,31133566345106709893292054),(175,51509734935509093791522631834990166022),(177,138550612819992),(185,20106967047813607907254048487318405137),(197,76473745596118427051294873),(200,14227767361),(204,107598678076772488547999780),(205,25692367139172750872272921),(208,4169428086949006450729),(209,8043748803320638677191),(210,2292169803339871679421640620556305),(211,16980410587),(213,810733705035423879),(216,125908779966665),(219,1139547610292068540),(220,136904567349449),(224,1139548159779520705),(225,864777999537676313),(226,12953509940),(227,8043748802220925706402),(228,33249260523575288963399721),(229,59489605733910268203474826212166672452),(230,9798992004),(231,16913268857),(232,118209782145156),(233,3800421132487614603289),(234,11363577191111229612061),(235,138546787311701),(236,118211795460249),(237,126457259958377),(238,93997819614000074572636177),(239,139102583947348),(240,1139537714687090857),(242,10469515292),(243,15089733919008555704326),(244,7896107267044166803481),(245,108202919607636518232317959),(247,84627943648308485461057558),(248,76472970774313938152071325),(251,126039851215756278637076500),(262,1139537164662710374),(264,702645112270397461),(266,1121501870599700534),(268,9335011875782755852436),(269,71938724074897649618436255),(270,9076811512392852275335),(272,1108009218089869447),(275,1008889885388103765),(277,421970740409485156754903997205410333556758),(284,1139536611484385437),(285,1032478869355378396349382189109),(287,126034501659974902867107860),(289,136347764326487),(290,16644751552),(291,89620802142363),(292,1032473428561973812063675949092),(299,1013428127954034847),(301,5131729435608548904197351566114833),(302,344395998181840620671560496828869754691604),(305,684608721716158485),(306,8449626716386238996644),(307,139101174472756),(308,26598766346961997491544072),(309,810742502202318980),(310,1044961022799651021),(313,84931503408416281153953814),(319,1108005919286091926),(321,2393579375478051402244477753171975),(322,139103322202327),(324,1040457422433755271),(326,900805695502098460),(327,68010121084113462272213138),(328,117108525670534),(329,89464311009554755215458329),(330,1040455223410835663),(331,1035927981128999046),(332,70126147105808735958007961),(334,16980295801),(335,136899466231862),(337,8301967182756507279510),(338,1013431975909269663),(343,123709487833245),(344,31133566403653505653219348),(346,107598678099293235598630980),(347,1108003719927685143),(348,42041825406505010794623995483117600920),(349,10604191774),(350,123709488226457),(354,2454463747326441646688199405412374),(355,15101190304),(356,1572985),(357,876598),(358,123708951240857),(360,123709957873821),(361,93091014645392451370721300),(362,307041168638452088749129244700),(366,9150539907249797234761),(368,89464680084040121072164881),(369,102266259734690),(370,963857185367072791),(371,138551418593404),(372,12138371980050819481620),(373,31133566480215799031472153),(375,307042983687519092713074475045),(376,14610330271413866733609),(379,8781695141208259223750),(380,1121518367436087494),(381,851279296895164548),(382,5131707151779376492692357985239048),(386,56494542842844045061542538519756570630),(388,2454463750953809558968432324673544),(389,12214804534),(390,31133566376633007601950745),(393,108203214796074095909396553),(394,139104060186785),(395,869298093920936096),(396,626465065425896260254897348744),(397,6896781871368011104488712401494036),(399,139101979812013),(402,1396146124611641369),(405,31133566480215799031472148),(406,9261301476626448179405),(409,1121518367436087458),(412,16711606369),(414,1121519466880434272),(416,138555176132704),(417,869296994543542434),(418,869296994543485073),(420,7895909108658213396501),(421,900803496478711893),(422,16711606324),(423,14362869846),(427,725166958697775132),(430,139103590523068),(431,20106967047813607907172984244184227860),(432,139104999710881),(433,11363577191111498047513),(436,1139547059529613432),(437,1387141674136010772),(438,138555177042016),(441,138552828133500),(442,138555176222816),(443,16644751446),(445,139102583201877),(447,1117002664724045849),(448,9335160511064878801074),(450,9334921800490532733085),(451,107598382910852910686052425),(455,1121513960731312182),(456,2454463750954141532807764686045201),(457,1117010368754556953),(459,5829873724570430832665),(460,1139528367697362984),(462,217895582757038166813528195080),(463,13134545706772720951337),(465,105562780344361),(466,732920956632160204818661842982),(468,1013428127551463569),(472,12953264180),(474,257518126937652015980712460305),(477,84628054238687739957616648),(482,869299742987010207),(483,138555177050177),(484,1116992774421545013),(486,34730280319139297086324912641604313245),(493,13134590742770001485897),(494,13872496536165005320245),(496,8120885333),(498,1121513967912140824),(503,16711688244),(505,16979435581),(506,139105000005837),(512,1139536064413335652),(520,16644882534),(522,92367298945064),(523,123709957972169),(527,126456723021926),(530,11437512780696078639145),(534,1139516821281816738),(535,153824911597242194311795372549936297156616),(536,2292169803339871679418341884330001),(540,105015575683230),(543,841829755338013664344149499929),(546,1121523861839069224),(555,1013431975841890449),(556,292180448775620523464566497305),(557,15435874369),(558,32039670540121858879045636),(560,887298196832829572),(561,14094316842109130096702),(562,1031444175865422030),(566,11363649242107861958661),(574,117112082899145),(582,1031444175731146949),(585,71637415128354257066598598),(592,70126220933327874010955926),(594,12027664488512367419398),(601,1117018059967373385),(603,130307430326444),(606,68010121061591063337304088),(607,1035941177416278150),(611,11437445230550093045801),(614,107598235323386772274356229),(616,125908511531209),(629,76471679389618445088997536),(630,16846364904),(636,15053020595190753755202),(643,119860593524899),(651,881448370657337264750505599044),(661,1067476821644779680),(664,32702415028987521927355516847590045967915260461060),(665,11363433064927097757716),(681,123709957595293),(707,1139548157497426082),(709,12544200349672429617172),(720,93091567993669817861308421),(732,122060220711062),(735,1013428127551529110),(741,84628054328779523714351121),(742,1607818055877165076),(756,123709957873823),(757,15033172033),(760,968391031162069127),(761,1108007568822427798),(771,68009715161149554038136982),(780,8523332621290513662121),(781,262472608284849956897687650308),(786,136905708314825),(788,56494340006368608151984496294695583748),(790,981897982156013608),(802,14295908485),(814,13208377720165559099433),(816,11363716799951167463444),(818,102762421305909871135760404),(820,11363649242107862130708),(824,107598678058758090038738980),(845,1612350795918647366),(847,14295670931),(871,819741999438700567),(875,8265100695865148883040),(887,1026937827123364040),(889,136896714375192),(891,15436906723),(892,2150098843603716468584700197396484),(895,881448370989392170525762625604),(898,14610379814311725465644),(902,130307430383788),(903,138554371571884),(912,16040902862),(915,1116985076765614133),(936,1031441426146336915),(979,14430150677),(981,139101979844796),(983,8264952076524132671509),(1013,15906668685),(1022,1769950938648330244),(1023,1787965337157812228),(1025,126033542186047456325828627),(1031,3514653),(1032,3547445),(1034,9150485859658302169097),(1038,810733705034899477),(1043,16711868521),(1047,3514649),(1048,3547417),(1053,3514655),(1068,3481897),(1069,3547433),(1072,1783483730447679532),(1077,16644833376),(1087,1391648022676807718),(1091,3547447),(1092,126033763704625420093005844),(1095,68010121061591063874240552),(1101,160950945671151468505186172948),(1114,3481929),(1121,130568490055422470280331314),(1137,74962182511230070920511590),(1152,3481957),(1157,3137895),(1158,3481959),(1170,124826092412252981700476978),(1182,117111478526085),(1184,15348087403687419478024),(1188,7932955736241568268438),(1189,10201571352),(1192,684626311486185496),(1202,257522057164172478927826354196),(1216,1108003719121903763),(1237,136352327729265),(1242,16644571256),(1254,900803498021822473),(1268,16913072200),(1274,16913268832),(1276,8744783615018199654548),(1277,419247152002633912475140212974032112369668),(1283,1117012568181407864),(1286,299617156656059775173943246868),(1296,2064505),(1373,262470492037476332793527459884),(1374,125357748330601),(1378,1116972980930379896),(1402,981902380337037398),(1409,1008926177124515936),(1434,3416421),(1438,11363577188362450542617),(1442,3383607),(1444,2393542229418190921537392270819348),(1446,3456759802112509794809503356636015011421011972),(1448,1139534415481462938),(1453,16846069908),(1455,11437512784544503603222),(1459,84627943612266493228793864),(1465,262470492037476332793191841836),(1469,9150310206077084893214),(1470,1112516666678870180),(1478,3416405),(1479,8597047495454515265576),(1481,8707894651363880632489),(1484,65974992961560),(1485,136353804632183),(1487,1013428127148531847),(1490,11363739315200122454036),(1492,10201341976),(1493,139104999710901),(1494,3088693),(1499,3416373),(1504,6896306497859711949325325142630420),(1506,9076766473647195152519),(1514,3383655),(1517,15033376864),(1519,16643981377),(1520,102762974708232081482604564),(1523,12886278184),(1529,1040445326731427912),(1543,1040455223679312073),(1546,13872496543862660726837),(1549,11437512784544503603238),(1550,8191210140077483212833),(1552,1139534414541717664),(1557,8412616123095850721344),(1560,100067437764742),(1569,11363577185613537116185),(1574,2924873),(1575,13422567496),(1576,11363577184513824161817),(1577,26599504225741491178561561),(1579,29319698135447938820988953),(1584,93695551328666361425813529),(1585,26598766355970296392130568),(1587,16912449633),(1588,1396146123605008409),(1604,9334921792243591536797),(1607,1572961),(1615,125908376780933),(1619,16711360609),(1620,109964048703560),(1629,16913465464),(1631,2292130184724220264900957787332628),(1632,89464347903039054343880729),(1633,89464679944432381115809817),(1639,138555109081201),(1640,16644022392),(1641,900799095143538729),(1648,33551491928950896100589612),(1649,118210789040275),(1653,2150190453584585897409895756611588),(1658,17281748995341499459303909360840900616),(1660,14647012062339038109700),(1662,886400735277397600362601693191),(1664,123708817088672),(1666,1013428127618302111),(1667,123709756727456),(1668,14228103252),(1669,10604224542),(1676,10201538584),(1679,108203214796074646000910374),(1684,1013430327111630998),(1689,12214345782),(1690,79169199677481),(1691,1572989),(1693,139104060145787),(1695,227807566732794247322431291400),(1698,954842291477291049),(1700,10201079832),(1709,1117019159479066735),(1715,1130533264211607716),(1716,1139540463466348708),(1719,16712007895),(1721,1835073),(1728,84931208287543697500405808),(1729,16913006716),(1732,1117018059497611305),(1737,886400735277397602011667947561),(1740,26599504225741491111436313),(1741,7261716721353962852075719434764389),(1743,4300366067002634613973448747712537),(1745,93696104730988573316341785),(1749,7822320299543273734169),(1750,1117009261793714201),(1754,89767096033440752204529702),(1757,954848886466486293),(1770,812120101089506725772310945817),(1777,15680200863405396246536),(1778,2109588490735310581555671108583432),(1780,122060220710935),(1782,13134604256868827963460),(1783,93696104699460626340372505),(1786,968389382095954055),(1787,886400735277397600362400391175),(1790,11363577191111095369757),(1796,13208332683068297371689),(1797,122060219670551),(1798,26598397344524330000916488),(1799,118211795853513),(1800,2031713),(1803,2941239),(1804,217896187293743957622208512008),(1805,117111478493317),(1806,14430150804),(1811,14227873876),(1812,2064481),(1815,108202698242201285109932073),(1833,1013428127551529120),(1834,1013423729102028959),(1835,138549740314664),(1836,11275280424),(1838,9076811512392851906713),(1841,609136020496080754009288392838),(1845,123156577525800),(1848,1108003720128938134),(1853,14430150852),(1855,125908377288905),(1856,812122821762932697843544301585),(1862,123709488226505),(1874,15101313057),(1881,123709487841439),(1882,139102516814029),(1884,119687567270473414545522717),(1885,93091568137790504300855325),(1888,139104060186781),(1889,139104999710877),(1890,14430150789),(1892,1031441426750709908),(1896,841827035254919523731119710245),(1899,2150190453584401461496005454520324),(1900,1108003719927685270),(1905,93696104730988573517668377),(1928,108203399286036679835312166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695509 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8940388eb31481 0x3954033888e80e3 0x19e1128071147a 0x11f420b85750c7d) (w 0x1052038c0670c5a 0x1de52580738fae 0x26e3c9857501e1 0x1de04d80771481)) (q (w 0x1c40d881a71cad 0x395a038ca4b00ee 0xecc1df86e50572 0x1cc52084450f26) (w 0x1c4525800d13e6 0x5fc7468daa80e3 0x1ce1d4895b03f6 0x1f143d284630659))) (q (q (w 0x2cf41f380730c5a 0x221c5db882f129e 0x3b8c0858881110a 0x261421380e50286) (w 0xe6401b8a35050a 0x19c4e88a4f0016 0x1c4c3c28071147e 0x1f5c525800d148e)) (q (w 0x19e5258e6b1496 0x5ca038c78306bd 0x3142039c7830286 0x20443a6874b1782) (w 0x42c4998b8d1272 0x26e241829880ef 0x2932050c06717cd 0x4ba050c0a11cb2)))) (q (q (q (w 0xebc03640a786ca 0x3061b283c28173 0x3ca06bc36504d5 0x1a7c03640e586ca) (w 0x3f6092806c81e7 0x1b2081cbab00d9 0xd9404f41098256 0x4961b28d9e813f)) (q (w 0x2072094c3650f5d 0x2c4036412b86ca 0x39e1b280e68163 0xbea06fc36501bd) (w 0xd94066412d86ca 0x4be1b281aa819b 0x1b209dc16300d9 0xd9404d406d85ce))) (q (q (w 0x11dc5f0846c8137 0x163c3a78c50829b 0x2b8a015c02d0056 0x3aea016cae9001a) (w 0x1ec1dd414f86a2 0xe3421286f882a3 0x1d2c346416386a2 0x5ec0da880282cb)) (q (w 0x7ac1788cf90ffe 0x1b64566807f1986 0x1a343a586590cfe 0x94457b86b10e26) (w 0xd445548af30496 0x10ec1c782770f1a 0x3457883bd1482 0x216444083ef07d6))))) (q (q (q (q (w 0x22144178883121a 0x1cdc3588d1e82cf 0x59c149837101f6 0x3457882770f1a) (w 0xe3c1a8866915de 0xef452083ef0876 0x59e441890d10b2 0x1ac43898db50555)) (q (w 0x1d41b8873715ee 0x2bc413b878d04a2 0x10ec1c78351001a 0x5be1de8a4107de) (w 0x2bcc1f5816702c5 0x2bc413b878d1552 0x10ec1c78533001a 0x5bc1de8a4107de))) (q (q (w 0x5be3f18aec82cf 0xb420b2c1650b19 0x1f8c3e98aed0c2e 0xdbc1b882d507a2) (w 0x24344a7868d0e6e 0xd445798883110e 0x6cc3dc82770f1a 0x8e418387c50f4a)) (q (w 0x2bdc38986b11426 0x1f2437d803115de 0xe3c1de8a4107de 0x10240068af10876) (w 0x85c303816e82e7 0xe3420989e10272 0x5be1a88c1b1bde 0x3e4085821915b9)))) (q (q (q (w 0x2bdc57a816f02e6 0xc457782390e0e 0x1f243e286fb0f66 0x9dc3c683ef1426) (w 0xef4520843b071e 0x5be204800d15e2 0xd2456e8b5b1d85 0xfbc0b880f90216)) (q (w 0x1f1433a84ec82e7 0xac457781758f92 0xe3c1f7835102e6 0x11a41de8a410876) (w 0x347a0bbc00d15e2 0x5dc1f3836f0e6e 0x2edc4868af70d62 0x9dc3c688811106))) (q (q (w 0xe3c1f7835102e6 0x2bc41de8a410876 0x1d40b14177801a 0x1d615482ab066a) (w 0x57c1b5887910b2 0x2aa457983e70842 0xe340a3813d1836 0x1ac413b878d02ee)) (q (w 0xfbc1a8817315ee 0x34578843b071e 0x2bbc0ba83bd1482 0xd4423481730562) (w 0x2bc41de8a4107de 0x5ce21d838f001a 0x1a3439b816706dd 0xd2457b86b10e26)))))) (q (q (q (q (q (w 0x2edc486816f137a 0xd440b888811106 0xe3c13b878d07de 0x2bc41de8a410876) (w 0xdaa0bac173001a 0x5bc4de834902ce 0x10840af817302e2 0x2aa4579813d1836)) (q (w 0xd440ba838d028e 0x290413b878d07de 0xe3c0068af1077a 0x1ac403a41678876) (w 0x21e442c829301f6 0x4f40a3815f02ce 0x5d460d838d0842 0xfbc1a88aa915e6))) (q (q (w 0x10ec1c782770f1a 0x3457883bd1482 0x386070838c80eb 0x2bdc03a87d715f5) (w 0x3ee08385a080eb 0x93460d842102c5 0x2164149810784a2 0x57e4398879168a)) (q (w 0x58e61082c701fd 0x3c42043c55b010d 0x48c64f41678e7a 0x5be3ee80048247) (w 0x2c1d384c3165e 0x191456241738faa 0xe9c2ba8df502e6 0x7c70780aa82e7)))) (q (q (q (w 0x19420b9c1730157 0x5d63268565046e 0x24f470d80170c62 0x15d43cd80f104ae) (w 0x37d40e68e0f02e6 0x104200bc0ab0aea 0x303c3188a1f0666 0x15d423e8e8d01fe)) (q (w 0x5ce5108cce8157 0x11c0104177800a 0x29c2df85b9003e 0x15d43a9864501be) (w 0xf4667401f9c1e 0x11e59587e5153a 0x5b406e81a30b79 0x17f206ec0f1043a))) (q (q (w 0x16fc12385070c62 0x3743a9816d08c2 0x16fc694801c81e3 0x130c0bb401d8962) (w 0xf7c25b87c702ea 0x3fa0b6c1a905b6 0x16d40b685fd1d1a 0x19142ca80f1003a)) (q (w 0x15d406e87530f26 0x5e707801709a2 0x84318801f0be5 0x6407980e90b7e) (w 0x19140e640199c1e 0x6400b8b9f0aea 0x11840ae801c802f 0x386c08b80010b2a))))) (q (q (q (q (w 0x383c055857502e2 0x11c16882c88003 0x742da811b127a 0x400b87931c1e) (w 0x5c08d893d039a 0x8740e640198002 0x5c49e811b0032 0x165c70785750002)) (q (w 0x1454d40018aea 0xe243a68e2e802f 0xa74016401997aa 0x7e042802c803b) (w 0xc2a010c00303ad 0x2e3418d40478016 0xf92055c779176e 0x21fc6fe40dd80ea))) (q (q (w 0x2be2074c27706a2 0x46e1a780f181ba 0xdda0aec45d087d 0x1c57c416d80ea) (w 0x140b9829d02eb 0x13bc36c85750986 0x5424187510122 0x120c27786d9048a)) (q (w 0x542ba87510122 0x26c36c8cba800b 0x98428e870e8123 0x1d8424182651726) (w 0x27ea048c091000a 0x934128874d00b2 0x73a02cc36b06de 0x15dc00a8005051e)))) (q (q (q (w 0x46a002c0910ea2 0x26e14e8091800e 0x2c1a002c0050aea 0x1407e41739c22) (w 0xb9453b40059cfe 0x4c457c40fd8d9e 0x15e42bb80b28263 0x18e03180648167)) (q (w 0x196137827711c5 0x12fa0bbc10b0b95 0x1be3c9806f0442 0x16dc326832d007d) (w 0x1f6c010403f8eba 0x34281806e8043 0x446088814c80df 0x5365c68ed10491))) (q (q (w 0x5e61ee8bad1749 0x24e40fa88870455 0xf740bc8071141a 0x3fa0bdc3510286) (w 0x14166817d834e 0x46a002c2331a02 0x77a08dc00306f6 0x2652002c11b000a)) (q (w 0x12f2002c005000e 0x26620c3c2851ca6 0x8c03381b90656 0x264c09587dd1346) (w 0xdc0c3822f0002 0x10ec2618017000a 0x61e68c89a280cf 0x1401b806707de))))))) (q (q (q (q (q (q (w 0x266c006818680cf 0x16002803700ce 0x16c00d80130131 0x6e257875d015a) (w 0x2c4c192823f1101 0x40c085810d16f6 0x28435180690036 0x186400f849309ce)) (q (w 0xe0c0068683095e 0x5c43c4843b0c82 0x157c37d8001000a 0x8d40f9851f0e0e) (w 0x324193401b9a02 0x2b4171806100b6 0x114c22687c50f6a 0xb0400a823508a2))) (q (q (w 0x41c1849309ce 0x157c28f831f028a 0x6c27d87211a02 0x1f746ad401f8e0e) (w 0x27c05c405b8fa6 0x5c4049803d01ee 0x16a01ec001000a 0x2c4c2138d9b1216)) (q (w 0x1a8c3ee878916f6 0x1ed40d6803d09de 0xa14320875f0f4a 0x8bc28f8707028a) (w 0x185c21d80171a02 0x7c2d885b30036 0x130c011855f0c9a 0x1a9470b8d9a807b)))) (q (q (q (w 0x2c4c58d84271b46 0x40c1a887dd16f6 0x1e243208023007a 0x5c3838d01000a) (w 0x7c00d843b0986 0x25bc29980b48047 0x7dc41d8b0d1382 0x368c4408885176e)) (q (w 0xe0c0048143084e 0x279201ec3510f12 0x36ec01e89e70062 0x1ac402b8d88807b) (w 0x113419340578d46 0x15c01e80b108a6 0x32401180a1052e 0x6c390801f0962))) (q (q (w 0x8d400a80170c2e 0xc7c383864d045e 0x14242af81451a02 0x10ec3dc838309f6) (w 0x1bec00080050986 0x4e00980d08037 0x394a00dc01b01d5 0x340200fc01b062a)) (q (w 0x6c00f808d062a 0x14003816c8037 0x305403240058036 0xc9c19f80a1006a) (w 0x2d1449b838d04de 0x2d24414882f0826 0x5400dc2e302fe 0x1c243da8b9b0726))))) (q (q (q (q (w 0x1f243e28095036e 0x151429f80fd08a2 0x141c186350a8e 0xb1c11281f306a2) (w 0x2e6c1c9801a803f 0x2540db87090f6a 0x141c187c90f8a 0x3f4228801506a2)) (q (w 0x6e11281f30706 0x3b14011c0df0b71 0x14f429d85370036 0x8bc166801f0c9a) (w 0xd8200dc0f9058e 0x6c377801f8eba 0x6e16384fb000a 0xb1c00d801f0b2d))) (q (q (w 0x165c29b80228037 0x3b142ba82d10c9a 0x6c00389950c6a 0xdc14e401b859a) (w 0x54c0a7401f9a32 0x8e237897d0256 0x2f541c68e0b0d21 0x1c4c1568855168a)) (q (w 0x1e3431a89a112a2 0x1a8c006899b04ee 0xea44e687930f46 0x49c4d18b99000a) (w 0x7c00d83510876 0xf401b8090807b 0x74c565401f803e 0x3741de80030142)))) (q (q (q (w 0x7c00d800506d2 0x4e411282a2807b 0x131c1c689df0826 0x330c42a8b45064a) (w 0x1e341a88ae71a8a 0x18d42f4405784ee 0xcec7528cbe80b7 0x37ba030c95513d6)) (q (w 0x16c0308143013a 0xd4402b810b0bba 0x9dc1d486350f1a 0x1860838c4280af) (w 0x215c42a8bb7168a 0x2b2c56a8cd3055a 0x2844e6827700ae 0x241de83a901b2))) (q (q (w 0x5c400d80050706 0x15e3c68683003e 0x1f1434487a51185 0x135c74083e70b02) (w 0x2e3445a8b3d060a 0x20ac4168831176e 0x42c3bc878d06a2 0x1962ab827d0d5e)) (q (w 0x272411c84330c0d 0x1940c083bb0272 0x2b642938979102a 0xdfc0858b23145a) (w 0x7c002801b15d2 0x19045bd89ed1656 0x19045bd84570876 0x115c4bc40658876)))))) (q (q (q (q (q (w 0x19e62981f303f6 0xbb428886031575 0x310c18283891d02 0x2e345a288b5167a) (w 0x20ac414882d176e 0x2410281510506 0x1de43c683510706 0xc9a046c6af0216)) (q (w 0x8e418b833f0866 0x14ec04689c90812 0x2cac03286530a7a 0x2c8c5168ad90a4e) (w 0x19045bd845712f2 0xdfc03389ed0876 0x7c0b883c915d2 0x15c002801b0706))) (q (q (w 0x279201ec03d0c6a 0xef4050805b0336 0x10045708b1315a2 0x7c00d8005007a) (w 0x66c02d89e6807b 0x2bc456983bd0142 0xc00f8005001a 0x7c0b8872680af)) (q (w 0x1c7c61884ea80b7 0x78434b869d078a 0x2dec02d82890da2 0x1e5c25a806713da) (w 0x2c6c1bf86350cbe 0x15c1b48a2d1626 0x19041c1803d005a 0x7c00d80050876)))) (q (q (q (w 0x1aec09c8430807b 0xacc59589790942 0x2caa02bc347057e 0x163c08c845d07b6) (w 0x2e3459a882f0222 0x149c4408885176e 0x11bc0858b230eee 0x17043ae858680b7)) (q (w 0x11542098b5f0272 0x2dec02d8789085a 0x15c3cb843b0c82 0x5540508a2d096a) (w 0xdfc31a810b08de 0xda40028ad915d2 0x19600f803d0036 0x1c7c14384330435))) (q (q (w 0xdfc25a805700ca 0x11bc08583690c6a 0x2ba40aa80a113da 0x1456c803d0036) (w 0x5840d74057803e 0x10b4063860703da 0x140c22a838507fa 0x1243e440658c6a)) (q (w 0x198c27d8065089e 0x10ec3208b7b06d2 0xf400d8a2d13da 0x136462682b48093) (w 0x194c3e4854b0df6 0x2cac37082c300d2 0x259412587770cc6 0x1aa4237810b0cb6))))) (q (q (q (q (w 0x112c22480571636 0xe2413781550142 0x1e24024841306a2 0x10ec3208b7b00b6) (w 0x2ba40028ad906fe 0xda431a801f007a 0xdfc31a80670036 0x6c002836915d2)) (q (w 0xef40504049803e 0x15a02dc15500af 0x16c016806782b6 0x50c024803d0036) (w 0xbac569408d803e 0x345658051147a 0x4e420982a28123 0xef4050815b061a))) (q (q (w 0x23401689df044a 0xf4024809100b6 0xf600f801b000a 0x12601e801b0109) (w 0x16e31c822508ad 0x32241e483430799 0x194c38482df0866 0x192046cec10472)) (q (w 0x1c243da83c50686 0xf9c3e487c50792 0xd441c186c5141a 0x179c3c1879d02e2) (w 0x124085803d06f6 0xbdc0ed4093803e 0x1ec10283090d46 0x157429d853712ee)))) (q (q (q (w 0x18d42f38653138e 0x141c1808d0126 0x1db43c1879d02e2 0xdec31a801f0216) (w 0x5415d803d0092 0xe444f5407b807a 0x8d4112809392aa 0x1db43c1807b03e6)) (q (w 0x7c024810b007a 0x37b428b815c80f7 0x11bc03b8259029a 0x2564998b35171a) (w 0x25404cc7dd1621 0x5e449c88310232 0x1e0c1a88083141a 0x1ec08585e70eda))) (q (q (w 0xf40248527003e 0xf4002807b157a 0xa34143823880f7 0x12d432f81f50d3a) (w 0x540ed8c530f2e 0x1b2c3628a4b157a 0x7c2f380050d46 0x1ec01e804906f6)) (q (w 0x25cc0f98456812b 0x2540bd807300e2 0xdec085863500f6 0x10ec3dc85e70092) (w 0xf43b68783003e 0x25c2f6823a8093 0x964314866d0b02 0x51c37d8ad100ee)))))))) (q (q (q (q (q (q (q (w 0x26e41158ec1011a 0x5c429386410706 0xdec31a8a0b0f3a 0x221c0bc8351141a) (w 0x24cc59a8b8d1272 0x5ec4ee82250106 0x1db43c18ad50bbe 0x6c565810b007a)) (q (w 0x1243dc843b003e 0x16c4b34073800a 0x177c0bd89dd040a 0x42c3b6878315aa) (w 0x2b2c3dc843b003e 0x124002803d0036 0x3ae4314405b80e6 0xac09e8cf9169a))) (q (q (w 0x16c18482c5009e 0x20445c6807307d6 0x24e449982ed110e 0x240418a0d02f2) (w 0x1e0c29383510706 0xf42ef8ad50eda 0x140248acb0216 0x192015c01f0036)) (q (w 0x78434e83c51862 0x1e5c5f9865f0512 0x1e7411281db006a 0xd655e86a31416) (w 0x8bc0fd805f0ca5 0xd44ee812518a6 0xdec2ef86350056 0xf40248acb0006)))) (q (q (q (w 0x141c1801b003e 0x7e3ee80168037 0x2b34413816f15b1 0x2af2015c0050006) (w 0x2b342ba8285026a 0x14406c4035800e 0xd601a8ad9001a 0x1401a802b1595)) (q (w 0x3d43e4402b8036 0xd632f826d0e0e 0xf65a880e50701 0x1e5c01e803501fd) (w 0xe0c55e81db0cbe 0x126351801b000a 0x1acc024837b0039 0x1c57b401d8056))) (q (q (w 0xa140738abc8093 0x1b1400e8049006e 0x76015801b000a 0x197c01e8035140d) (w 0x2cac3578b1b0f2e 0xac00e86a30706 0xef406c40358036 0x1aec589403d801a)) (q (w 0x1401e8b2b006a 0xf2015c01d0056 0x740158175000a 0x1e742ed82dc803b) (w 0xac1a58aca8057 0x11bc03b866c8057 0x24cc59a89dd13ca 0x28342f3801e806b))))) (q (q (q (q (w 0x3fc3d583e71a32 0x15d42cb828501f2 0x6c1a8843b1cf6 0x7e14e8783003a) (w 0x7e00f800701e1 0x7c14280e7026d 0x314a00fc01b000a 0xf656c8ae91b5a)) (q (w 0x1e8c228835d0dc9 0x1260068793077a 0x13e0f9803d16f5 0x1421d86410092) (w 0x3fc037804e80a3 0x1421d864100a2 0x4fc386404f8036 0x1ecc07f40518fd6))) (q (q (w 0x144383805b8f8a 0x60422a80690872 0x20bc1a38ec10812 0x28444289791392) (w 0x66c19281fb03ea 0x36b40858143007a 0xe0c56c8ae913da 0x7c027801b000a)) (q (w 0x4c25f8040807b 0x146c6b4812d0022 0x1b9461087070cae 0xa141de87a301fe) (w 0xe0c01e800d0f26 0x7c027801b000a 0x7c02786508023 0x53a008c0110c6e)))) (q (q (q (w 0x131c4be8881176e 0x308421383e70812 0x2e6407f897f0092 0xa140a287791336) (w 0x444d18993001a 0x7c00d80050876 0x10240a7897c8023 0x3e4332401387ce)) (q (w 0x19b43a5822f13f2 0x1c1c4cc846f0046 0x2cd45c687c90df6 0x264c00989911266) (w 0xac3cf89391022 0x743c18005003e 0x264c009805b0eda 0x1e7c49c88110036))) (q (q (w 0x1e0c002801f0056 0x262009c01d0eda 0x1f2437d866d0e0e 0x24e44088b3d07ce) (w 0x2e34085858f0e96 0x1e0c3cf8933166a 0x6c02d801d0eda 0x4c4088b3d07ce)) (q (w 0x7c015879f1272 0x743b68783000a 0x6c02d40238022 0x20440098b3d07ce) (w 0x7c015879f1272 0x743b68783000a 0xa944f2403d8022 0x1c1c28e83250076)))))) (q (q (q (q (q (w 0x221c2cf803d0f92 0x20440098b3d07ce 0x7c015879f1272 0x743b68783000a) (w 0x14ac3e4403b8022 0xf6112863702fa 0xd42378ad502f5 0x42c4998b350cda)) (q (w 0x1e0c3cf80770cc6 0x19ac01140358eda 0xec331803d006a 0x1ee46218b3d07ce) (w 0x24e4408801b0876 0x1400f802b0f3e 0x4c00e876d0f06 0x7c00880850022))) (q (q (w 0xdec03a8af88023 0x7c00881270006 0xe00f801103be 0x8cc3e287b302c5) (w 0x46c0ef40118006 0x2f2009c003006e 0x2cc1a28597022e 0x3ad42b380af01fe)) (q (w 0x4c06d86570246 0x441fe8409085a 0x6c00a80030466 0x461d88003800a) (w 0x4e00183ef0239 0x1ecc133822502c5 0x2e200dc0030206 0x9cc0c1401d8006)))) (q (q (q (w 0x3f40f481f5084e 0x26f44f086cb00fe 0xe0c566899501e2 0xc0848011000a) (w 0x7405080070036 0x874230401b8026 0x39ec76287ab01e6 0x1d4c3ae80150036)) (q (w 0xc13380130206 0x18d414a803e8027 0x268a00dc75d0ea6 0x10ba00ec34b06fe) (w 0x13423781430966 0x2b645958979102a 0x7458989a313da 0x1c404989dc803f))) (q (q (w 0x1f7410840238f06 0x2af468c876b0046 0x89407f8707003e 0x58c0f9822f046a) (w 0x140088013003a 0x6c00182670f92 0xc1f780050206 0xfbc1b44005850a)) (q (w 0x4c2bf800506f6 0x109c5a440038006 0x463c481ff0286 0x5ac14584351291) (w 0x1646758cfc8027 0x1d341a9835504a2 0x1adc1b7836b0e86 0x7e3548386803b))))) (q (q (q (q (w 0xa6c21d83830181 0xc0058a768047 0x3e00780a08057 0xd631e863b1605) (w 0xee10381f912fd 0xee01d839712f9 0x315a01ac6370069 0x1de40a7403d8bb2)) (q (w 0x13607780ec8083 0xa0a027c5dd02ed 0x1aac01440518f1a 0x16600080cc8053) (w 0x28201fc753007d 0x1b6c050405b8782 0x19636f80a080bf 0x35a034c3ab0141))) (q (q (w 0xa6c37240718536 0x1d614d80c080e7 0x19ec33f82ff00e1 0x266c1df8a9480ef) (w 0x50c0ad407b801a 0x37d45e28a7913c6 0x1e8c039805a8107 0x398c7384085801a)) (q (w 0x24e19580be811b 0x2bf204ac00d15fe 0x1e4c56780950c4a 0x17740b8822715da) (w 0x42c2ef8b071522 0x177c5838a9100ae 0x2a442ef8b0707de 0x21ac1f78a90812b)))) (q (q (q (w 0x2663ee8b06812f 0x1f5c5848625034d 0x2c145ed8b070f26 0x4e40ad8afc813b) (w 0x2bfc76c862514f2 0x343c983a700ae 0x383c58180991522 0x2b7c2ba8b05013a)) (q (w 0x19a04cc097012a 0x1dc02b40678296 0x1b647648b7d008a 0x29e40338afd0906) (w 0x25c3aa87570f2a 0x3457f809515be 0x26457685d5160e 0x189458340459522))) (q (q (w 0x19c05f40778baa 0x2bfc022807715fa 0x2bb42ea8b07001a 0x11604b8a910132) (w 0xe9c53c80330525 0x2c1c0068aff04a6 0x15c57e8acf0bce 0xce56785e7160e)) (q (w 0x18f43e9842713c5 0x59c24a82f90c2e 0x221c486894f01a6 0x3b6409c838d1106) (w 0x29e4232827706a2 0x1e8c1d3808b00be 0x2c14357871313ea 0x15d457f87850066))))))) (q (q (q (q (q (q (w 0x2c1c576800d0f26 0x11456785e70ba6 0x2a4404a8adf012e 0x265c1df886a8067) (w 0x232019ca910066 0x35cc01940458aea 0x167c1df833c80cf 0x2361f6866080ef)) (q (w 0x38742de84b10dad 0x2bb43c9857502ae 0x1340e3407780ee 0x383c70e81cd1302) (w 0x2bfc50b85750106 0x265c00686f715fa 0x72c177407780ee 0x20e32d801f0ce2))) (q (q (w 0x29d204ac7df17b5 0x25e54680030016 0x2541648003008d 0x2560aa8b10808f) (w 0x288204cc1d31501 0x11d437f4047808e 0x27e08089fa813b 0x2ea050c3510151)) (q (w 0x240404140a988ee 0x222443c88b31212 0x20e237877906de 0x132056c6411ae5) (w 0x383c26880ff0dee 0x4bc05380451db2 0xe7a022c57501be 0x1c2026c2530b9a)))) (q (q (q (w 0x19140224071881e 0x1e4c00685751c3a 0x29e1068afe808b 0x1d4232853f0be1) (w 0x346b780730116 0x1de2688076815f 0x15d432287930002 0xccc70e8291015e)) (q (w 0x2be0c880150876 0x2be05781d90321 0x2c63c9805f0f45 0x64405880591ae5) (w 0xe43f380af00b6 0x1c1c07f40af8fce 0xf9c3e287c90036 0x218413c809f0037))) (q (q (w 0x2edc42c83631982 0x20ac416824d04a2 0xc1c2ee804f076a 0x1de40dc823915ae) (w 0x1e4c3d186a3050a 0x12c4bb8abf1a6a 0x94c17e404f802a 0x268403c804f1622)) (q (w 0x1e8c351897704c6 0xb2c0258d350f26 0x27e21d80750706 0x1c46b340b38fca) (w 0x1c1c1fa851b1842 0x21c07f8085023e 0x2cc1148115057a 0x1c615782850f26))))) (q (q (q (q (w 0x2b5c3c685dd08b1 0x2164d089eb1502 0x212048c09114e5 0x16c03480650fca) (w 0x35cc3d182af00e2 0x1e4c00687e7014e 0x29e3f38039015e 0x2be2ae856301fd)) (q (w 0x161a059c0450321 0x1d9406580630026 0x16ec2dc80870eba 0x3431b81690c9a) (w 0x4e00a82850f26 0x1d3476b8ce10d19 0x2edc5ea8dfd06c6 0x934128882b1052))) (q (q (w 0x177403f8269030a 0x1c140cc40638f0a 0x160c19889010282 0x13444d88791056) (w 0x2c4412982d303ee 0x10740318ad70372 0x27ac301860f07e2 0x2c6455f89a1138e)) (q (w 0x1a8c0958779001a 0xe0c16587930f46 0x10ec03a80130076 0x1f6c6b983750fca) (w 0xd442ee80828077 0x1e14301860f07e2 0x271c5408b1115ae 0x35243f280091632)))) (q (q (q (w 0x1a8c02f80650256 0x1e4c00687a300d2 0x1f9c05987db0076 0x12340c5403b814e) (w 0xaf41428e7b0002 0x17ac01c819100c7 0x7940748d328107 0x16c006845b075a)) (q (w 0x1f9c053803b0106 0x1e140af403b97be 0xca46f1408384ee 0x29e08384551106) (w 0x5a059cc8f1521 0x130c03b80b58fc6 0x15c6b7867503e2 0x191402280b31d82))) (q (q (w 0x1e4c01d85751cf6 0x10cc053837080ef 0x8e41a882770106 0xd5c03f87850812) (w 0x2c6458f89c71502 0x29e00a8009002e 0x1a8c1d3800d0fc6 0x27aa05cc7930f46)) (q (w 0x2e43f18a81007a 0x42c3048779074e 0x341d380a6807b 0x2cc01e8e26814f) (w 0x2cc02b803b00ee 0xfcc014403d8076 0x29d4014c7770062 0x5a016c02d15c2)))))) (q (q (q (q (q (w 0xe9c01687e3012a 0x2cc01e80570076 0xb65d4803b00ee 0x20a45db8bd50039) (w 0x3072018c24d1056 0x7bc0c280c70272 0x3fc01a82e3078a 0x1ed43838709105e)) (q (w 0x1f143e488850f66 0x310c4f183e7020e 0x1fc041819b167a 0x29e413b81b9159e) (w 0x4a45568b01074e 0x3457f878515be 0x2bf201ac015132e 0x3457f80350126))) (q (q (w 0xcc02b8adf0252 0xec03b80b3005a 0xce26180b4805b 0xb41b6802d1c51) (w 0x108c5b9402d82e6 0x79c0138b4907da 0x9a01ac14309f2 0x13e401a81e707ee)) (q (w 0x2c54140278286 0x18d423240358006 0x11c4067403d8c62 0x24e01a8cce80ef) (w 0xb401d8095953a 0x126401340b59656 0x7ec0a1805119ea 0x28a013c78d06a2)))) (q (q (q (w 0x2d2028cd090c22 0xfc02a40a380ae 0x36644eb40558c9a 0x2a2c2ee80550c6e) (w 0x1a402f806514da 0x18441ba82850f46 0x190402289b3151a 0x1564c58793001a)) (q (w 0x2a342ee846f0349 0x29b402c8a8b0286 0x2e3c03289d712c2 0x12c03486a300be) (w 0x19041ba87a3055e 0x15454d898b0f26 0xec01680b50146 0xfa02ac0a31a6e))) (q (q (w 0x28e32681c1010e 0x1d6c340824b0739 0x30843e0851b07ce 0x177403f87070cae) (w 0xc53980730092 0x3fc3c987a30016 0xa1400680a30c6a 0x29411a825c8093)) (q (w 0x7d402484c31a02 0x1146dd89b1012e 0x1e8c3518a811312 0x275431a80ff0f26) (w 0x3414280a30c6e 0x3082024c00b0006 0x3fc024822f0812 0x3414280a30c6a))))) (q (q (q (q (w 0x31402280508093 0x2d401d80550092 0x17740134051805a 0x2c6458f89771502) (w 0x20400487d7002e 0x252c685810b0c02 0x273473d8d09074e 0x152c043851b0a12)) (q (w 0x195c683863701fe 0x8bc168804b058e 0xec02480c500a2 0xb402a80b5001a) (w 0x14cc00d801c8013 0x20ac4148bb717aa 0x5242ee807f030a 0x262c5438a971516))) (q (q (w 0xc6200dca8d0ef2 0x7440e685bd0112 0x1a6c24a8ce3011e 0x195c0fb82371212) (w 0x21c54980ff0c9a 0x7d400d81b91d1a 0x1e4c02289b31b76 0x3454a86b11316)) (q (w 0x4c4eb82851536 0x6e320837500ea 0x177437d8d810309 0xfc54687c10216) (w 0x3454a87130666 0x7600a8a8b050a 0x6146f283e70061 0x1de408585dd0f92)))) (q (q (q (w 0xf407f8a8d0e0e 0x1cc2ab801d0c6a 0x1ac45438a971516 0xa1454d800d152a) (w 0x7603c87930f46 0x2a34549810b04b5 0x70c00e80010372 0x6c02589610746)) (q (w 0x19041ba80750026 0x3454a86b11316 0x2469b801b9536 0xb405a803b00aa) (w 0x2cac01b8cce8013 0x2401d8a9d02e6 0xefc01d80b2803b 0x2a2a013c009003a))) (q (q (w 0x21640dc82ad00fa 0x109c60d8a931106 0x1ac43c282770392 0x2d14021402d8e26) (w 0x10472e887313ae 0x1f243e083e70eba 0x3fc0148a930e0e 0x18c15e8a6d151a)) (q (w 0x1f5c1ba8285075a 0x5c403d87931536 0x26cc02d83bf0c82 0xb44eb4029877e) (w 0xabc018c9610746 0xeb45368a9b0096 0x1ec013805b0052 0x240b8801d077e))))))))) (q (q (q (q (q (q (q (w 0xba403b40098076 0x2540b9401d88e2 0x5405b40279656 0x33840178530802b) (w 0xe7c355865b0f0a 0x9e5ef80268053 0x15d476c827f0269 0x6540c98028805f)) (q (w 0x6ec0df82f5032e 0x2f54480880f0332 0x21cc43c887b08ea 0x1de4087836b009a) (w 0x127c30d402984a6 0x16346ea86490ade 0x20c45c688b511e6 0x614235882b105a))) (q (q (w 0x7600e807f1a7e 0x1634182874b1bed 0x20a42a68b8d17aa 0x61400e84c51056) (w 0x763c2807f1a7e 0x221c3c2827700c1 0x15c01340379022 0x1aec585403b991e)) (q (w 0x1cc3d1403f8d5e 0x38409c802e8083 0xd44008827713d6 0xce454040118f0a) (w 0x1fc2f187930022 0x463d3800d1632 0x83c4f580a71535 0x178c00e81ff0412)))) (q (q (q (w 0x2c7c55f800d1632 0x44573810b0ef2 0x1043f1800d0102 0x2ea4714800d0f26) (w 0x313c01380090076 0x2c402c80c28023 0x17c02c401d80ae 0x107a017c7930f46)) (q (w 0x249201dc057001a 0x11741f386fb1a76 0x2cf4189809d003e 0x20445ea89010232) (w 0x235c46688d31062 0x177432d858b0152 0x2a4c61587790216 0x3401f8a8d152e))) (q (q (w 0x7e3f2878d06a2 0x15c00f87e514d9 0x1a400e80b10076 0x4402b80090226) (w 0x20440ea401f804e 0xabc2c589c711ae 0x2c44540808508de 0x42c2ee805f00d2)) (q (w 0x2c1454d8ae70f46 0x15c00689a11632 0x2400f801d0f26 0x34da00ec011004e) (w 0x44013837500ae 0x32a456d401d803a 0x2b4200fc02f00ae 0x1e8c02f80690122))))) (q (q (q (q (w 0x2b3c4c88793003e 0x760088027003a 0x22c07082b708c9 0x29e43d1835104ee) (w 0x19c2ba8793074e 0x30c3d3800d15fe 0x7e0068aff0f0a 0x165c762803d0029)) (q (w 0x1fc4fa8575003e 0x7e01e8024802b 0xe9c69b4025804e 0x440128014805f) (w 0x1e4c020801d004e 0x56013800d003a 0xd02012c01f132d 0x26844cb802500b2))) (q (q (w 0x560138011002a 0x9dc46b891102c9 0x963bc8785006e 0x29e46b983a71521) (w 0x2b7c3898129004a 0x2ab45808aff160a 0xde006808100ce 0xee1c1800500e9)) (q (w 0x6a01ec43b0091 0x9c01e87e50f72 0x81c0558940807b 0x271a01fc10b07e2) (w 0xe9c54d803f009e 0x2b9c540810b0bba 0xec165803d1632 0x343c987a300e6)))) (q (q (q (w 0x7400a803700fe 0xde01380090022 0x23407d813d01c5 0x20c070871b0142) (w 0x1fc1a88277004a 0x177408587850ee6 0x940178a80804b 0x2c6455f8b1f15ce)) (q (w 0x2401b83750fae 0x3400e80810022 0xd0200ac015004e 0x265c1d38989000a) (w 0x4400a81131342 0x144f44015804e 0x2b3c0ac83a714e6 0x160138011002a))) (q (q (w 0x46002805b004d 0x561df8ca70185 0x764b083a30059 0x2a5410f82310061) (w 0x72012c3bf001a 0x1f4c30b8655015e 0x221c486894f02ce 0x275c21384c71106)) (q (w 0x29b413b80251d66 0x2a543c28713075a 0x1bc0068081077e 0x1401380150fca) (w 0x35cc54d40158022 0x1c44e3401d877e 0x2cb40318ae701d2 0x3458c80110fb6)))))) (q (q (q (q (q (w 0x9c00283bf1536 0x1400a801d053e 0x1946b74005804e 0x2bf2008c027000a) (w 0xdd401d8aff0342 0x3431287e30fae 0x5c00880270f26 0x29e200ac0050986)) (q (w 0x761ba8a6d0092 0x741d3801b1521 0x1f5c00b401b8066 0x9c00a801b0986) (w 0x2b400ac011000a 0x763f280148037 0x271a012c3f10051 0x27ac0fe8025013e))) (q (q (w 0x3458c89a10026 0xe40008ae7157e 0x2c1454081b91622 0x8c1658009003a) (w 0x9c0028011002a 0x68400b40098036 0x6e454982150986 0xefc02d817100f6)) (q (w 0x9c0dc80048023 0x44006845a8027 0x243f28010802b 0x4200dc027000a) (w 0x4cc14f401d8fce 0x74582800115ce 0x4400a801b1622 0x9c002800900b6)))) (q (q (q (w 0x2609880058026 0x2cac0048093160d 0x90c57c4009953a 0x2cac3f280088023) (w 0x2cbc01a8a9c8013 0x56002809a8027 0x5600a8e2913e9 0x1904002809b06e9)) (q (w 0x7600480150037 0x543eb801b0011 0xe9c04c8056802b 0x3458c8a9b0de6) (w 0x1457b87db15ae 0x1600e8009002a 0x1426187db002d 0x2a3a002c01d002a))) (q (q (w 0x25c57540098056 0x260048afa802b 0x2c52002c0470009 0x2b7a005cafd0016) (w 0x45734015802a 0x1402e400195ae 0x360c002806c802f 0x7602389b48037)) (q (w 0x74647801f0185 0x7401a8172803b 0x741f780470036 0x11c008401b800a) (w 0x319c1ba40118036 0x6c04d40118022 0x1400740118022 0x665a28018801f))))) (q (q (q (q (w 0x42000c00115ed 0x71200dc04719a2 0x34da00eca9d000a 0x1400d801107de) (w 0x6e0238b2a8023 0x2a6a00fc00507dd 0x384400287e707de 0x141a640238fc6)) (q (w 0x16002813a804b 0x268402380171655 0x9dc3c68018804f 0x2c64006801a8033) (w 0xae0118b048053 0x275a016c01f1521 0x2caa017c9ef0006 0x2caa018c0470372))) (q (q (w 0x62019c0470162 0x4e441485b9092a 0x8441038e19030a 0x154c13b8171138e) (w 0x1fc63189eb0c6e 0x177401982770102 0xac341803115ae 0x106c013801115ce)) (q (w 0x7c00d40198052 0x2b9a00cc0191536 0x2a6a010c0110042 0xf845958029803e) (w 0x2bdc010801115ce 0x1f9400cca810032 0x11c00f8b068043 0xc601180211522)))) (q (q (q (w 0x1f5c59780031355 0xc40588019008e 0x262c00b8a9c8067 0xc400280030042) (w 0xdd45974005808e 0x12546f480e0806b 0xde34686910e9a 0xe940f980af1a09)) (q (w 0x2444418885b030a 0x154c4d98105006e 0x9dc14281710c6e 0xc545807f0bba) (w 0x7d406a81c2806f 0x1fc01b89d71c1a 0x1c4c3588a8b0bba 0x2a7454a81b904ee))) (q (q (w 0x8400a80350006 0x8c0088047000a 0xc401987890032 0xd40018a9c800b) (w 0x140068021008e 0x2c6a002c0310046 0x1200aca95003e 0xdca002c0190fae)) (q (w 0x1400887d70136 0x7c03540058032 0x16002802114da 0x1401287e50035) (w 0x14023801c8023 0x1600280250022 0xaa008c04702e5 0x35cc01640198fc6))))))) (q (q (q (q (w 0x2c42008c0110032 0x1aac0074019800a 0x11c0078b2a803b 0x9dc0ee8c608043) (w 0x12c54083a312ee 0x3458c801f004a 0x7c54d841d004e 0x2bdc00880471656)) (q (w 0x200a011c9eb0042 0x1ff41ac856f0326 0x2d9c02984a51156 0x20bc2668e091b26) (w 0x22140828b35121a 0x318400088811106 0x1cc54084c30286 0x1e4c55f87a3004a))) (q (q (w 0x196c57b801f1536 0x271c002800d1632 0x27ac20e80210046 0x7c54d80270032) (w 0x3458c87850022 0x1932000c0471656 0xa143d18073010e 0x2bdc31b800d0f26)) (q (w 0x401083c7000a 0x11c595801f1536 0x3458c801d0022 0x600c80471656) (w 0x4432080070069 0x402387db000f 0x1f94000c01b0052 0x2c0018a7a8033)))) (q (q (w 0x143208b151526 0x4402380128007 0x2582005c00f0032 0x31a4170802f0242) (w 0x21c488888710b6 0x262c039865d04ee 0xa143d18a6d002a 0x7c0068793002e)) (q (w 0x190402380350026 0x400586bd0012 0x1400880190006 0x11c01280128007) (w 0x1f5c00c80110006 0x1f5c02380070002 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  intro h63 h64 h92 h108 h110 h120 h122
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z785,Z3989,Z785,Z785⟩,Z1536,Z2335⟩,⟨⟨Z163,Z3574,Z163,Z163⟩,⟨Z959,(R Z4061 u120 120),Z959,Z959⟩,Z1751,(R Z2592 u122 122)⟩,⟨⟨Z469,Z3780,Z469,Z469⟩,⟨(R u85 Z1110 85),Z4135,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1894 101),Z2766⟩,⟨⟨(R Z589 u28 28),Z3920,(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1339 u122 122),Z2122,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z4006,Z811,Z811⟩,(R u63 Z1566 63),Z2389⟩,⟨⟨(R Z270 u5 5),Z3633,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z995,Z4079,Z995,Z995⟩,Z1782,Z2646⟩,⟨⟨Z498,Z3830,Z498,Z498⟩,⟨(R u85 Z1168 85),(R Z4155 u120 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1938 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z647,(R Z3936 u120 120),Z647,Z647⟩,(R u92 Z1424 92),Z2179,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4024,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1620,Z2435⟩,⟨⟨Z335,Z3666,Z335,Z335⟩,⟨(R u92 Z1035 92),(R Z4096 u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1817,Z2662⟩,⟨⟨Z517,Z3876,Z517,Z517⟩,Z1216,(R u101 Z1996 101),(R u57 Z2921 57)⟩,⟨⟨Z698,Z3953,Z698,Z698⟩,(R u92 Z1440 92),Z2222,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,Z4042,Z922,Z922⟩,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨Z404,Z3724,Z404,Z404⟩,⟨(R u85 Z1069 85),Z4116,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1856,(R Z2694 u120 120)⟩,⟨⟨Z551,Z3903,Z551,Z551⟩,(R u121 Z1277 121),Z2050,(R u121 Z2942 121)⟩,⟨⟨Z754,Z3971,Z754,Z754⟩,(R u85 Z1490 85),Z2240,(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z790,Z3993,Z790,Z790⟩,Z1542,Z2342⟩,⟨⟨Z174,Z3589,Z174,Z174⟩,⟨Z972,Z4066,Z972,Z972⟩,Z1755,Z2610⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,⟨(R u21 Z1130 21),Z4139,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1905,Z2797⟩,⟨⟨(R u92 Z597 92),Z3924,(R u92 Z597 92),(R u92 Z597 92)⟩,(R Z1363 u28 28),Z2138,(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z816,(R Z4010 u120 120),Z816,Z816⟩,Z1574,Z2395⟩,⟨⟨Z291,Z3641,Z291,Z291⟩,⟨(R Z1011 u28 28),Z4083,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1791,Z2650⟩,⟨⟨Z503,Z3839,Z503,Z503⟩,⟨Z1182,Z4159,Z1182,Z1182⟩,(R u37 Z1959 37),(R u64 Z2868 64)⟩,⟨⟨(R Z665 u69 69),Z3941,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1428 92),Z2193,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4028,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u92 Z1633 92),Z2457⟩,⟨⟨(R Z348 u69 69),Z3690,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u21 Z1046 21),Z4100,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1828,Z2666⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,(R Z1230 u120 120),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R Z719 u110 110),Z3958,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u92 Z1444 92),Z2227,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨Z929,Z4047,Z929,Z929⟩,Z1712,Z2557⟩,⟨⟨(R u65 Z434 65),Z3747,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1078 21),Z4121,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1867,(R Z2699 u120 120)⟩,⟨⟨Z557,Z3907,Z557,Z557⟩,Z1305,Z2064,(R u57 Z2948 57)⟩,⟨⟨Z772,Z3975,Z772,Z772⟩,Z1501,Z2276,(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,Z3997,Z800,Z800⟩,Z1547,Z2348⟩,⟨⟨Z182,Z3603,Z182,Z182⟩,⟨Z982,Z4070,Z982,Z982⟩,Z1761,Z2619⟩,⟨⟨Z479,Z3792,Z479,Z479⟩,⟨(R u21 Z1141 21),(R Z4144 u120 120),(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1910 37),Z2806⟩,⟨⟨Z618,Z3928,Z618,Z618⟩,Z1367,Z2142,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z821,Z4014,Z821,Z821⟩,Z1585,Z2409⟩,⟨⟨Z305,Z3652,Z305,Z305⟩,⟨(R u92 Z1017 92),Z4087,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1800,Z2654⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,Z1193,(R u37 Z1970 37),(R u64 Z2879 64)⟩,⟨⟨(R Z670 u69 69),Z3945,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u92 Z1432 92),Z2207,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z897,Z4034,Z897,Z897⟩,(R u92 Z1644 92),(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨Z376,Z3710,Z376,Z376⟩,⟨(R u21 Z1052 21),Z4106,(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1840,Z2677⟩,⟨⟨Z531,Z3895,Z531,Z531⟩,(R u57 Z1239 57),Z2024,(R u57 Z2929 57)⟩,⟨⟨(R Z723 u110 110),Z3963,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u21 Z1449 21),Z2231,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z151,Z3560,Z151,Z151⟩,⟨Z941,Z4052,Z941,Z941⟩,Z1727,Z2565⟩,⟨⟨(R u65 Z443 65),Z3763,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1084 21),Z4126,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z565,Z3911,Z565,Z565⟩,(R Z1312 u28 28),(R u57 Z2080 57),(R u57 Z2952 57)⟩,⟨⟨Z776,Z3981,Z776,Z776⟩,Z1512,(R u37 Z2296 37),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z807,Z4001,Z807,Z807⟩,Z1559,Z2383⟩,⟨⟨Z188,Z3615,Z188,Z188⟩,⟨Z988,Z4074,Z988,Z988⟩,Z1771,Z2642⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,⟨(R u85 Z1158 85),(R Z4150 u120 120),(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u37 Z1915 37),(R u63 Z2823 63)⟩,⟨⟨(R Z640 u5 5),Z3932,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1393,(R (R Z2167 u108 108) u122 122),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z830,Z4020,Z830,Z830⟩,(R Z1605 u127 127),Z2417⟩,⟨⟨(R Z326 u5 5),Z3660,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u92 Z1026 92),Z4091,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1810,Z2658⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,Z1200,(R u101 Z1986 101),(R u57 Z2917 57)⟩,⟨⟨Z687,Z3949,Z687,Z687⟩,(R u92 Z1436 92),(R Z2218 u108 108),Z3158⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3512,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z903,Z4038,Z903,Z903⟩,(R u37 (R u1 Z1666 1) 37),Z2488⟩,⟨⟨Z399,Z3716,Z399,Z399⟩,⟨(R u85 Z1061 85),Z4111,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1844,Z2687⟩,⟨⟨Z543,Z3899,Z543,Z543⟩,(R u57 Z1251 57),Z2035,(R u121 Z2938 121)⟩,⟨⟨Z747,Z3967,Z747,Z747⟩,(R u21 Z1467 21),Z2236,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨Z158,Z3568,Z158,Z158⟩,⟨Z946,Z4056,Z946,Z946⟩,Z1734,Z2586⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨(R u85 Z1106 85),Z4130,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z574,Z3915,Z574,Z574⟩,(R u92 Z1317 92),(R u121 Z2100 121),(R u57 Z2956 57)⟩,⟨⟨Z780,Z3985,Z780,Z780⟩,Z1519,(R u101 Z2320 101),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,Z3990,Z787,Z787⟩,Z1538,Z2336⟩,⟨⟨Z164,Z3577,Z164,Z164⟩,⟨Z962,Z4062,Z962,Z962⟩,Z1752,Z2594⟩,⟨⟨Z471,Z3782,Z471,Z471⟩,⟨(R u85 Z1111 85),Z4136,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1895 101),Z2770⟩,⟨⟨(R Z590 u28 28),Z3921,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1341,Z2128,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3403,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z812,Z4007,Z812,Z812⟩,Z1570,(R u63 Z2390 63)⟩,⟨⟨(R Z272 u5 5),Z3635,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z999,Z4080,Z999,Z999⟩,Z1785,Z2647⟩,⟨⟨Z500,Z3832,Z500,Z500⟩,⟨(R u85 Z1170 85),Z4156,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1941 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z648,Z3937,Z648,Z648⟩,(R u92 Z1425 92),Z2188,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3471,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4025,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u64 Z1622 64),Z2439⟩,⟨⟨Z343,Z3668,Z343,Z343⟩,⟨Z1038,Z4097,Z1038,Z1038⟩,Z1818,Z2663⟩,⟨⟨Z518,Z3878,Z518,Z518⟩,Z1219,(R u101 Z1997 101),(R u57 Z2922 57)⟩,⟨⟨Z700,Z3954,Z700,Z700⟩,(R u92 Z1441 92),Z2224,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3522,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z923,Z4043,Z923,Z923⟩,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨Z405,Z3742,Z405,Z405⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4117,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1860,(R Z2695 u120 120)⟩,⟨⟨Z554,Z3904,Z554,Z554⟩,Z1282,Z2052,(R u121 Z2943 121)⟩,⟨⟨Z759,Z3972,Z759,Z759⟩,(R u85 Z1493 85),Z2241,(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z794,Z3994,Z794,Z794⟩,Z1544,Z2345⟩,⟨⟨Z176,Z3598,Z176,Z176⟩,⟨Z979,Z4067,Z979,Z979⟩,Z1756,Z2615⟩,⟨⟨Z475,Z3787,Z475,Z475⟩,⟨(R u21 Z1131 21),Z4141,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1906 37),Z2799⟩,⟨⟨(R u92 Z603 92),Z3925,(R u92 Z603 92),(R u92 Z603 92)⟩,(R Z1364 u28 28),Z2139,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z817,Z4011,Z817,Z817⟩,Z1580,(R u63 Z2399 63)⟩,⟨⟨(R Z296 u69 69),Z3644,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1013 u28 28),Z4084,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1796,Z2651⟩,⟨⟨Z504,Z3840,Z504,Z504⟩,⟨Z1187,(R Z4162 u120 120),Z1187,Z1187⟩,(R u37 Z1960 37),(R u64 Z2873 64)⟩,⟨⟨(R Z666 u69 69),Z3942,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 Z1429 92),Z2194,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z87,Z3495,Z87,Z87⟩,⟨Z883,(R Z4030 u120 120),Z883,Z883⟩,(R u92 Z1637 92),Z2470⟩,⟨⟨(R Z349 u69 69),Z3696,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1048 21),Z4103,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1831,Z2667⟩,⟨⟨Z522,Z3883,Z522,Z522⟩,(R Z1231 u120 120),Z2011,(R u57 Z2926 57)⟩,⟨⟨(R Z720 u110 110),Z3959,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u92 Z1445 92),Z2228,(R u64 (R u63 Z3214 63) 64)⟩⟩,⟨⟨⟨Z146,Z3546,Z146,Z146⟩,⟨Z930,Z4048,Z930,Z930⟩,Z1723,Z2560⟩,⟨⟨(R u65 Z437 65),Z3749,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1080 21),Z4122,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R Z1868 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z558,Z3908,Z558,Z558⟩,(R Z1309 u28 28),(R u57 Z2067 57),(R u57 Z2949 57)⟩,⟨⟨Z773,(R Z3977 u120 120),Z773,Z773⟩,Z1506,(R u37 Z2278 37),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,Z3998,Z801,Z801⟩,Z1553,Z2353⟩,⟨⟨Z183,Z3608,Z183,Z183⟩,⟨Z983,Z4071,Z983,Z983⟩,Z1763,Z2620⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,⟨(R u21 Z1142 21),Z4145,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1911 37),(R u63 Z2811 63)⟩,⟨⟨Z619,Z3929,Z619,Z619⟩,(R u92 Z1370 92),Z2143,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z822,Z4017,Z822,Z822⟩,Z1587,Z2412⟩,⟨⟨Z308,Z3653,Z308,Z308⟩,⟨(R u92 Z1020 92),Z4088,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1801,Z2655⟩,⟨⟨Z508,Z3859,Z508,Z508⟩,Z1194,(R u37 Z1971 37),Z2882⟩,⟨⟨Z671,Z3946,Z671,Z671⟩,(R u92 Z1433 92),Z2214,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z898,Z4035,Z898,Z898⟩,(R u92 Z1649 92),(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z377,Z3712,Z377,Z377⟩,⟨(R u21 Z1057 21),Z4107,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1841,Z2681⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,(R u57 Z1242 57),Z2028,(R u121 Z2935 121)⟩,⟨⟨Z724,Z3964,Z724,Z724⟩,(R u21 Z1452 21),Z2232,(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z152,Z3563,Z152,Z152⟩,⟨Z943,Z4053,Z943,Z943⟩,Z1728,Z2567⟩,⟨⟨(R u65 Z449 65),Z3764,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u21 Z1085 21),Z4127,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z567,Z3912,Z567,Z567⟩,Z1313,(R u57 Z2083 57),(R u57 Z2953 57)⟩,⟨⟨Z777,Z3982,Z777,Z777⟩,Z1513,(R u101 Z2313 101),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,Z4002,Z808,Z808⟩,(R u63 Z1560 63),(R u63 Z2385 63)⟩,⟨⟨Z191,Z3616,Z191,Z191⟩,⟨Z989,(R Z4075 u120 120),Z989,Z989⟩,Z1773,Z2643⟩,⟨⟨Z492,Z3825,Z492,Z492⟩,⟨(R u85 Z1159 85),Z4151,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1932 101),(R u63 Z2824 63)⟩,⟨⟨(R Z642 u5 5),Z3933,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1421 92),(R (R Z2168 u110 110) u122 122),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4021,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1606,Z2421⟩,⟨⟨Z331,Z3661,Z331,Z331⟩,⟨(R u92 Z1029 92),Z4092,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1811,Z2659⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,Z1201,(R u101 Z1987 101),(R u57 Z2918 57)⟩,⟨⟨Z694,Z3950,Z694,Z694⟩,(R u92 Z1437 92),(R Z2219 u108 108),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3515,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z906,Z4039,Z906,Z906⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57)⟩,⟨⟨Z400,Z3718,Z400,Z400⟩,⟨(R u85 Z1062 85),Z4112,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1845,Z2688⟩,⟨⟨Z545,Z3900,Z545,Z545⟩,Z1256,Z2042,(R u121 Z2939 121)⟩,⟨⟨Z748,Z3968,Z748,Z748⟩,Z1470,Z2237,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨Z159,Z3569,Z159,Z159⟩,⟨Z954,Z4057,Z954,Z954⟩,Z1735,(R Z2588 u122 122)⟩,⟨⟨Z460,Z3774,Z460,Z460⟩,⟨(R u85 Z1107 85),Z4131,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1889 101),Z2753⟩,⟨⟨(R Z586 u28 28),Z3916,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1325 92),(R u121 Z2102 121),Z2999⟩,⟨⟨Z782,Z3986,Z782,Z782⟩,Z1524,(R u101 Z2322 101),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,Z3991,Z788,Z788⟩,Z1539,Z2340⟩,⟨⟨Z172,Z3578,Z172,Z172⟩,⟨Z967,Z4063,Z967,Z967⟩,Z1753,Z2598⟩,⟨⟨Z472,Z3783,Z472,Z472⟩,⟨(R u85 Z1112 85),(R Z4137 u120 120),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1898 101),Z2777⟩,⟨⟨(R Z591 u28 28),Z3922,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1358,Z2133,(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨Z35,Z3408,Z35,Z35⟩,⟨Z813,Z4008,Z813,Z813⟩,(R u63 Z1571 63),(R u63 Z2392 63)⟩,⟨⟨Z284,Z3637,Z284,Z284⟩,⟨Z1005,Z4081,Z1005,Z1005⟩,Z1787,Z2648⟩,⟨⟨Z501,Z3833,Z501,Z501⟩,⟨(R u85 Z1171 85),Z4157,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R Z1957 u110 110),(R u64 Z2861 64)⟩,⟨⟨Z657,Z3938,Z657,Z657⟩,(R u92 Z1426 92),Z2191,Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4026,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u64 Z1626 64),(R u64 Z2443 64)⟩,⟨⟨Z344,Z3670,Z344,Z344⟩,⟨(R u21 Z1044 21),Z4098,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1819,Z2664⟩,⟨⟨Z519,Z3879,Z519,Z519⟩,Z1222,(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨Z703,Z3955,Z703,Z703⟩,(R u92 Z1442 92),Z2225,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,Z4044,Z925,Z925⟩,(R u101 (R u65 Z1703 65) 101),Z2545⟩,⟨⟨(R u1 Z408 1),Z3745,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1076,Z4119,Z1076,Z1076⟩,(R Z1865 u108 108),(R Z2696 u120 120)⟩,⟨⟨Z555,Z3905,Z555,Z555⟩,Z1288,Z2055,(R u121 Z2944 121)⟩,⟨⟨Z763,Z3973,Z763,Z763⟩,Z1496,Z2242,(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,Z3995,Z795,Z795⟩,Z1545,Z2346⟩,⟨⟨Z177,Z3601,Z177,Z177⟩,⟨Z980,Z4068,Z980,Z980⟩,Z1758,Z2616⟩,⟨⟨Z476,Z3789,Z476,Z476⟩,⟨(R u21 Z1133 21),Z4142,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1907 37),(R Z2802 u120 120)⟩,⟨⟨(R u92 Z605 92),Z3926,(R u92 Z605 92),(R u92 Z605 92)⟩,(R Z1365 u28 28),Z2140,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z818,Z4012,Z818,Z818⟩,Z1582,Z2400⟩,⟨⟨(R Z297 u69 69),Z3645,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1014 u28 28),Z4085,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1797,Z2652⟩,⟨⟨Z505,Z3841,Z505,Z505⟩,⟨Z1188,(R Z4163 u120 120),Z1188,Z1188⟩,(R u37 Z1961 37),(R u64 Z2874 64)⟩,⟨⟨(R Z668 u69 69),Z3943,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1430 92),Z2195,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨Z88,Z3496,Z88,Z88⟩,⟨Z894,Z4031,Z894,Z894⟩,(R u92 Z1638 92),(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨⟨(R Z352 u69 69),Z3707,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1049 21),Z4104,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1834,Z2675⟩,⟨⟨Z528,Z3885,Z528,Z528⟩,(R Z1232 u120 120),Z2016,(R u57 Z2927 57)⟩,⟨⟨(R Z721 u110 110),Z3961,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u92 Z1446 92),Z2229,(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨Z149,Z3551,Z149,Z149⟩,⟨Z932,Z4050,Z932,Z932⟩,Z1724,Z2562⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u21 Z1081 21),Z4124,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R Z1869 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z559,Z3909,Z559,Z559⟩,(R Z1310 u28 28),(R u57 Z2070 57),(R u57 Z2950 57)⟩,⟨⟨Z774,Z3978,Z774,Z774⟩,Z1507,(R u37 Z2284 37),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,Z3999,Z804,Z804⟩,Z1554,Z2354⟩,⟨⟨Z185,Z3611,Z185,Z185⟩,⟨Z985,Z4072,Z985,Z985⟩,Z1765,Z2630⟩,⟨⟨Z486,Z3813,Z486,Z486⟩,⟨(R u21 Z1144 21),Z4146,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1912 37),Z2812⟩,⟨⟨Z621,Z3930,Z621,Z621⟩,(R u92 Z1372 92),(R (R (R Z2164 u108 108) u110 110) u122 122),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z823,Z4018,Z823,Z823⟩,Z1596,Z2413⟩,⟨⟨Z309,Z3656,Z309,Z309⟩,⟨(R u92 Z1023 92),Z4089,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1808,Z2656⟩,⟨⟨Z509,Z3861,Z509,Z509⟩,Z1195,(R u37 Z1972 37),(R u57 Z2914 57)⟩,⟨⟨Z674,Z3947,Z674,Z674⟩,(R u92 Z1434 92),Z2215,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3508,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z899,Z4036,Z899,Z899⟩,(R Z1656 u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z378,Z3713,Z378,Z378⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4108,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1842,Z2682⟩,⟨⟨Z539,Z3897,Z539,Z539⟩,(R u57 Z1245 57),Z2029,(R u121 Z2936 121)⟩,⟨⟨Z731,Z3965,Z731,Z731⟩,(R u21 Z1456 21),Z2233,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨Z155,Z3564,Z155,Z155⟩,⟨Z944,Z4054,Z944,Z944⟩,Z1729,Z2579⟩,⟨⟨(R u65 Z450 65),Z3767,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1086 21),Z4128,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z570,Z3913,Z570,Z570⟩,(R Z1314 u28 28),(R u121 Z2093 121),(R u57 Z2954 57)⟩,⟨⟨Z778,Z3983,Z778,Z778⟩,Z1517,(R u101 Z2316 101),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z809,Z4003,Z809,Z809⟩,(R u63 Z1563 63),Z2387⟩,⟨⟨Z192,Z3620,Z192,Z192⟩,⟨Z992,Z4076,Z992,Z992⟩,Z1774,Z2644⟩,⟨⟨Z495,Z3826,Z495,Z495⟩,⟨(R u85 Z1166 85),Z4152,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1934 101),Z2829⟩,⟨⟨(R Z644 u5 5),Z3934,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1422 92),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4022,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1608,Z2426⟩,⟨⟨Z332,Z3663,Z332,Z332⟩,⟨(R u92 Z1030 92),Z4093,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1813,Z2660⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,Z1206,(R u101 Z1988 101),(R u57 Z2919 57)⟩,⟨⟨Z696,Z3951,Z696,Z696⟩,(R u92 Z1438 92),(R Z2220 u108 108),Z3183⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z908,Z4040,Z908,Z908⟩,(R u37 (R u1 Z1677 1) 37),Z2511⟩,⟨⟨Z402,Z3721,Z402,Z402⟩,⟨(R u85 Z1065 85),Z4114,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1850,Z2689⟩,⟨⟨Z547,Z3901,Z547,Z547⟩,(R u121 Z1265 121),Z2046,(R u121 Z2940 121)⟩,⟨⟨Z749,Z3969,Z749,Z749⟩,(R u85 Z1475 85),Z2238,(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨Z160,Z3570,Z160,Z160⟩,⟨Z956,Z4058,Z956,Z956⟩,Z1749,(R Z2589 u122 122)⟩,⟨⟨Z462,Z3775,Z462,Z462⟩,⟨(R u85 Z1108 85),Z4133,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1890 101),Z2764⟩,⟨⟨Z587,Z3918,Z587,Z587⟩,(R u92 Z1326 92),(R u121 Z2106 121),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z783,Z3987,Z783,Z783⟩,Z1530,(R Z2325 u110 110),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z789,Z3992,Z789,Z789⟩,Z1541,Z2341⟩,⟨⟨Z173,Z3579,Z173,Z173⟩,⟨Z969,Z4065,Z969,Z969⟩,Z1754,Z2604⟩,⟨⟨Z473,Z3784,Z473,Z473⟩,⟨Z1129,Z4138,Z1129,Z1129⟩,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨(R u92 Z594 92),Z3923,(R u92 Z594 92),(R u92 Z594 92)⟩,(R Z1362 u28 28),Z2135,(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z815,(R Z4009 u120 120),Z815,Z815⟩,(R u63 Z1572 63),(R u63 Z2394 63)⟩,⟨⟨Z290,Z3639,Z290,Z290⟩,⟨(R Z1010 u28 28),Z4082,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1788,Z2649⟩,⟨⟨Z502,Z3835,Z502,Z502⟩,⟨Z1180,Z4158,Z1180,Z1180⟩,Z1958,Z2863⟩,⟨⟨Z660,Z3940,Z660,Z660⟩,(R u92 Z1427 92),Z2192,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4027,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1627 u28 28),(R u64 Z2451 64)⟩,⟨⟨Z346,Z3689,Z346,Z346⟩,⟨(R u21 Z1045 21),Z4099,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1822,Z2665⟩,⟨⟨Z520,Z3880,Z520,Z520⟩,Z1225,(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨Z709,(R Z3957 u120 120),Z709,Z709⟩,(R u92 Z1443 92),Z2226,(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨Z139,Z3525,Z139,Z139⟩,⟨Z927,(R Z4046 u120 120),Z927,Z927⟩,(R u101 (R u65 Z1704 65) 101),Z2551⟩,⟨⟨Z429,Z3746,Z429,Z429⟩,⟨(R u21 Z1077 21),(R Z4120 u120 120),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R Z1866 u108 108),(R Z2698 u120 120)⟩,⟨⟨Z556,Z3906,Z556,Z556⟩,Z1296,(R Z2060 u120 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z771,Z3974,Z771,Z771⟩,Z1500,Z2243,(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z796,Z3996,Z796,Z796⟩,Z1546,Z2347⟩,⟨⟨Z180,Z3602,Z180,Z180⟩,⟨Z981,Z4069,Z981,Z981⟩,Z1760,Z2618⟩,⟨⟨Z478,Z3791,Z478,Z478⟩,⟨(R u21 Z1140 21),Z4143,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1908 37),(R Z2803 u120 120)⟩,⟨⟨(R Z613 u108 108),Z3927,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1366 u28 28),Z2141,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z819,Z4013,Z819,Z819⟩,Z1584,(R u63 Z2401 63)⟩,⟨⟨(R Z298 u69 69),Z3651,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1015 u28 28),Z4086,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1799,Z2653⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,⟨Z1189,Z4165,Z1189,Z1189⟩,(R u37 Z1969 37),Z2875⟩,⟨⟨(R Z669 u69 69),Z3944,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1431 92),Z2196,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z896,Z4032,Z896,Z896⟩,(R u92 Z1643 92),(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z373,Z3708,Z373,Z373⟩,⟨(R u21 Z1050 21),Z4105,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1839,Z2676⟩,⟨⟨Z530,Z3886,Z530,Z530⟩,Z1235,Z2017,(R u57 Z2928 57)⟩,⟨⟨(R Z722 u110 110),Z3962,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1447,Z2230,(R u63 Z3227 63)⟩⟩,⟨⟨⟨Z150,Z3559,Z150,Z150⟩,⟨Z936,Z4051,Z936,Z936⟩,Z1726,Z2563⟩,⟨⟨(R u65 Z441 65),Z3762,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1083 21),Z4125,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R Z1870 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z562,Z3910,Z562,Z562⟩,(R Z1311 u28 28),(R u57 Z2074 57),(R u57 Z2951 57)⟩,⟨⟨Z775,Z3979,Z775,Z775⟩,Z1511,(R u37 Z2287 37),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,Z4000,Z806,Z806⟩,Z1558,Z2382⟩,⟨⟨Z187,Z3613,Z187,Z187⟩,⟨Z986,Z4073,Z986,Z986⟩,Z1770,Z2641⟩,⟨⟨Z489,Z3817,Z489,Z489⟩,⟨(R u85 Z1156 85),Z4148,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1913 37),Z2813⟩,⟨⟨Z622,Z3931,Z622,Z622⟩,(R u92 Z1375 92),(R (R (R Z2166 u108 108) u110 110) u122 122),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3449,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z824,Z4019,Z824,Z824⟩,(R Z1603 u127 127),Z2415⟩,⟨⟨(R Z323 u5 5),Z3658,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u92 Z1024 92),Z4090,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1809,Z2657⟩,⟨⟨Z511,Z3863,Z511,Z511⟩,Z1199,(R u101 Z1985 101),(R u57 Z2916 57)⟩,⟨⟨Z681,Z3948,Z681,Z681⟩,(R u92 Z1435 92),(R Z2217 u108 108),(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3509,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z901,Z4037,Z901,Z901⟩,Z1659,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨Z379,Z3715,Z379,Z379⟩,⟨(R u85 Z1060 85),(R Z4110 u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1843,Z2683⟩,⟨⟨Z542,Z3898,Z542,Z542⟩,(R u57 Z1248 57),Z2030,(R u121 Z2937 121)⟩,⟨⟨Z734,Z3966,Z734,Z734⟩,(R u21 Z1461 21),Z2234,(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨Z156,Z3566,Z156,Z156⟩,⟨Z945,Z4055,Z945,Z945⟩,Z1732,Z2580⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨(R u85 Z1104 85),(R Z4129 u120 120),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z572,(R Z3914 u120 120),Z572,Z572⟩,(R u92 Z1316 92),(R u121 Z2096 121),(R u57 Z2955 57)⟩,⟨⟨Z779,Z3984,Z779,Z779⟩,Z1518,(R u101 Z2317 101),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z810,Z4004,Z810,Z810⟩,Z1565,(R u63 Z2388 63)⟩,⟨⟨Z193,Z3632,Z193,Z193⟩,⟨Z993,Z4077,Z993,Z993⟩,Z1775,Z2645⟩,⟨⟨Z496,Z3829,Z496,Z496⟩,⟨(R u85 Z1167 85),(R Z4154 u120 120),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1937 101),Z2851⟩,⟨⟨Z645,Z3935,Z645,Z645⟩,(R u92 Z1423 92),Z2170,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4023,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1609,(R Z2434 u127 127)⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R u92 Z1033 92),(R Z4095 u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1814,Z2661⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,Z1213,(R u101 Z1995 101),(R u57 Z2920 57)⟩,⟨⟨Z697,Z3952,Z697,Z697⟩,(R u92 Z1439 92),(R Z2221 u108 108),Z3193⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,Z4041,Z920,Z920⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121)⟩,⟨⟨Z403,Z3722,Z403,Z403⟩,⟨(R u85 Z1066 85),Z4115,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1854,Z2693⟩,⟨⟨Z550,Z3902,Z550,Z550⟩,(R u121 Z1274 121),Z2048,(R u121 Z2941 121)⟩,⟨⟨Z751,Z3970,Z751,Z751⟩,(R u85 Z1481 85),Z2239,(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,⟨Z957,Z4059,Z957,Z957⟩,Z1750,(R Z2591 u122 122)⟩,⟨⟨Z463,Z3776,Z463,Z463⟩,⟨(R u85 Z1109 85),Z4134,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1891 101),Z2765⟩,⟨⟨(R Z588 u28 28),Z3919,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u92 Z1328 92),Z2117,(R u57 Z3001 57)⟩,⟨⟨Z784,Z3988,Z784,Z784⟩,Z1533,Z2330,Z3321⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
