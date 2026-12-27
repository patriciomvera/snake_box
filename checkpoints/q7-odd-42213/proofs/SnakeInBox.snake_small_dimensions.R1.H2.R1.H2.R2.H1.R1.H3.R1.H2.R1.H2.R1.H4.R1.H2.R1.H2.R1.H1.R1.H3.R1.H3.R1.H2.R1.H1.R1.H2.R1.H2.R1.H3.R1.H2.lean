import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2611506 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (lf 88521357631633) (lf 98531217785703672605851654) (lf 7584161833)) (node (node (lf 110511187370117) (lf 10469859356) (lf 110511187370117) (lf 110511187370117)) (lf 483363) (lf 7449731087) (lf 1007733)) (node (node (lf 86321931657363) (lf 105565196386356) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 1540282755446358086) (lf 3383707)) (node (node (lf 120409073901723) (lf 16107044950) (lf 120409073901723) (lf 120409073901723)) (lf 7084401006900703232156) (lf 69825498701855) (lf 3342667))) (node (node (node (lf 1409359877) (lf 9663963152) (lf 1409359877) (lf 1409359877)) (lf 123708011454609) (lf 119310502109321) (lf 68727060930637)) (node (node (lf 918828891648401540) (lf 10604036126) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 62127843418185) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 116561118134336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148048020) (lf 14967070875) (lf 3244321)) (node (node (lf 103914654638235) (lf 16912449643) (lf 103914654638235) (lf 103914654638235)) (lf 12819226783) (lf 53332689952801) (lf 3359067))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 1925325) (lf 62129856897103)) (node (node (lf 44531361882121) (lf 13423108168) (lf 44531361882121) (lf 44531361882121)) (lf 11879702695) (lf 123709085556937) (lf 140754468700348)) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (lf 12685107355) (lf 68725718556701) (lf 3309875)) (node (lf 86441664369572614550798358) (lf 141300197630113) (lf 141302345441489) (lf 3309923))) (node (node (node (lf 40133315338247) (lf 131951596797976) (lf 40133315338247) (lf 40133315338247)) (lf 89464347790445215167578120) (lf 14027432133) (lf 13577312605488510992464)) (node (node (lf 3422740499) (lf 1032227) (lf 3422740499) (lf 3422740499)) (lf 62125695639569) (lf 1744981) (lf 141303352131776)) (node (node (lf 119307817394313) (lf 15772221512) (lf 119307817394313) (lf 119307817394313)) (lf 106115557187765) (lf 139103053717661) (lf 3522881)) (node (lf 35736342749209) (lf 11953832472922519257092) (lf 15570862244) (lf 3457393)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910169) (lf 1646665) (lf 16175145129)) (node (node (lf 110512261177481) (lf 10470015004) (lf 110512261177481) (lf 110512261177481)) (lf 1532077) (lf 16040730831) (lf 1007699)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 123709622493385) (lf 3522833)) (node (node (lf 981886983818403986) (lf 15033262176) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956091) (lf 69825364418639) (lf 3342673))) (node (node (node (lf 4630683653) (lf 105562780467216) (lf 4630683653) (lf 4630683653)) (lf 303139) (lf 8560262142083443769540) (lf 13429788193594314408012)) (node (node (lf 43432789811215) (lf 138549069316126) (lf 43432789811215) (lf 43432789811215)) (lf 11611185293) (lf 53331750363153) (lf 8523833403)) (node (node (lf 47830433718291) (lf 12885778496) (lf 47830433718291) (lf 47830433718291)) (lf 1368215) (lf 68725987057755) (lf 3309863)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592305) (lf 1585320401457250336) (lf 3277149))) (node (node (node (lf 4765048839) (lf 92369177608216) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 1794243) (lf 69826438291535)) (node (node (lf 97316511015049) (lf 1335382) (lf 97316511015049) (lf 97316511015049)) (lf 12819226791) (lf 123709085556881) (lf 69827243663423)) (node (node (lf 1677910037) (lf 1925315) (lf 1677910037) (lf 1677910037)) (lf 68723839311931) (lf 123709890978005) (lf 3506485)) (node (lf 105014032031895) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 10469269532) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 15906480325) (lf 141303419363561)) (node (node (lf 84672462880915) (lf 11274838056) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 12544308438262509879316) (lf 3227907)) (node (node (lf 972861642219094152) (lf 14227783764) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3260741)) (node (lf 53330676293663) (lf 14295834821) (lf 61029808136231) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 12101532530700077023300) (lf 1925227)) (node (node (lf 7379454313395251101828) (lf 98966650126366) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532067) (lf 13893165199) (lf 13651140117477859147826)) (node (node (lf 117108525703317) (lf 12080472116) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 123159866671304) (lf 3277079)) (node (node (lf 33537051025429) (lf 15033417824) (lf 33537051025429) (lf 33537051025429)) (lf 69823216607263) (lf 105785658228184424664121374) (lf 3490133))) (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (lf 1351843) (lf 8560262142083443769480) (lf 16175177933)) (node (node (lf 96217938927759) (lf 12080021539) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 101553901283135817486237712) (lf 14020088513050675216444)) (node (node (lf 47830836371463) (lf 12885934144) (lf 47830836371463) (lf 47830836371463)) (lf 434201) (lf 53332555767885) (lf 3162411)) (node (lf 8117414157133615890572) (lf 106115691421857) (lf 123710025212065) (lf 3375457))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 5436448837) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 1335398) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 8855446076609906966728) (lf 1720444884026638398)) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (lf 35738221912093) (lf 123709890928845) (lf 3309881)) (node (lf 8191210140627843104910) (lf 581699) (lf 13060772241828601151522) (lf 3211631))) (node (node (node (lf 92918464454791) (lf 105563585773596) (lf 92918464454791) (lf 92918464454791)) (lf 128104984289445) (lf 1695823) (lf 141303419314385)) (node (node (lf 46732801122323) (lf 11274993704) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 121510330671253) (lf 3318163)) (node (node (lf 32437673631771) (lf 15772319828) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 1826911) (lf 3375433)) (node (lf 53328528777233) (lf 14295801989) (lf 13208364209916567142438) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 123708011454621) (lf 110514274869385) (lf 1007723)) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 1712209) (lf 8389566549)) (node (node (lf 99516339626117) (lf 12080627764) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 8255168603) (lf 3522841)) (node (node (lf 85835946946058649289785356) (lf 16912449638) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12953575599) (lf 122610177917086) (lf 3424599))) (node (node (node (lf 11074183301) (lf 15771762704) (lf 11074183301) (lf 11074183301)) (lf 11611218085) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 927828394321764486) (lf 1597475) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449485359) (lf 114912858284177) (lf 141304224653533)) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (lf 1405158271601672216) (lf 53332555702301) (lf 3326251)) (node (lf 34636696870935) (lf 141300197744801) (lf 141302345474265) (lf 3490145))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 6241755205) (lf 62129856946281)) (node (node (lf 7674638256168252850312) (lf 16107044899) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688721) (lf 5839167571) (lf 141303419248833)) (node (node (lf 119307280507017) (lf 13422477384) (lf 119307280507017) (lf 119307280507017)) (lf 68723570810909) (lf 123709890863261) (lf 3244351)) (node (lf 18144022470673) (lf 1630403) (lf 15906414757) (lf 3342703))) (node (node (node (lf 110512261111943) (lf 116558702215196) (lf 110512261111943) (lf 110512261111943)) (lf 1044928033423917192) (lf 6375989319) (lf 8892402629997261095088)) (node (node (lf 46731190509573) (lf 15771959336) (lf 46731190509573) (lf 46731190509573)) (lf 132503030833321) (lf 120960574849172) (lf 3449251)) (node (node (lf 102815008792731) (lf 15033172054) (lf 102815008792731) (lf 102815008792731)) (lf 103915996946589) (lf 53332690001999) (lf 3195211)) (node (lf 53330676293657) (lf 56630687899719) (lf 62129454243881) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (lf 106113677910173) (lf 113812943986823) (lf 62129453998121)) (node (node (lf 110512261111941) (lf 15771861020) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 958563)) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 1540282755446358038) (lf 3211529)) (node (node (lf 837756402579759250) (lf 16912449622) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401632412) (lf 69825364451415) (lf 3359055))) (node (node (node (lf 4630585349) (lf 10939924496) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 128107668971721) (lf 68727060930605)) (node (node (lf 918828892453707908) (lf 10604077086) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686285) (lf 62128917192781) (lf 8389615707)) (node (node (lf 7822122132367603810436) (lf 12885606464) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241058964) (lf 122060556427418) (lf 3326241)) (node (node (lf 86322065875085) (lf 16913358972) (lf 86322065875085) (lf 86322065875085)) (lf 864796144299262110) (lf 1585320401457348688) (lf 3391835))) (node (node (node (lf 1543577607) (lf 86871619387416) (lf 1543577607) (lf 1543577607)) (lf 12148121765) (lf 1695939) (lf 62129856897071)) (node (node (lf 82208726765350394861289480) (lf 14227767331) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819243183) (lf 132505178579145) (lf 139104060407996)) (node (node (lf 711652314142883974) (lf 835651) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819325083) (lf 68725718491165) (lf 3375413)) (node (lf 86441664369572614550798350) (lf 869299194305052832) (lf 141302345441441) (lf 3342691))) (node (node (node (lf 40134925950983) (lf 138548666662936) (lf 40134925950983) (lf 40134925950983)) (lf 97318121824421) (lf 14832771277) (lf 13577312605488510992432)) (node (node (lf 10134659219) (lf 1335422) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 51132995510293) (lf 3162371)) (node (node (lf 720660063086346376) (lf 131954818023496) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187741) (lf 139103053652125) (lf 3547567)) (node (lf 53328528793625) (lf 11953868503918561476612) (lf 15839297700) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 44535120453701) (lf 15638012073)) (node (node (lf 110512261243017) (lf 10603487262) (lf 110512261243017) (lf 110512261243017)) (lf 1925293) (lf 14027448463) (lf 1007667)) (node (node (lf 117110136283283) (lf 12080300084) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497320592) (lf 123709622493337) (lf 3178773)) (node (node (lf 981886983952621714) (lf 15772418144) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956079) (lf 52232641437727) (lf 3375445))) (node (node (node (lf 9463472261) (lf 9664225296) (lf 9463472261) (lf 9463472261)) (lf 319523) (lf 7969930299079227113608) (lf 13429734148749316948012)) (node (node (lf 9961593105863934074886) (lf 10604232734) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 62127843385361) (lf 2072701)) (node (node (lf 47830836387863) (lf 15772155968) (lf 47830836387863) (lf 47830836387863)) (lf 12752044182) (lf 68725718605909) (lf 3326247)) (node (node (lf 8117288054694580748428) (lf 16107159664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592289) (lf 1585320401323032608) (lf 3342685))) (node (node (node (lf 9597689991) (lf 98966247473176) (lf 9597689991) (lf 9597689991)) (lf 56628003266567) (lf 1925339) (lf 69826438291503)) (node (node (lf 97316510998665) (lf 15033172003) (lf 97316510998665) (lf 97316510998665)) (lf 11745419407) (lf 132506252353737) (lf 1720444884832075870)) (node (node (lf 18143619768329) (lf 16107044931) (lf 18143619768329) (lf 18143619768329)) (lf 68723570860085) (lf 139103322218715) (lf 3522869)) (node (lf 7010483411371519295630) (lf 1153027620096835744) (lf 9445746397716005126304) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 10940022812) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 13758931085) (lf 141303419347177)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 12544308434414017740820) (lf 3252619)) (node (node (lf 972865490711134344) (lf 123159530176596) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3211591)) (node (lf 18143888220177) (lf 117111478853765) (lf 13208364209916567371846) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 12101532526851584983048) (lf 893035)) (node (node (lf 7379454317793297612932) (lf 105563719991326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925307) (lf 14966972559) (lf 1024117)) (node (node (lf 99516071190661) (lf 15772057652) (lf 99516071190661) (lf 99516071190661)) (lf 33538661834773) (lf 123159866671256) (lf 3293463)) (node (node (lf 51131384569883) (lf 876646) (lf 51131384569883) (lf 51131384569883)) (lf 11732417495893935505438) (lf 123710025195679) (lf 3539285))) (node (node (node (lf 10000375941) (lf 9664380944) (lf 10000375941) (lf 10000375941)) (lf 1368227) (lf 8560262142083443753096) (lf 16175177901)) (node (node (lf 113810124972175) (lf 12080930868) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 14020088513050138345532)) (node (node (lf 10256524826167014998022) (lf 13422362691) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 532521) (lf 68725987057749) (lf 3195179)) (node (lf 1302559) (lf 141300197744829) (lf 141302345490649) (lf 3408225))) (node (node (node (lf 10134610055) (lf 109961363914776) (lf 10134610055) (lf 10134610055)) (lf 11342766215) (lf 6241787981) (lf 131957436268750)) (node (node (lf 7674566190327676371080) (lf 1925155) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 8265082710607389065360) (lf 141304224686305)) (node (node (lf 119307280507029) (lf 1032259) (lf 119307280507029) (lf 119307280507029)) (lf 68723839311917) (lf 139103322218709) (lf 3178813)) (node (lf 8191210140627843072142) (lf 680003) (lf 15906709701) (lf 3244399))) (node (node (node (lf 110510650499207) (lf 10469531676) (lf 110510650499207) (lf 110510650499207)) (lf 792726454291169416) (lf 5436465223) (lf 141303419314353)) (node (node (lf 46731190542357) (lf 123156577386536) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 120960776315076) (lf 3326211)) (node (node (lf 50029859676187) (lf 131955623329876) (lf 50029859676187) (lf 50029859676187)) (lf 106115557073053) (lf 53332690034775) (lf 3424585)) (node (lf 53330676293661) (lf 7822338331541218279556) (lf 1908841) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (lf 106113677861009) (lf 119310502125705) (lf 1941739)) (node (node (lf 95118293082253) (lf 116558836432926) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 62127843434569) (lf 8389566517)) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (lf 103366241058964) (lf 104576584825608357357961242) (lf 3326235)) (node (node (lf 85837127537679366701088780) (lf 1032294) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12953575583) (lf 1843297) (lf 3473751))) (node (node (node (lf 13221666949) (lf 131951059927056) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 1695949) (lf 9298240007368015970476)) (node (node (lf 927837190414786694) (lf 1335363) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243495) (lf 132506252353743) (lf 141304224522429)) (node (node (lf 10671562903) (lf 704579) (lf 10671562903) (lf 10671562903)) (lf 4228358203) (lf 68725987057693) (lf 3522861)) (node (lf 34636696870927) (lf 106115557105825) (lf 123709890961569) (lf 3514795))) (node (node (node (lf 13356032135) (lf 10201382936) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 7315497029) (lf 62129856946257)) (node (node (lf 7674638256168252833928) (lf 16107462768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 6107603027) (lf 141304157569248)) (node (node (lf 88520954912905) (lf 123158724870216) (lf 88520954912905) (lf 88520954912905)) (lf 68723570745373) (lf 139103322218653) (lf 3309887)) (node (lf 35736342749213) (lf 1613893) (lf 15839592644) (lf 3375473))) (node (node (node (lf 84122371432581) (lf 10469687324) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957384) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 990910679573102740) (lf 3482023)) (node (node (lf 102814874558611) (lf 835670) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971885) (lf 69825498701911) (lf 3244363)) (node (lf 53330676293649) (lf 47833655336967) (lf 7047274569) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (lf 123705863954589) (lf 113263121064130) (lf 7047028777)) (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 14027448519) (lf 958547)) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 1540278906820018198) (lf 3293449)) (node (node (lf 981871590655615122) (lf 1032278) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298010295745849426076) (lf 52232909938719) (lf 3178833))) (node (node (node (lf 1409392645) (lf 92368640737296) (lf 1409392645) (lf 1409392645)) (lf 8265006124671624773776) (lf 119311039013001) (lf 62129722466349)) (node (node (lf 17043571204103) (lf 15771877406) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 53331750395921) (lf 8389615675)) (node (node (lf 7822230220957683957892) (lf 123158187999296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564839) (lf 1810525) (lf 3211559)) (node (node (lf 121508719763613) (lf 1032299) (lf 121508719763613) (lf 121508719763613)) (lf 1581121) (lf 1585320401457348640) (lf 3440987))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (lf 12148056197) (lf 1794255) (lf 69826572574799)) (node (node (lf 82209907429028706310520840) (lf 14228414548) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879702671) (lf 114912724066449) (lf 1153060608667254972)) (node (node (lf 1253401) (lf 1597542) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 105180088500219139439820828) (lf 3391797)) (node (lf 86441664369572614550765582) (lf 1153027620231151792) (lf 9445746397716005191888) (lf 3359079))) (node (node (node (lf 40133315338245) (lf 10201579544) (lf 40133315338245) (lf 40133315338245)) (lf 92919941079177) (lf 15906513101) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 12544308438262509879364) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 138551887888456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472891) (lf 9298167940976811344076) (lf 3178821)) (node (lf 35736342749201) (lf 117111747322053) (lf 61029942616135) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 106113677910161) (lf 57729259987013) (lf 132506789159081)) (node (node (lf 6198790635083801870468) (lf 10940039198) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532079) (lf 14966972615) (lf 811091)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 119311307448473) (lf 3211543)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 69825364418591) (lf 3391829))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (lf 417827) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 87420906365063) (lf 11274616867) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 62128917192721) (lf 14020088513050675347548)) (node (node (lf 47830433718279) (lf 131954281152576) (lf 47830433718279) (lf 47830433718279)) (lf 532533) (lf 51133398294557) (lf 3457321)) (node (node (lf 8117414157133615939732) (lf 16912466044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208975238779502624) (lf 123710025212121) (lf 3211615))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 10846892702916925472774) (lf 1053962173398220994) (lf 110620845065368920025317422)) (node (node (lf 114909770817673) (lf 15033720928) (lf 114909770817673) (lf 114909770817673)) (lf 16040452263) (lf 132505178546321) (lf 1720444884832075838)) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860061) (lf 139103053766869) (lf 3211577)) (node (lf 8191075032088930599054) (lf 1597507) (lf 9445746397715736690848) (lf 3178861))) (node (node (node (lf 79790579942186610048679940) (lf 92369446043676) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402121) (lf 14832738445) (lf 141303419347153)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 12544308438262509764628) (lf 3260675)) (node (node (lf 972865490711117960) (lf 14227914836) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3227975)) (node (lf 53328528777241) (lf 13490495621) (lf 13208364209916567371814) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 12101532530700077023240) (lf 909419)) (node (node (lf 24740957921293) (lf 10603749406) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430754) (lf 16040714383) (lf 958549)) (node (node (lf 117108257235077) (lf 131953475846196) (lf 117108257235077) (lf 117108257235077)) (lf 4094074901) (lf 119311240331416) (lf 3326231)) (node (node (lf 33537319477269) (lf 1925222) (lf 33537319477269) (lf 33537319477269)) (lf 12953575611) (lf 123710025097375) (lf 3359063))) (node (node (node (lf 11074117765) (lf 123154966773776) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 647245) (lf 139104396091597)) (node (node (lf 113810124955783) (lf 12885426211) (lf 113810124955783) (lf 113810124955783)) (lf 1433647) (lf 123709085573321) (lf 114852565098911132447113276)) (node (node (lf 87421443301523) (lf 13423370312) (lf 87421443301523) (lf 87421443301523)) (lf 532505) (lf 53332555767837) (lf 3244331)) (node (lf 34636831121435) (lf 106115691323553) (lf 141302345490593) (lf 3440993))) (node (node (node (lf 11208351879) (lf 116558433779736) (lf 11208351879) (lf 11208351879)) (lf 11745419399) (lf 7315529805) (lf 131407344681134)) (node (node (lf 7674638247921714299016) (lf 1335403) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 8855378520966094717072) (lf 141304224686273)) (node (node (lf 88520954929289) (lf 1597566) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311901) (lf 123709890928797) (lf 3277117)) (node (lf 8191210140077751713934) (lf 811075) (lf 15906709669) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 13087506460) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957412) (lf 6376005711) (lf 9445818464107210014928)) (node (node (lf 46730922074117) (lf 11275124776) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 120960776315028) (lf 3350935)) (node (node (lf 10404369013426366930962) (lf 138552693194836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139101174472877) (lf 69825498701915) (lf 3490121)) (node (lf 35736342700049) (lf 1630279) (lf 7584161895) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 85771570872336) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 119311039013061) (lf 1958123)) (node (node (lf 112710479126669) (lf 10603905054) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307602444) (lf 62128917192783) (lf 7852433461)) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (lf 12617949348) (lf 14967087323) (lf 3522845)) (node (node (lf 85837127663781805736280084) (lf 16107044971) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691307167) (lf 53332690051153) (lf 3490135))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (lf 12148088997) (lf 1679555) (lf 1957999)) (node (node (lf 927837191354310790) (lf 1597603) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449468967) (lf 123709085573265) (lf 140754468831452)) (node (node (lf 10268893319) (lf 1597526) (lf 10268893319) (lf 10268893319)) (lf 4228341811) (lf 68725718556749) (lf 3178801)) (node (lf 34636696838159) (lf 141300197728433) (lf 123709890896033) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 10201423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2751782921) (lf 7315628109) (lf 62129856913489)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 6107619411) (lf 141304157569216)) (node (node (lf 119307817394325) (lf 13422608456) (lf 119307817394325) (lf 119307817394325)) (lf 95507501207548606221221916) (lf 139103053717709) (lf 3326271)) (node (lf 53328528793629) (lf 46734412161093) (lf 15839592612) (lf 3408241))) (node (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915941000) (lf 5302181903) (lf 9445818464106941382832)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607917) (lf 52232641470535) (lf 3514795)) (node (node (lf 120409073885339) (lf 876630) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 53332690001951) (lf 3260747)) (node (lf 87045020344130017658339344) (lf 56630687948871) (lf 7047274537) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (lf 88521357598865) (lf 113263053914246) (lf 16175145161)) (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 1417379) (lf 14966989007) (lf 1007715)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320616) (lf 1540282755446259734) (lf 3326223)) (node (node (lf 981886983952629915) (lf 15033221216) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 69825364451359) (lf 3293521))) (node (node (node (lf 2483200005) (lf 98965710602256) (lf 2483200005) (lf 2483200005)) (lf 1335331) (lf 128107668906121) (lf 68726792233005)) (node (node (lf 25840603766799) (lf 131951999451166) (lf 25840603766799) (lf 25840603766799)) (lf 12684992677) (lf 62128917192777) (lf 8523833435)) (node (node (lf 1237015) (lf 12885737536) (lf 1237015) (lf 1237015)) (lf 1564823) (lf 53332555817045) (lf 3227943)) (node (node (lf 121506572181645) (lf 1925246) (lf 121506572181645) (lf 121506572181645)) (lf 35738356260897) (lf 12986944728738600452128) (lf 3178845))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 6641602578041397330052) (lf 1925327) (lf 69826572574767)) (node (node (lf 82209907429036952849072140) (lf 704547) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040468655) (lf 132506252353741) (lf 69827243663455)) (node (node (lf 18143619768341) (lf 1925187) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 88521357615255) (lf 1153027620231151776) (lf 8302034753247350751392) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 86871887822876) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402149) (lf 14832738501) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191848) (lf 12544200348022960848916) (lf 3195139)) (node (node (lf 972865490711134356) (lf 13422805064) (lf 972865490711134356) (lf 972865490711134356)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3227973)) (node (lf 53328528793617) (lf 13758963909) (lf 61029808365639) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 57729796874311) (lf 131957033337000)) (node (node (lf 7379382255801213173892) (lf 92369580261406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1925295) (lf 16040714439) (lf 679987)) (node (node (lf 99516339658901) (lf 12080431156) (lf 99516339658901) (lf 99516339658901)) (lf 11289668610479358230546) (lf 123709622395033) (lf 3227927)) (node (node (lf 33537319477275) (lf 138553498501216) (lf 33537319477275) (lf 33537319477275)) (lf 69823216705567) (lf 69825364353055) (lf 3424597))) (node (node (node (lf 11074084997) (lf 109960827043856) (lf 11074084997) (lf 11074084997)) (lf 811043) (lf 8560262138234951729288) (lf 16980517101)) (node (node (lf 96216999387271) (lf 11275624488) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 101553310987325458780586000) (lf 14020088513050675347516)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (lf 434217) (lf 68725718605853) (lf 3522857)) (node (lf 8117414157133615939724) (lf 106115691421873) (lf 141302345490653) (lf 3318163))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 11745435815) (lf 1679437) (lf 110621361578709332567638062)) (node (node (lf 114910844690577) (lf 835619) (lf 114910844690577) (lf 114910844690577)) (lf 12819226767) (lf 132506252353681) (lf 1720444884831944766)) (node (node (lf 88520954929301) (lf 16912449603) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311925) (lf 121510733455517) (lf 3227961)) (node (lf 8191210140627843104918) (lf 565315) (lf 9445746396616225063072) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 98966515908636) (lf 84122371432583) (lf 84122371432583)) (lf 97318121808009) (lf 15906480269) (lf 132507057660081)) (node (node (lf 46731190509587) (lf 116559507521576) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783057) (lf 121510599237781) (lf 3293443)) (node (node (lf 1269787) (lf 14227955796) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3342663)) (node (lf 35736342732817) (lf 14295867589) (lf 13208337187768711561254) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 106113677893777) (lf 12101532530700077006856) (lf 876643)) (node (node (lf 42333143965709) (lf 13087522846) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 8781650092566125265038) (lf 958517)) (node (node (lf 117110136316053) (lf 138550545711156) (lf 117110136316053) (lf 117110136316053)) (lf 93091568025196665124454420) (lf 6376104027) (lf 3375385)) (node (node (lf 51131384602653) (lf 16107044966) (lf 51131384602653) (lf 51131384602653)) (lf 106115691405471) (lf 123160269373646) (lf 3408215))) (node (node (node (lf 13221601413) (lf 9664512016) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 745551) (lf 16980484301)) (node (node (lf 113811198828687) (lf 12886237248) (lf 113811198828687) (lf 113811198828687)) (lf 4228259887) (lf 132505178595529) (lf 14020088509751603462204)) (node (node (lf 10268893331) (lf 14227767363) (lf 10268893331) (lf 10268893331)) (lf 335897) (lf 68725987057741) (lf 3309867)) (node (lf 34636831121431) (lf 141300197744817) (lf 123709890961617) (lf 3473761))) (node (node (node (lf 11208417415) (lf 10201251864) (lf 11208417415) (lf 11208417415)) (lf 783718705347707014) (lf 5436448781) (lf 1974385)) (node (node (lf 7674638256168252850316) (lf 1925283) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 8855446076609906966672) (lf 141304224555201)) (node (node (lf 119307817394327) (lf 116561655005256) (lf 119307817394327) (lf 119307817394327)) (lf 68723570810925) (lf 139103322218701) (lf 3211583)) (node (lf 1318945) (lf 1614019) (lf 15637979301) (lf 3309935))) (node (node (node (lf 110511187370119) (lf 109961632350236) (lf 110511187370119) (lf 110511187370119)) (lf 8560081976655523119240) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 46732801155093) (lf 11275165736) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 118761551593620) (lf 3416479)) (node (node (lf 87421711769747) (lf 14228111444) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 53332690034719) (lf 3162443)) (node (lf 53328528744465) (lf 47834058006599) (lf 62129454243913) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 114912455598217) (lf 1941613)) (node (node (lf 95118293049477) (lf 123155906297886) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 53331750395977) (lf 25233883240)) (node (node (lf 117110136283269) (lf 109964048269376) (lf 117110136283269) (lf 117110136283269)) (lf 12617949332) (lf 14832853147) (lf 3522847)) (node (node (lf 85837127663781805736230924) (lf 16108052592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325087) (lf 53332690051105) (lf 3539287))) (node (node (node (lf 7231862348606289805445) (lf 9664708624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342749829) (lf 1794253) (lf 69826572574823)) (node (node (lf 44533509398543) (lf 13422362659) (lf 44533509398543) (lf 44533509398543)) (lf 7449600047) (lf 132505178595473) (lf 140754468831420)) (node (node (lf 10671546515) (lf 15033172035) (lf 10671546515) (lf 10671546515)) (lf 12819341499) (lf 51132995575837) (lf 3211569)) (node (lf 86441664234464075638292494) (lf 141300197728417) (lf 141302345474209) (lf 3228003))) (node (node (node (lf 1122313) (lf 15771828248) (lf 1122313) (lf 1122313)) (lf 7046832169) (lf 7315496973) (lf 62129722695761)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 5839151123) (lf 141304157438144)) (node (node (lf 119307280490633) (lf 13422649416) (lf 119307280490633) (lf 119307280490633)) (lf 95509714830349899919622172) (lf 121510330736797) (lf 3350935)) (node (lf 18144022437905) (lf 46734143692805) (lf 129757942939812) (lf 3441009))) (node (node (node (lf 92919001325701) (lf 10469818396) (lf 92919001325701) (lf 92919001325701)) (lf 368675) (lf 7449862223) (lf 9445818463007429755056)) (node (node (lf 83417800140907063963435012) (lf 11275321384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751733905) (lf 52232641372183) (lf 3547567)) (node (node (lf 102815008776339) (lf 1925206) (lf 102815008776339) (lf 102815008776339)) (lf 139100905906333) (lf 69825498701903) (lf 3293515)) (node (lf 88521357631641) (lf 56630687883271) (lf 7584161865) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14024d7c3f90a01 0x724d8c3fd0af2 0xc6a4d9c06f00f6 0x26d608c824106f2) (w 0x140a4dbc6a10d9d 0x1a2427249b989b2 0x1a2436749bb8d5a 0x1dc040801c937b)) (q (w 0x27062be8506937f 0x1e524e1c36f063d 0x271e3b889c5901e 0x1ecc4e4c8051005) (w 0x27362d286ad1397 0x1b324e7c2690785 0x18bc35e49d18c7e 0x6c41a0818a93a7))) (q (q (w 0x271438b49d58356 0x16542c9844c8e2f 0x276626c84e893af 0x276e08181130039) (w 0x20044eec80f1019 0x163435886cf13bf 0x4e400e49e18d42 0x4ac4e049e3826a)) (q (w 0x245431789169383 0x24bc10788a893cb 0x82c0b549e7931e 0xe5c1ce829493d3) (w 0x27ae104816a872f 0x24224f6c23d04f1 0x1fba4f7c9070a1a 0x13d24f8c80d101e)))) (q (q (q (w 0x203c3c549f3822e 0x1de24fbc79513eb 0x82444f49f98ffe 0x27f60b589fb843e) (w 0x27fe477850b11e5 0x2034500c80f0f61 0x13aa502c5a91407 0x136434a850113ee)) (q (w 0x1c043f38690940f 0x256c286896a8fcf 0x143c28589569413 0x17d43324a099412) (w 0x25e428789589417 0x27f64fe8924941b 0x27f410f820b1125 0x1f8c3cd49fd82d6))) (q (q (w 0x20143c64a0f8f92 0x247a509c7b31423 0x176a50ac8e70c16 0x14344904a178c5e) (w 0x182c2ed4a19923e 0x280650087949437 0x1eec3dc4a1d8a02 0x287e3fa878e8f73)) (q (w 0x1404510c6890d95 0xf961f284f29447 0x289648f850f1249 0x289e4b3850f1321) (w 0x28a644c850f113d 0x4ca515c21310cd 0x7fc0e54a2d8e1a 0x21bc08b8878945f))))) (q (q (q (q (w 0x28ce17a82949463 0x21f251ac1ff0399 0x239251bc8770a1e 0x241a51cc8ef022e) (w 0x1f6a51dc957022e 0x28fe3e28a3d901e 0x1c4a520c62f0d89 0x45c48b46f18de2)) (q (w 0x45c4bb471392ea 0x20143ee4a439232 0x245408b89728fbb 0x291e3d885a8948b) (w 0x10e439b87af0efd 0x42c18f4a498506 0x2936085801c9497 0x120623e84811445))) (q (q (w 0x1b02511c3010789 0x1a142764a4f86e2 0x1bd439c44e789ce 0x26f428044ed8506) (w 0x2946129832a8e73 0x4040b14a538736 0x295e129805c94ab 0x59252cc37d0d81)) (q (w 0x1fb43874a5b83fe 0x43c08889088e1f 0x1bd438a4a319462 0x297614f82948e2b) (w 0x1b123a2c8050e89 0x16aa2b1c5630c6a 0xdf418f4a5f9426 0x298e127832a94c3)))) (q (q (q (w 0x218a532c7bb0f21 0x87c4804a678a66 0x87c4914a69921a 0xc0413e4a6b92f2) (w 0x854109892494db 0x29c625a844c94df 0x227a2dac5b50d81 0x9e2539c21503fe)) (q (w 0x1fca53ac2310466 0x28443f84a778fea 0x29ee40787c494f3 0x19d253ec6a70d9d) (w 0x29fe36984cb0c5e 0x2a0653a860d11b5 0x173a39bc7370505 0x28f44064a838a4a))) (q (q (w 0x18fc3688a0b147b 0x1bee37d87f6950b 0x1132543c48f0ca9 0x173c246851d08ce) (w 0x29e434f44678b9a 0xbd411b827c9513 0x2a3618083c89517 0x2a3e109810f02d9)) (q (w 0x2a4644688970039 0x232449e89e31139 0x4f409b801c93c7 0x1834180827a9527) (w 0x2a5e4aa8a92952b 0x2a6610983770795 0x293254dc7f5100d 0x14ec3584a4d823e)))))) (q (q (q (q (q (w 0x2a7e1f484f6953b 0x176a550c08702d5 0xfbc2794aa388ca 0xb2416083c2954b) (w 0x434080801c954f 0x2aae086816c9553 0x1782556c5210b2d 0x38c00e4aaf87d2)) (q (w 0x10e44fc87d09563 0x1fd43cc49f98c9a 0x140455ac8131567 0x1ed43fa8772956f) (w 0x16a455dc4151573 0x1cd43f686e8957b 0x1d941f14abf8012 0x2b0621c87770dca))) (q (q (w 0x176c2f082ab0c75 0xa94155827c9587 0xdec14a4ac58c76 0x2b2629284f8958f) (w 0x1ac2563c369158d 0x1ac2565c6f71006 0x2b3e2d58acd9396 0x1402120c2410641)) (q (w 0x1f413e4ad18af6 0x2b561a3831e95a7 0xa5256bc2430639 0x17721b5c36b06fe) (w 0x280c367437f847a 0x1bce37a86f295b3 0xf8237ac7bb0f39 0x1ddc56dc6e50eca)))) (q (q (q (w 0x41c5304add8872 0x2b8608c8a6095bf 0x169435883a7136d 0x1be43d888011026) (w 0x14043ca87990e02 0x14cc34c86a109b2 0x1c0635086ac874f 0x1a7429a80fb09d1)) (q (w 0x2b961ed85e095c7 0x16aa573c6a10d61 0xe541e34ae99396 0x287650e85a495d7) (w 0x1ab2576ca130b49 0x13a43c786f9100e 0x2b3656685a48f1f 0x1aba577ca010b49))) (q (q (w 0x1eec3ba4af18c46 0x1c6637f871895e7 0xf2c1e48373072d 0x12b42d44af58406) (w 0x2be6079886e95ef 0x139c57dca1f100d 0x178430f83db0d5a 0x13a257ec6990bba)) (q (w 0x201c3c886b10d12 0x1d1c3a486f90dfa 0x1bac37480088df3 0x1bae34c86f88dd3) (w 0x136427489f715a1 0xb2416083c48df3 0x1d1e26986748dfb 0x1f623a4c179039d))))) (q (q (q (q (w 0x187c33c479189da 0x2c0622d86ac95ff 0x18aa581c2630bbd 0x10e43bb86e50f9a) (w 0x2c1e37f872e960b 0x180e25386030829 0xa0a37fc6ff0e95 0x2ae42d5474b957e)) (q (w 0x2afe25384109573 0x10e239ac7350505 0xd8414a477b8ef6 0xde41b382949613) (w 0xde6495887106cf 0x200c27286890d61 0x1f8237bc6f70f1a 0x1ede3db88038fc6))) (q (q (w 0xc7a049c02f0125 0x3dc57c4b0b854e 0x7e40f6887095f3 0x2c3e34586ce961b) (w 0x1b9637286e30011 0xf0a588c39b1151 0x14d42744b138736 0x2456d86e2962b)) (q (w 0x2b6e29a85a48dc7 0xe9a58bc1ed0b49 0x8341e143a78af6 0x15ec5778ad09633) (w 0x2c6e26c8ad095df 0x6b258ec3f10bc1 0x28042d44b1f82ee 0xfc427c4b218a0e)))) (q (q (q (w 0x2c961f484329647 0x23fa593c3e909e5 0x3a2594c8f10af6 0x2cb60848b2b82ee) (w 0x1342597c1d31121 0x84406880d9013a 0x1a7429a86f8813b 0x21406c4b3181f6)) (q (w 0x14d452f8ae29667 0xac0d84a5f89b2 0x2cde0ee8acc966b 0x1e4259cc69b06b2) (w 0xafc348864d045e 0x196c1a5831308ee 0x1b2c4db86130536 0x1fac35686b10b46))) (q (q (w 0x1eec40087b11026 0x1e643ce880f0fea 0x136458d86f90f2a 0x15ec29986a10d36) (w 0x188c1ab86ae8f23 0x1e7616580ba8f33 0x21c23f5c08b02d9 0x4ec0b54b3b86b2)) (q (w 0x2cfe1b68b08967b 0xc825a0c2a70705 0xc0c5994b43848a 0x2d160f88acc9667) (w 0x11a62f084690bb9 0x2d1e2c6838d0d9d 0x27645a4cafb0d61 0x1a6c1ac80fb0a82))))))) (q (q (q (q (q (q (w 0x2d3616580bc9697 0x90618f82411611 0x2c2659f8ad70529 0x2d3e1fc858d0a0d) (w 0x14145a8c68d0bd5 0xf1c1778b3e96a7 0xa9435f4b558792 0x1c5e38b814c96af)) (q (w 0x7425acc243072d 0x16b42268189016e 0x13dc27c85510a92 0xc7c01e828d06de) (w 0x83c52683210482 0x2d2427440b7803a 0x16b635085410483 0xe418f4b5b8d32))) (q (q (w 0x2c406c4b5d863a 0x2d8631f86ca96bf 0x15042744b638d42 0xe541cc8b0896cb) (w 0x5c40b98a4896cf 0x28f651e866482e3 0xe645b4c2430529 0x29c25b6c39516d7)) (q (w 0x13cc21585510a92 0x13da538c50907d2 0x29c41f4804d149a 0x28f43654b6f8a12) (w 0x2dc63fa8812947b 0xa2614282890745 0x50e006800b0285 0x2dce1e482190709)))) (q (q (q (w 0x275a5bac0e3063d 0x74c2d985af154a 0x11322d7c20f078e 0x5f406984bd0992) (w 0xc2414a83450346 0xf1c1e186d9053e 0xc7418f81230432 0x13c02a8255167e)) (q (w 0x68e11980130016 0x27de4dc89f709d1 0x2dde1b889a3167d 0xa525bcc12b1135) (w 0x2d6a5bdc36306e6 0xe545b44b7d81e6 0x192c5244b7f863a 0x1a342f74b818c92))) (q (q (w 0x271e4e384129707 0xc825c2c7f50fbd 0x2e1e089816d005e 0xf241e5839916f5) (w 0xa545bd8aea9713 0x2e2e5c482fd05e2 0x1ac25c6c6870bd5 0x13042e74b8f8a82)) (q (w 0x2bec35a4b918aae 0x2dc65b887c69727 0x28f2406c9f51019 0x275c44849f58d42) (w 0x178a4ebc9051226 0x1f8c3e44a3d8632 0x2e5624c8a828f93 0x5c25cbc0811555))))) (q (q (q (q (w 0x15044f04b99814e 0x16344544b9b86b2 0x59a5cec983135a 0x21c25cfc16b005a) (w 0x45455489211696 0x2d025d0c8b7123a 0x2d06190831f067e 0x5ac0b381031365)) (q (w 0x2e143b94ba3843a 0xe5c16083c88ee7 0xe5a5d2c36d167e 0x2e9e1e383cb05f6) (w 0xbbc5d4c0b105a9 0xdb459f8ba5072e 0xbf414a4ba5974e 0xf1c1e583950732))) (q (q (w 0x1ac454d87f29757 0x1a4c3508a9b8d3e 0x175c36c8676975b 0x18fc19084f910c2) (w 0x95416085f1149a 0x21444238249059a 0x50409f80b6975f 0x49c283858d1086)) (q (w 0xfe430f8baf0656 0x1e543e288530d5e 0x1fd44078509100e 0x15043f987ef10aa) (w 0x17f45d6869f0a4a 0x2194350885b10ae 0xdbc420834710a2 0x211c42f8b3f0732)))) (q (q (q (w 0x212c1b888630d26 0x27143f740b7865e 0xfe434f8507175f 0x2ec41f488529763) (w 0x29340a088430b1a 0x214442384f509e6 0x215c349832f1096 0xcac093885b0bfa)) (q (w 0x181c33e4bb38732 0x2ede2928bac976b 0x216c2fe88631766 0x2ee62a08bac9767) (w 0x9545268bb709e9 0x17f45dc88551766 0x212c428884710b6 0x2ed2526c863065e))) (q (q (w 0xd1c5264bb38996 0x217c59f836f1082 0xcbc4258371108e 0x1a7a05bc865016e) (w 0x16343658a4d93e2 0x1a4c31f86a110ae 0x218c43088651086 0x1b5c36c820f0bfa)) (q (w 0x2ed637e8aa710b6 0x2eee34f8baf0a05 0x2dbc42a8bbd89b2 0x211c3498bb110a6) (w 0x2dbe093885f10a2 0x1b0410c85530245 0x2dbc43186d7078e 0x50402c88430b1a)))))) (q (q (q (q (q (w 0x216c42b801d0bfa 0x2d7418f80e310ca 0x211c1cc8bb50656 0x2ed6197884b10a2) (w 0x1b042a9855b0245 0x2efe00580130dae 0xd125e0c3950529 0x16345b74bc382f2)) (q (w 0xcac0a080591086 0x211c1218295072a 0x215c5df886310be 0xcbc425831d063e) (w 0x2dbe42d85fd176a 0xcac5ae8ab1063d 0x2f1652689b69563 0x21945b78b7f1561))) (q (q (w 0x212c42f8851108e 0x2dfa5b7cbb5065e 0x212c4238bb510be 0xc6a5bfc0b7065e) (w 0x14025e3c02d005e 0x203c3ca87c51706 0x2f261fc869f0fde 0x1a4c2c68a7110a6)) (q (w 0x219442b88631086 0x17f45df81a30b5e 0x154027805b10b6 0x2dfc18f825700ae) (w 0x2dc5da8b6f0492 0x217c426832f1096 0xcdc12c884710a2 0x11ac23785da816f)))) (q (q (q (w 0x34c30781a38146 0x13c5d185c10a1e 0x95c00b813d00aa 0x29e427445af8612) (w 0x136430086930d3e 0x43c08985ae94e3 0x96418e831f053e 0x2a9c1e183c70db2)) (q (w 0x95459f45af843e 0x21d44418a7993b6 0x29c449e4b6f86de 0x29c44bf4b7f929a) (w 0x276c12a8b3f133e 0x2dbc2a080eb16fe 0x24e44b88a7894e3 0x9544ed4a79822e))) (q (q (w 0x29e4538895116ee 0x2ee2538c6d906e2 0x220c4ca89a70bfa 0xb0459f8b7712e2) (w 0xd1c10f8a710792 0x29c62d7811706de 0x29e630285fd12b9 0x2dbe349869512e9)) (q (w 0x1cb43f187f70d3e 0x143c02f8a7904c2 0x87c0b381630a16 0xc8419482350492) (w 0x16be2d78a7106e2 0x1afa396ca8913b1 0x1afc4d147e38c5e 0xa7c14a8b7f8c36))))) (q (q (q (q (w 0x2ed65bb831d0796 0x2a125dfc58d1789 0x2e744b28bcb8956 0x26b44d48999107a) (w 0x25b426c897a979b 0x26041fc8962979f 0xc9619285ae97a3 0x16be4bb84d91309)) (q (w 0x260a5b3c97f16cd 0xd1c1b8887b1772 0x4f40a98ab11386 0x1814558cb670656) (w 0x166c4b4893d141a 0x2ec25e9c50b0b5e 0x49c09d889b0b1a 0x1b5c3894bd58656))) (q (q (w 0x163418f8bc5176a 0xe541cc889b167e 0x2f3c5ea83870736 0x13644b88a090c0a) (w 0x166c34285af17a6 0x1c4e285821f0622 0x2f4e14a82a901b5 0x17040af89a3179a)) (q (w 0xc7c36b86d9076e 0x87c5bb8bb5063a 0xe541cd83870a1e 0x2d944334bd58732) (w 0x1e3418f80eb021e 0x226c4528805167e 0x2f1434f858d0fe2 0xe1c2858bd50d26)))) (q (q (q (w 0x143c53c83990736 0x2f544d38b0897ab 0x2a5a584c3950732 0x2ee449c4bd5848a) (w 0x914549895110ea 0xdc41958a7917aa 0xc7c19089c3068e 0x142c584832b02a6)) (q (w 0x1c4e19287130a1e 0x1a7a52ec2c314b9 0x1dd63ba87bb0ff2 0x28343028ab11309) (w 0x142c3898969127a 0x2a4a389c3250b36 0x2d9c19547bb927a 0x1b5c4cc4ab18f76))) (q (q (w 0x163453c8bc5176a 0x25b445089bf0d2a 0xe1c10f89451336 0x2c261cc83950736) (w 0xe5435586d71769 0x1b645e64b678732 0xe541cd8387176a 0x2d925dacb670732)) (q (w 0x1fc443388050f1a 0x13645e2869f0b1a 0x2efc44d4bcd8d2a 0x26fc5da8bcd0d26) (w 0x5ac1cd83871746 0x45c081810f01d6 0x24e25dac21f02ce 0xe1c5da8951179a)))))))) (q (q (q (q (q (q (q (w 0x43c0758b670736 0x2ed610f8167022e 0x1a545dfca8916c9 0x25dc2d789ad1112) (w 0x45c58485fd176a 0x5ac075810f0206 0x2d9c5c38ab102ce 0x1a7a2d7c327043e)) (q (w 0x45c27b4b09975e 0x2ed634a8bbc96cf 0x16342fe8b671272 0x2a4c1eb8897128a) (w 0xcac093813b152e 0x87c5c38ab10b5e 0x2ac61de8b5e8b5f 0x105a5eac58d1779))) (q (q (w 0x11942e74bd78956 0x2f6623780a288cb 0x5c2379c6f30011 0x7640ce819f012a) (w 0x5c60348416812b 0x16ba5edc2f1167d 0x2f544bf4325864a 0x16be093813b114a)) (q (w 0x2a5c44b8bd51271 0x49c09d8a930f76 0xc9638983248f77 0x4ec5ce8bbd1305) (w 0x26cc0b64713824e 0x2e8c09e813713b6 0xf241cc8b3e912f 0x2ee44b84b9d8796)))) (q (q (q (w 0x2a4c0b38117177b 0x269c44189a3170e 0xd1c1b8836f1292 0x2f7610f83cb173a) (w 0x2f7e4d582e1107d 0x2a4c08b83d709ed 0x29c41954be18f76 0x26cc170883294e3)) (q (w 0x2f7a5f1c93d1302 0x20c25f2c9551366 0x24e44b989b305c2 0xe6c5f18be5179a) (w 0x40c08b8a71070e 0x59c0b580eb021e 0x87c3498b8717c2 0xb5c12f8bdd0db2))) (q (q (w 0x225c41e4be1864a 0x2f844a889a905c2 0x87c5ee86d70db2 0x225e192825f05ae) (w 0x269c4418bbd1345 0x2e741a3837106de 0x2d0c3dd4bbd8796 0x35a3ddc69302a6)) (q (w 0x183c12b82cb0346 0xbc195804f0122 0xc7c190836d0766 0x226a0d1c1631386) (w 0x2f344bf4bdd8b1a 0x2f36121829512e2 0x2f344d38bd317bd 0xe541cc83b3063a))))) (q (q (q (q (w 0x57c53883870736 0x1eec0d180eb021e 0x170436c850f04b2 0xb5c12f850b177a) (w 0x1eee44b821f064a 0xe5418e82a90529 0x154057832b16ee 0x57c4ed80db01b2)) (q (w 0x1a54389883d0346 0x25444d4897505c2 0x1b642e087bb1346 0x142c2878bbd0dae) (w 0xb5c10f8259112e 0x17c20d1c32504be 0x91418d432587f2 0x225e05680d88f77))) (q (q (w 0x2782538c6070cfd 0xa341c14bbd871a 0x2f4e5a18a92979b 0x4f454989db1685) (w 0x144025849697bf 0x11340748651003a 0x152c2de85b1030e 0x125e31786bd0aae)) (q (w 0x82c0b48321005e 0x10525f0c295042a 0x12ac31f86650ee6 0x2f7e48e8bde8ee7) (w 0x2a1a5f1c1a30666 0x17641c18429051a 0x2ecc303867f0c5e 0xe0a5f2c2a70996)))) (q (q (q (w 0x13c195833f17c2 0xa9c0178be50122 0x2e8c0b48321063e 0x2c242804be5842a) (w 0x136402e83f517cf 0x248c1678be98b1a 0xda414a82550656 0x224c49587e306f6)) (q (w 0x13645df4beb8d2a 0x2fb64918bbf8d2a 0x276c4908beb125e 0x2f94075811702b6) (w 0x21c4105892b123a 0x97c170892d042a 0x2e8c414825905ae 0x68c199891d17c6))) (q (q (w 0x1f8437d869e84bf 0x187c49086630d2a 0x18fc2a586bd13e6 0x249c49681870bfa) (w 0xda414a849701d2 0x854105892b123a 0xc841538169005e 0xd040744497863e)) (q (w 0xa9c10a84970706 0x24b224bc31f0642 0x248c5f0858d1796 0xe1c19f8383124e) (w 0x26fc027891f0656 0xa9c0178497003a 0x24ac0b48321063e 0x85448e8ba31052)))))) (q (q (q (q (q (w 0x2fa2153c20b1126 0x249c49182cf0bfa 0x1a5419982550656 0x198c3ee878c892f) (w 0x187c31f84d909d2 0x1afc49389230a4a 0x1f8c49686010d82 0x224c4958497158e)) (q (w 0x249a24bc6950666 0x24bc5f686fb8bfa 0x56c4ed8921092e 0x247415380eb022e) (w 0x854438820b17c6 0x97e12f81a30666 0x24ba153cb0b0641 0x2e143f94497977e))) (q (q (w 0xccc12f89308fbb 0x18bc307425f8346 0x281c1ed85e10bc6 0x2b1c1d088930b1a) (w 0xfe4075892b0632 0x1cb23f0c91f124e 0x1f843608b0b8a4a 0x248c24b869501d6)) (q (w 0x247c19586051262 0x21c44df8921009e 0x43c081811713b6 0x97c0b3816b01d6) (w 0x964199891d17c6 0xe1c195425f8346 0x1b444edc2490fc3 0x1cbc170863f04c2)))) (q (q (q (w 0x1fd43b1892d1026 0x24bc3f987fb0da6 0x17f434a8bb90d3e 0xd1c27a89271242) (w 0x1634190831f046a 0x16fc02f88711126 0x59c0b4820b042a 0x24745ef8ba31052)) (q (w 0x1cbe31f86628b7f 0xf6c2928a3d0d85 0x198c27584e90c3e 0x1f7c3c682e10c7e) (w 0x1b4c3fa8805125a 0x1a7c49787f30fe2 0x3ac49385fd177e 0x136434a810f10e2))) (q (q (w 0x20a42df81171242 0x248c48e8bdf1746 0x97c0d183331262 0x150434c8bbc84bf) (w 0x44c5a145bf86aa 0x2e161fc8926947b 0x2e8e2a083551779 0x1d825e5c3f90ee5)) (q (w 0x54c5e947618ec6 0xb2c0e94bd3923a 0x82c5efc3a10656 0x2f862b8858d1126) (w 0x2f9a5f1c2c10655 0x2b1c49383f917c2 0x136434a892b063e 0x2484491860517a6))))) (q (q (q (q (w 0x97c2cd8a250a16 0x2e142804be58346 0xde25f0cbe117d3 0x2f8418f83471772) (w 0x1a7c3f7880f0f2a 0x136434a8be5125e 0x2484491860517a6 0x97c2cd8a250a16)) (q (w 0x12ac3334be58346 0x28c06d882905c2 0x187c31b892d060e 0x1b0436185c10da6) (w 0x1494563831d0486 0x1e343ca84e917c2 0x1fd4402880f0fbe 0x1a7c3f987f10fde))) (q (q (w 0x136434a892b04b2 0x2484491860517a6 0x68c2cd8a250a16 0x44c087815d01d6) (w 0x125c12f8be502be 0x2f94075810f10e2 0x1814491850b1242 0x97c0d1859b144a)) (q (w 0x19ea0d1c1a31262 0x140a12fc6bd0b6e 0x1a842c68b47156a 0x68e19981a2860f) (w 0xd1c1b78bb91081 0xa5415586be892f 0x21822dbc3950732 0x2da3c6c81b05c2)))) (q (q (q (w 0x13645be40b78346 0x1e561cf8b688347 0x2ad610783970791 0x2da3e3c7f50f8d) (w 0x13645b240b78666 0x17cc57e4b698d26 0x45c4628bbf0a82 0x1a84118832101d6)) (q (w 0xdc41b788df10d6 0x8c418e88c911c6 0x211a57ec0b7116e 0xccc05b8afd066e) (w 0x2bf62a984f4816f 0x2ed4484850b022a 0x2a4c44889190b1a 0xcac30081270276))) (q (q (w 0xf2417882c1122a 0xdd41b282950732 0x166c53489010dae 0xcbc48989050666) (w 0x2f544484b7d816e 0xcac5e9c1270276 0x2e245bd82c30582 0xd1c4898bb910de)) (q (w 0x1a4c5e94be18d26 0xc45db84fa97a7 0x2414549811502da 0x2f142b885c897cb) (w 0xcac5d683870a4a 0x2e7c082801d009e 0x24145f2816702d6 0x2fae484850b0d26))))))) (q (q (q (q (q (q (w 0xfe40b3850f120d 0x9543e285f11552 0x9245bd880f0c7e 0xcac43787ef122a) (w 0x2ee434f86d90766 0x244c4828be117a6 0x2423e2c693068e 0x4144d989bf009e)) (q (w 0x59c0b58b9f0656 0x2fac28583b317ca 0x243c2fe87c51212 0x9645be89171232) (w 0xccc2cd8a691202 0xd1c05b832f120a 0xdd41b282948f8b 0xcbc3e2890a9553))) (q (q (w 0x1a4c5e247c5816e 0x2f862c6889096fb 0x1a4c1c3839b178a 0x241c5d8890e978b) (w 0x4542c6816d0102 0x49c09d8a931122 0x2a4e3008693120a 0x2f4c1e386d7122d)) (q (w 0x245a5e9c919064e 0xe645e2829516ae 0x244c1e583c7072a 0x15c42c68b2e97cb) (w 0xb0412b86cb00aa 0x1fd41e1832b1026 0x1fcc3508bc50c7e 0x1b6434f8917122a)))) (q (q (q (w 0x1a545e98be50dae 0x24623f9c90f1232 0xb845e547f597ca 0x26cc4df88271476) (w 0x59c0b5810500be 0x1b6448b89151526 0x242428587f50dae 0x246448785fd0fe6)) (q (w 0x166c534890104b2 0x2dc19789050666 0x2dc197890b0f8a 0x1a7407d8b648f8b) (w 0xa1414683848fe7 0xe645f183c88feb 0x26fe26c89f69367 0x13da4fbc69b1735))) (q (q (w 0x4540b68a938062 0x2e6e1cd832a965f 0x1d8c38f4bc58492 0x2f2e09d81668e3f) (w 0x1b322e9c5d30d79 0xcdc4254bd38d42 0x2dc3e28be3865e 0x1f1419788b28f8b)) (q (w 0x1a845a340b7816e 0x2f963108adc8f8b 0x2fae285855313e5 0x2f6e5ce8bdb1755) (w 0x26da5f6c371063d 0x1545a64bef8b1a 0x2fc602a879c969b 0x194a32ac61d0ca9))))) (q (q (q (q (w 0xf6420346538c3a 0x10161ec8404880f 0x95a1f9c3d707e5 0x186c31d42578466) (w 0x91e11882468c77 0x2972543c61d150d 0x43c4e14a5d8462 0x18a6309862897e7)) (q (w 0x18aa316c6130c59 0x8ac126462b8c26 0xc3e116830e849b 0xf821f1c3cf07c5) (w 0xf4420043e1879e 0x193e30a864e8803 0x1742326c6150c99 0x50452945d18c2e))) (q (q (w 0x2a5e4718a9694a7 0x2d3a1bcc8b706f1 0x1a645b24b4f8256 0x2d5e1bd8b5696cb) (w 0x2b12233c3d708cd 0x8345d34ac58c36 0x2f5634a8bd4974f 0x2ce2240c5890901)) (q (w 0x1a643c74b398a76 0x16be34a85ae8f1f 0x2e025f2c61317c9 0x8345d24b818c2a) (w 0x1dce2fb8772974b 0x2e82389c6950e25 0x1bbc0044ba18016 0x1b9e37380088ddf)))) (q (q (q (w 0xa0a004c6ed0011 0x1ccc14146ed8e62 0xa7639d829c8507 0x10e2187c741061d) (w 0x1de421c47318eee 0x1cee3be84388e67 0x10e23a0c77f0871 0x1e0c24144398f02)) (q (w 0x1dde3d0851a8907 0x146a3bcc7a30a35 0x1efc2e8451b8f4a 0x1dfe3e185d08efb) (w 0x1a422e8c7c10ba1 0x203c24146918fd2 0x1dde40787768907 0x1a423bcc8050ef1))) (q (q (w 0x1d8c38e4691900a 0x1c263b187088e3b 0x1bb214ec7630539 0x1ff439846ed8ffa) (w 0x1b9e3ff86e68e63 0x1cca141c7ff0505 0x1fb439347338ffe 0x1d3e3f6874e8e4f)) (q (w 0x1db23b1c7ed0ecd 0x1fb43be47678fda 0x1da63ea87688edb 0x1cea004c7d50011) (w 0x1ebc382473b8faa 0x1df63d787868e0b 0x1d02377c7af0ddd 0x1d7c3ae47418f5e)))))) (q (q (q (q (q (w 0x1c1e3af87068ebb 0x1caa38dc75f0e35 0x1d7c391472b8ebe 0x1d7e4a4801c8e47) (w 0x72221c4430039 0x22e400e43d787ae 0xf361e6801c8f03 0x721ecc3d90039)) (q (w 0x112400e443d887a 0x1e0e475801c8893 0x723c3c9350039 0x247400e47a19272) (w 0x1e964a8801c8f47 0x723d7c9550039 0x24f400e47bf929a 0x1f0e4a2801c8f83))) (q (q (w 0x723eac8510039 0x241400e47e99282 0x1ff6416801c8fdb 0x113200ec8750039) (w 0x22f4226401b8036 0x46008844c8fff 0x1ffa00bc0170899 0x235c3af444d91ae)) (q (w 0x1e0611387808ebf 0x1dfa1e6c8bb0799 0x8bc2e8477f845e 0x1db6117876c8ba3) (w 0x1e1a3c1c8af0f05 0x23143d047879182 0x1e8e45b87a28f43 0x1eba3d2c8df0f49)))) (q (q (q (w 0x236c3df47af91c6 0x1f0646487c08f7f 0x1f523e1c8d10f85 0x23343f447d5908e) (w 0x1fb645987ec8fd3 0x723fec8230ff9 0x17ec5d8401d90d6 0x20161e78be48fff)) (q (w 0x203e09e81370f45 0x208e26586071649 0x181c26583ed0865 0x4f409b83d6905b) (w 0x21d611e832090a3 0x22e608281150f05 0x22f6265860d0861 0x241c46bc3f9121d))) (q (q (w 0x137c1fd86e891d7 0x243a482c5030a0e 0x10ba48ec9150c7e 0x4dc09e885107b2) (w 0x24e611d8320926b 0x24f61a7835510dd 0x2a40e08b990389 0x4dc3c141c5838a)) (q (w 0x4dc3f64941827a 0x1f743334945827a 0x25262ff84ab0d3e 0xf1c17782fb1781) (w 0xe641e4494d8796 0x253455482ef12a3 0x2c961ed84f892ab 0xa525ccc4a7082d))))) (q (q (q (q (w 0xf0a5d8c2fb05de 0x15d453e4be5870e 0x1274251843894fb 0x15de2bb85a4893b) (w 0x2fd63a087cf0c59 0x13925fbca030b49 0x75c1e34bf98a4e 0x149c2ba85a497f7)) (q (w 0x2ffe1cd88aa97fb 0x13a22bbc5270aed 0x1ec450889dd137a 0xf5a600c5a50f66) (w 0xbec0514c03815a 0x11ac05142fb88d6 0x42c08f83cc980b 0x3026201842a980f))) (q (q (w 0x302e2b0811d09e9 0x1e8a1f2c55d07c9 0x303600880170036 0x2922607c09901b5) (w 0x168c32286a90a62 0x304653e86d10d9e 0x13a244bc073112d 0xe4a609c6c30a4a)) (q (w 0x16aa3aec75d0d52 0xe3c3674c158946 0x186435789a0982f 0x1d4c1ae4c198c26) (w 0x307635286b09837 0xae43664c1f869a 0xf3c2724c21856e 0xae43684c2387a6)))) (q (q (q (w 0x1cc43c242b7856e 0x2ea23c2c4b10573 0xb345634ba98742 0x3072612c2330c3a) (w 0x11c2f74c1d8692 0xdc41b78886984f 0x309e0228c269853 0x26b4615c3710639)) (q (w 0x186430a86ca985b 0xe2435486ce985f 0x24c436a89aa9863 0x133433c4c33935a) (w 0x30de266842c986b 0xf5a035c06b0829 0x16045be4c39807a 0x30f657987f89877))) (q (q (w 0x2dde1b888df16ed 0x30e261fc3870d9d 0x24ac6064c398462 0x310635486cc981b) (w 0x35a621c7c90fed 0x11544dd44bf897e 0xa6c5824c4588a2 0x1f663ec864c988f)) (q (w 0x1f023a5c3530e95 0x25fc00d8011002e 0x312e1cc83c49893 0x2a7a626c39b0789) (w 0x2aec2d54c4f8216 0x314608e831e9577 0x1f5c3264c5386de 0x315e1c383c498ab))))))))) (q (q (q (q (q (q (q (q (w 0x26b25fbcbf7136d 0x2b3262cc8a90b02 0x31762c08c5b8d42 0x2cfa5fcc4db17f1) (w 0x2e9c5d28b5505a2 0x14cc2d24b55841a 0xbf41788294974b 0x317e118831c974f)) (q (w 0x318608e811f0039 0x317a608c6471821 0x3182631c86b06de 0x42c27b4c618216) (w 0x319e50984e898cb 0x1ee42d24c698b4a 0x31b631f88a098d7 0x280e2d28a030d95))) (q (q (w 0x24da637c6a10d95 0x11cc2f54c719846 0x10444994c7388ee 0x26fa63ac3d1079e) (w 0x1a2454d4c778d2a 0x31e653b869e9537 0x31f62d28c7b8f6a 0x15a263fc34f0d5d)) (q (w 0x223a2b4c56f087e 0x143454f456f8afa 0x1a7c2fd88ed1903 0x15f44784c83822e) (w 0x321e3dc87f8990b 0x23ba644c3e916cd 0x322e34284d91906 0xd1c47e8bbd0671)))) (q (q (q (w 0x1bbc18f862f0ea2 0xf6c01480eb0bb6 0x23a445684e509d2 0x43c53047518622) (w 0x14d447e886d191b 0x23bc47d87510a66 0x1a7c64185f30bea 0x322c0978131143e)) (q (w 0x29dc095884911ea 0x23bc51c8c808ea3 0x26bc47687510d2a 0x4ac42488f51916) (w 0x323e5598a770622 0x23f40f6853b1399 0x187c3178b2910da 0xfa447385db18a6))) (q (q (w 0x212447688fb066a 0x1a2464585fb0bea 0x1a7c2f984d911de 0x29dc47a8c918d0a) (w 0x325638881329927 0x13a401480df0012 0x51464188ef09ca 0x320e47a88e9115a)) (q (w 0x323c2f68bc5111d 0x1a7c2818683024e 0x29dc55987c71926 0x2ace47a8b2911fe) (w 0x35c06c802b0145 0x9242fa85ec978b 0x223c09c832b11ea 0x1b443438387071a))))) (q (q (q (q (w 0x324e4ee8a7b0d96 0x1fbc649863f11e9 0x2d7418f81030f06 0x23ec36987e29927) (w 0x2b6a649cc93192f 0x324c4798c9983e6 0x1ee4188831f1472 0x324e646886d0ff2)) (q (w 0x1b2c47a8689135d 0x209417986790c7a 0x12a42ec85d711f6 0x143447688f1094e) (w 0x149424c89f309f2 0x27744e285a50b52 0xc843fc87b90fde 0x22bc47c8c93158e))) (q (q (w 0x7cc56d8a3911de 0x1fe43dc8c8d10da 0x2ecc4764c9b8622 0xb5c478850107f2) (w 0x1d8434486c9075a 0xd1c3f789c50ff6 0x1b2631e86d31926 0x143c5c8801b0311)) (q (w 0x72c47685950b26 0x140416583f903a6 0x82c09d84d90656 0xe1c1c6888f11e2) (w 0x27744e286c90d9e 0x2b1c1b48c8d0fde 0x2fac47788f91926 0x19f2364c8af0da6)))) (q (q (q (w 0xb0426585ed0be6 0xcac4768249184a 0x49c343838707f2 0x26e436586d10a02) (w 0x2fac47786c909b2 0x277453d89c50da6 0x22bc47c8ac70fde 0x1b2664988f111ea)) (q (w 0x924612c1270655 0xe1c649c5ed0a06 0x1b2c36886870d12 0x1b2447d863f0bea) (w 0x29ec4e288f511e2 0xc7a364c7ef13ba 0x69c0514c9d821e 0x364151803308da))) (q (q (w 0x123420341a781a6 0x327e03b8782891b 0x32860b3816b0206 0x328e4728b871282) (w 0x18e435f4ca5865a 0xe5455482950c73 0x329447386d70732 0x329e28788af11f2)) (q (w 0x59c0b58101193d 0x23c264fcb971282 0x1dc45c88ef13ee 0x327c436816702d6) (w 0x27dc08a88ee9953 0x250404088f102da 0x23fc64f886d1952 0x44c0b649f7870e)))))) (q (q (q (q (q (w 0x32866508ca98102 0x329c47e89f71945 0x25024fbc88f0a1e 0x143c0b3816d0102) (w 0x328e2878ca2994f 0x23bc2c68541137d 0x49c4a0811511e2 0x2a9a655c69301d6)) (q (w 0xcac03b82570fea 0x21b447f8cab02d6 0xc4419688e7193e 0x223c28786ab1946) (w 0x23d23facca713ee 0x2f5447f4ca38bea 0x45447888ef1946 0x23ec4d981271282))) (q (q (w 0xf241b28aa9174e 0x329447386d7078e 0x27dc65387f511fa 0x143c45788f9111e) (w 0x73c249879c8feb 0x239c1cd81cb0656 0x23943c1832d01ca 0x5ac6508077010e)) (q (w 0x1e7609d8b9f02ce 0x25023fac50f0fea 0x32860a789f79686 0x2ef4477852513e5) (w 0x23fc1aa88f11746 0x87c47386931747 0x82c447821510da 0x16d25dec8e50a1e)))) (q (q (q (w 0x17d464b45b18b62 0xc7c51c86950d3e 0xb4453f45b591ca 0x17cc2fa832b11f6) (w 0x1a543c1869f04aa 0x239451c81030226 0x18bc36986bc94ff 0x152c2fa88fb192f)) (q (w 0x3a434a81870d3e 0x1dc54f878311de 0xda453f81690102 0x163436485b5158e) (w 0x22bc47c88f511e2 0x223c10a821f11ce 0x328428781d70416 0x23fc5de88fd11ca))) (q (q (w 0x1fd410f88e7065a 0x1634364869e8b6b 0x23d447886950bf6 0x239c5f588ef11fe) (w 0x75c105821f111e 0x29fe2fd869e8feb 0x1a543648bbd91ea 0x2fae47f858d0d93)) (q (w 0x32864ff8a3902cd 0x1a542fd8b0b0d85 0xa5447a831d0556 0xcac1d0839f158e) (w 0x74a652c8af11f2 0x271428085710f2a 0x1a542fd869f0fde 0x2b1c47a831d07f2))))) (q (q (q (q (w 0x1e0c652825500aa 0x23e407581030226 0x1fd465084d9115e 0x2f7a3cac59b0622) (w 0xc7c3648ac70ae2 0x23e45f5888f0f2a 0x328447888ff115e 0x1b262cd83110fea)) (q (w 0x74c4e285710a01 0x1a7c1d080b10fde 0x17ec1fc888f104a 0x23d40ed81ef0d2a) (w 0xc7c5308ac710da 0x23c426c88af11f2 0x166c18887f51942 0x76c4474beb8d92))) (q (q (w 0x2fac087879510da 0x16d447688f10d92 0x25345ab83088d93 0xdc45ed8b9d1366) (w 0x1e5645788f90dae 0x1fd43ca86c911cd 0x2502364c5b511da 0x1352364c6c9147a)) (q (w 0x121c2cc843f13a6 0x14943cac5cf0b92 0x23fc447858d137e 0x4c04847f591e2) (w 0x2e7c0b3816b024a 0x63407d87f5024e 0xc223fac4e111ca 0x1b141cc82a5854a)))) (q (q (q (w 0xddc2ad83c71756 0x87c36b89551532 0xf1a5abc8f9115e 0x4ec1cd89b31552) (w 0x239434b87f497d7 0x154c3ca47f590da 0x1b123cac7f511de 0x2aa4152c3cb054a)) (q (w 0x17fc5ea81271366 0x22bc47f895511f6 0x2e9c4a847f591f2 0x32965d583651552) (w 0x23ec3fa85ff1615 0x27fc47880fb194a 0x21b45f5888f0f2a 0x87c36b895516ae))) (q (q (w 0x2394196869711ce 0x166c45788f90d92 0x23fa364c5b511da 0x23d23cac541175a) (w 0x1e563ca87f58bf6 0x239c1aa85b511da 0x23f410a886d043e 0x2e8c4724b0b8d92)) (q (w 0x82c447832d0d26 0x854436821f11ce 0x2c2c4ff86c911fa 0x2f7c4474b0b8b36) (w 0x277428087c50ae2 0x17ec34f87ef138a 0x23c447a84d907f2 0x25041b38ca111fe))))))) (q (q (q (q (q (q (w 0x23e40878b43063e 0x2394349859b115e 0xa34027825696af 0x25041c1832b02c6) (w 0x2d0c153831f1682 0x2e8c3ca8a389747 0x23945ab886d06aa 0x23f42da88ed065a)) (q (w 0x1e561d28b0b0d92 0x2d5e0b38b871281 0x5ac5c3c1151281 0x166c47789ff02da) (w 0x2efc4364ba39616 0x5ac4a0810d11e2 0x3ac58586c911fa 0x17c44ed86cc9943))) (q (q (w 0xfe4653c6a10c7e 0x277447f88f51957 0x23c434f87ef14f6 0x23f434c8ca102a6) (w 0x32b62da88ed0d92 0x1414657c3f911e9 0x136434f87ef138a 0x32b40b1812711e2)) (q (w 0x16d44768ba30d32 0x23ec58586c911fa 0x16d447688fb0bfe 0x23945a5886c9747) (w 0x2eac5ed89b316f6 0x1b6435088af11f2 0x32c63fa88ec995b 0x5b46508cb38b6a)))) (q (q (q (w 0x2e1c4774ca19616 0x2c2c0b6816b1942 0x2f5409d888e970f 0x27fc4788cad024e) (w 0x2e8c65988ff170e 0x2c2c36488fd0b36 0x2dea5c3c79511ce 0xd1c5dc886d1366)) (q (w 0xf1a5d1c8af11f2 0x2e8e5d18ca18736 0x74c02580c90121 0x2d641e140c9876e) (w 0x23e45e3831b0192 0x12c3c140c9915e 0x6b40bb81d30056 0x2d2c436839b0362))) (q (q (w 0xcaa015c0c911ca 0x74c4368b7b0596 0xac1a383b31772 0x5645d185b90b66) (w 0x2c2c45788f902be 0x1a845c3879511ce 0xae2da86c911fa 0x4043c1804f1735)) (q (w 0x1b2447e8bbf10da 0x2e7c5c3879511ce 0x2c2c015816701d6 0x12e1fc87728057) (w 0x1402015c13b0055 0x1a7c3f789c5195e 0x223c2c684d90d32 0x23b436488fd0056))))) (q (q (q (q (w 0x19fa015c8f10b6a 0x1fd401540c98c62 0xae47f85b511da 0x29ec47a89411955) (w 0x17fc34f87ef13ba 0x23f434988ff11e2 0x2cbc2da88ed0d92 0xac4ff8b0b11de)) (q (w 0x2e5420a45b38b36 0x23d41a383f9175a 0x1a7c3fc8af31756 0x17c58588af11f2) (w 0x166c01589ff170e 0x23fc36488fd0d26 0x239c36c85b511da 0x16cc47d87f50f2a))) (q (q (w 0xae47885b511da 0x2af22d9c6ff062d 0x2ca447a85b587f2 0x23b441281f10952) (w 0x5ac02f807700de 0x22e408a894111e2 0xac479811110da 0x5ac03b88ed0fea)) (q (w 0x1b2608a88b91282 0x59c0b68a931281 0x272c2d346c98d92 0x1dce34485028b4f) (w 0x1e562d28a010a05 0x23b24e5c3f91439 0x149425484f307d2 0x1fe43dc85a50b52)))) (q (q (q (w 0x16a24ffcc850d3e 0x27fa55ec69f190e 0x209434b81d70be6 0x2c2e104888f0436) (w 0x2cbe2c086a11671 0x22e4217805b0655 0xfa427b815b029e 0x27fc47a85fb11da)) (q (w 0x223c10d882503ae 0x2c2c34b88b98412 0x1a84565881093ff 0x2b2e29d8359136e) (w 0x1a5c565863911f9 0xe5414a88ff0b02 0x27fc1c383b10732 0x82444788af11f2))) (q (q (w 0xcb4473821310da 0x27fe01588f30d92 0x2c2c4ff83b91171 0x1b24196869711ce) (w 0x2ce21dcc02b11e6 0x21b444787f30d12 0x2b32364c2130412 0x1fcc1ac88b98d12)) (q (w 0x16943d98a110d3a 0x103434f49ff8a66 0x23c426c850109ca 0x27fc4368c9f11da) (w 0x28444e28a770d92 0x16943d987b10f6a 0x2f2a206c5330d3a 0x15f4274888f01d6)))))) (q (q (q (q (q (w 0x223a364c8f109b2 0x2d2e1048b0b990a 0x1b26299869d0d92 0x23b45a5879d1615) (w 0x28443d985ab0952 0x23cc299840d0d92 0x1b261dc88ef0056 0x2b8c3cec4d911e1)) (q (w 0x21b456d87b31422 0x2d2e4798b290426 0x23b45acc5ff0d3d 0x21b43da8c9f14ee) (w 0x1a742568a5f0b52 0x2e5636a8ca4970f 0x23c45c38ba391f6 0x1b2447e8b291696))) (q (q (w 0xac47988af11f2 0x2af2364c3b911de 0x31da5a5c5ff094e 0x21b407581270a6a) (w 0x21c64f816d02d6 0x1b5447d8b4b11da 0x22bc47c8b2912aa 0x10325c3c21b11e2)) (q (w 0x20945c388fd1652 0x1a7401588f30d92 0x5b2206c3b911de 0x209408686c980f6) (w 0x223c0ee81e710da 0x2e1e0eb89410276 0x209412b80b10395 0x21b40ee81f1111e)))) (q (q (q (w 0x13c3c1810101ca 0x5ac0b38b9f0656 0x23cc20681d7170e 0x13643ca440d8056) (w 0x2f2e09388f11652 0x1a7456683151801 0x1e0a652c6a10a66 0x32ae412806f0202)) (q (w 0x79c0b58167173e 0x329443681d7170e 0x223c2c08387165e 0x23cc1dc88ef0736) (w 0x329620688ff0056 0x7740f38cab10d9 0x23b45a58ba29957 0x300429a886d193e))) (q (q (w 0x59c5cf80eb1956 0x160445788f902d6 0x327e29a8c009747 0x75c109886d01f6) (w 0x4340d84cab8d3a 0x149429a886d013e 0x2e8c4a08b871796 0x329447e8aa91956)) (q (w 0xa5447f888f0b02 0xe1c1cc83950736 0x23cc45788f9081a 0xee4477869d0056) (w 0xee419688e68773 0x13642be87948773 0x4ec5c388f1111e 0x2f1c3c1440d824e))))) (q (q (q (q (w 0x43c4fb4b87809a 0x23fa5d1c3b911ca 0x23f41a3853318ba 0x223c34a8a61063e) (w 0x7ec5d1816703fe 0x43c477802b11e6 0xee44728bf311ce 0x20941088b569747)) (q (w 0xee4472810f1746 0x4e403d878296af 0x81c0b3816d026a 0x81c09c816a9747) (w 0x18fc3684bcb80de 0x32ae1c68581194b 0x2e8c08981030f05 0x29dc6414ba39796))) (q (q (w 0x1ecc3da80471422 0x136456d8a1d0f2a 0x1a5429a88f11652 0x323c3ca4c838366) (w 0x23c456d84d90f6a 0x320c4478c8511fe 0x23bc29a83b911ca 0x21b401588f303e6)) (q (w 0x2e8c4124c8396ae 0x2e8e0ee81f1111e 0x223c478857d1371 0x223a647c1270272) (w 0x40c64281670412 0x1e0c1048b9e990b 0x32162c08c85111e 0xd1c1b88ae711f9)))) (q (q (q (w 0x44c5e38168995b 0x1e0c081831e978f 0x1ecc4e48cad178e 0x2e8c29a8c8515b6) (w 0x29dc5de4bc78d2a 0x12a42d58bbd8f6a 0x1bc03b882511da 0x13a2642c69502d2)) (q (w 0x2b6c3d98a110f3a 0x2f1c64280eb0d2a 0x23fc59485351746 0x239c4778535081a) (w 0x23945ab886d1906 0x103601588f30772 0x272a3cec0eb063d 0x2ca447a8c9b1922))) (q (q (w 0x239c47688ff11e2 0x21b41b88a9f1746 0x27cc605831f0a4a 0x103408b802b11e6) (w 0xc7a4e5c3b911ca 0x1340b64b57822e 0x17ec5d64ba382ce 0x23b45e3c8ff11ea)) (q (w 0xc7c2928347153e 0x2394206811713e6 0xee64e588fd0772 0x14d447e8a6110d9) (w 0xee428688ef0a66 0x10b2206c02b11e6 0x17cc1ed89cb8932 0x1ec45da84e50b46)))))))) (q (q (q (q (q (q (q (w 0x1e5c4e2857d1422 0x4e402c8c8f111e 0x1a5403b8163024e 0x2ba435b4c0b89b2) (w 0xd1c5a2886c95d3 0x2fb447e831f17e6 0x2ca404386a1104a 0x2fb40b188fd11fe)) (q (w 0x1a546058783026e 0xee4478850d11de 0x10345a1802b11e6 0x13a401486e6968b) (w 0xce4508874d09ca 0x169409781310f66 0x824447857d0f2a 0x22b41d28b4503ae))) (q (q (w 0x136434a814511d2 0xc44478850d11de 0x103401588f30772 0xf8421a84008e9b) (w 0x89426688fb0bea 0x4cc07f81b3031a 0x1c343b5870b0eca 0x17cc37386e5085a)) (q (w 0x1a7c1ed802901be 0x284453b84e509d2 0x1ecc3da83f5008e 0x22b43ca85a5143a) (w 0x1a5420488f311d2 0x5140b081d709b2 0x586478850d11de 0x1c34099875111fd)))) (q (q (q (w 0x139427480290dce 0x1ecc3da80471422 0x7ec3ca85a5143a 0x1e0c04380dd104a) (w 0x2ca40b08c0b02c6 0x10343a688e71282 0x51447488ad1686 0x143447784d90d2a)) (q (w 0x23cc1dc831111e2 0x2ca42d241618056 0x13a450887b303e6 0x23cc087886d0a6a) (w 0x23c426c86950056 0x584075850d11de 0xbec069440d8772 0x223c21680ad01b2))) (q (q (w 0x7c40ee8499104a 0x14042d285a307ea 0x239c59482fb90da 0x28444e287b3081a) (w 0x1cb427485f30f16 0x40c43687830a6a 0x5740af8113021e 0xac479816101d6)) (q (w 0x143447784d90d2a 0x23ca0aec3b911e2 0xb2c12b41619652 0xe6c19581cb081b) (w 0x39443681dd111e 0x23ea386c7830202 0x5e41e185f5174e 0x9545178b7b11ea))))) (q (q (q (q (w 0x23e41cd832b00aa 0x17d447d474d915e 0x364182875191ea 0x2ec404d80da968b) (w 0x2bc1958395052a 0x79c4128b4500aa 0x1c3417d874d111e 0xfd424c842d0076)) (q (w 0x1ecc28085a50b46 0x17cc3c58a11138a 0x54c0af872d09d2 0x1a5445788f901d6) (w 0x23c428688ef09b2 0xa1412385e0815f 0x179434f42fb84ae 0x1ed44ee8a770da2))) (q (q (w 0x79c2d28a1d0f62 0xe1c1cd88ff111e 0x209447a82fb0656 0x58c2138421010e) (w 0x302c26c86951282 0x143447788f1015e 0xbbc24880bc85f7 0x126406980db085a)) (q (w 0x13942d1809907b6 0x28443d8886d104a 0x271407d85f303ce 0x1e545da888f0f2e) (w 0x49c09d850318ee 0x302c17d808102c6 0x23bc26c8695015e 0x2be47288f10a1a)))) (q (q (q (w 0x21b43d98a1115c5 0x2bc0eb82130b4a 0x23c426c88f302c2 0x2be472850d11de) (w 0x18fc34f87dd0cc5 0x1b0c47a861f0bea 0x1b5416b88fb11fe 0x84c34a83c70786)) (q (w 0x1aa4524416186ee 0x1b44367847b0c8e 0xbee4e289dd0a02 0xbec3f78ca30d3d) (w 0x1a5447b88e9115a 0x2e5447d829709b2 0xe5414a88ff1652 0x84c0b083870732))) (q (q (w 0x14d429388fd10da 0x2bc29285330a62 0x574472832d11ce 0x23e428688ef11e2) (w 0xee401588f3115e 0x1ee460886d0815f 0x1a7c3f787f913ba 0x79c5a5415d8d2a)) (q (w 0x239404d8697104a 0x23bc088831f0362 0x23a445685ff02ba 0xddc10984a711ee) (w 0xe5414a8297070e 0x1604457839911f2 0x57647f839b111e 0x264065894102c5)))))) (q (q (q (q (q (w 0x32e0d882a30612 0xf0c06581110a21 0x1442065c21306ee 0x25040d8803709f2) (w 0x32c553832b02a6 0x23cc0ae821306ee 0x74a065c65711da 0x1584288415d8176)) (q (w 0xac05783b90196 0x1a7c34086ce8197 0x1ed44ee8a770bfe 0x16040ee85a90f62) (w 0xe1c1cd888f11fe 0x28fc2f84161894e 0x23d41fc863f0cca 0xa8e195824905ae))) (q (q (w 0x18fc3f78a7b0be1 0x1a5c47a869f07f2 0x9242ff837111ca 0xa8c1e142fb8656) (w 0x129c104813b05f6 0x28e45f642a38bfe 0xa8c47f42fb91ca 0x2ca45a581dd111e)) (q (w 0x138447882fb0d2e 0x23cc476851102c2 0x2bc1dc80cb10da 0x1a4c63d40cb8056) (w 0xcac02a840c8547 0x223c09d840d83a6 0x16ac2b881d703ba 0x17fc0b082a30b46)))) (q (q (q (w 0x2bc47684a70a76 0xac47980cb11fa 0x15c42068b0a82c3 0x31ec2d142a391e6) (w 0x23cc25382a3084f 0x58443682130056 0x17fc06588fd0d26 0x109a151c0af11da)) (q (w 0x4ec478888f0afa 0xac47984a70546 0x17fc06588fd0d26 0x1dea151c0af11da) (w 0x141c00f83f7120a 0x23a445681271282 0x32bc20a442791ee 0x1c36109816300be))) (q (q (w 0x1c3409d856f084d 0x1fbc3fc89c515e6 0x23bc08888f10d3e 0xa8c29985290a6e) (w 0x21b401588f3094e 0x32c47e869302c2 0x58605788ed0bfe 0xe6c4478c3b11fd)) (q (w 0x23cc2ff8161070e 0x23f405788ed0056 0x2ef42d440cb8196 0x86c34b88250952) (w 0x23e45ca82fb03ae 0x26ba0b0c4e1115e 0x29ec12482a39706 0x49c3f7832b138a))))) (q (q (q (q (w 0x2df43ff869f070e 0xbee1fc85fb0d26 0x23d417d816111f9 0x23ec478851111fe) (w 0xee405788ed0196 0x2eb2065c02b11e6 0x2ca40654161868e 0x1932065c02b11e6)) (q (w 0x16a2213c62b086a 0x14422b7c1e90afa 0x2bc1dc802b09c2 0xe1c4fb832a8773) (w 0x1a0c2f786cf0492 0x1a7c3e488170d02 0x26bc64d879b0dea 0x23d447f85fb07f2))) (q (q (w 0xcb44728a391652 0x23b401588f30772 0xee606588e7015e 0x23fc64d8c8b11e9) (w 0xee419688e51652 0x32c473802b11e6 0xbec47f40cb91e2 0x23b44788b2911ea)) (q (w 0x23cc06588fd015e 0x1ec0b140af8056 0x50444740cb821a 0x1c3608f8b428773) (w 0x1e0a3a6c3e909f5 0x21224a0c11f0216 0x23924fbc0af066a 0x2bc424833118a6)))) (q (q (q (w 0x28fe124832a9473 0x14ec4778a3910d9 0x2acc3da4a398a66 0x14942fa863f0b4a) (w 0x2fec36088f111ea 0x23944fb88e711fe 0x2c2e05788490662 0x16da56ccad90b49)) (q (w 0x23ea2dbc8af11f2 0x16dc5858b458fc6 0x23944fb88e71856 0x16de05788490662) (w 0x1fbc4e28a7b1925 0x1a0434386890d3e 0x18fc55988130d96 0x2db447888f50bea))) (q (q (w 0x30ac2db86d511f6 0x27dc47388af11f2 0x212419888e511fe 0x78c63545b7815e) (w 0xe6c4db888f102e 0xc1447d4ab3870e 0x7dc32f83c3104a 0x1a7c2d285a303ae)) (q (w 0x272453b87b90d5a 0x1a844088813102e 0x23f451c8ab30d26 0x27dc47388ff0b6e) (w 0x1b6a32fc0af1092 0xf1c1e18825060a 0x2acc2cd81d703ee 0x23fc2db88fd1472))))))) (q (q (q (w 0x2bc42489f711ce 0x1964252862a9617 0x3ac0dd819a9707 0x18ac22f831f018e) (w 0x239418288251706 0x23ec05788490662 0x17ec21340c78cb2 0x19e411184cd11da)) (q (w 0x23ec17380c70786 0x17cc32c81b3031a 0x1f3434f839306ba 0x1cfc3ab87d10ea6) (w 0x1bb438e870914ee 0xcec3de87b50506 0x2b342d2861f0536 0xafc31e8b0b139a))) (q (w 0x2acc32f89b70d96 0x23f435086931472 0x166c47b88ad0b6e 0x23fc19889f711ce) (w 0x63c0af1092 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,123706333667368),(37,314470925933311835585707646984),(53,99135754491495030974652441),(73,7379454324941129851014),(74,25942836127355921462632720756362311845709443399697),(78,39881383643390443131807643919503704200),(87,11275542568),(91,1843241),(99,846769095432716328),(100,9445818460806795862192),(101,5903665252851260727429),(161,86871620378757),(174,4503205020737253030085446568378502),(176,851250156950847580),(184,99135754491495030840434705),(209,38388006850642804537008153),(211,66800826099900788803485832),(226,26125523834744210752942738446213621525698821931025),(288,309521886338902317915691253780),(291,810742502202318980),(294,1324083581899038726),(299,95668787273862),(303,633901773564607956040443175088),(321,14499618255385133416482),(324,105565935476894),(334,130870204740245898366582796),(337,7261949420530040974526888299511846),(338,42540427909024748703890405990354649232),(339,12148121748),(347,1720444882952527919),(348,12433582936723997425730),(381,4686036001306805198921),(387,38388006850641155605127190),(391,1819486138784964626),(402,108202919607636519171989542),(435,8633927506343123763357),(437,9335106447525364908189),(444,7084401004151520624668),(447,129757942816937),(459,8633945526239057166495),(467,38388006895679902000398401),(476,756687759586164766),(486,80273342496835),(491,887298196832829572),(492,896305396087570564),(496,1459208065542299652),(497,1459212463857246212),(498,1139529467276402889),(505,954875284611965060),(512,12027736546106405347334),(514,13826064583),(515,13826056326),(518,8191210145025956765846),(540,15053020595190753755202),(542,923326993851793540),(545,932334193106534532),(548,986377388634980484),(550,119860593524899),(562,77379997225458082443272352),(563,633896030576569881606447734944),(564,15570935972),(576,14094852773211485626383),(577,124825649582289029129879566),(582,14966907014),(587,3914973049549123985351988359110680),(590,123314603042287727034376258),(607,72845418376549428609794188),(627,1531274456545656852),(630,15089914065743839068194),(653,126941712488478997090025498),(689,9445872508949925167261),(692,1135030266232471708),(695,12986944724889504325663),(699,12986944727088862855199),(723,14056855885013754445856),(726,314474553190377023139033096212),(727,8670658848408128520277),(728,1139534415749677217),(729,130870499888153826834022420),(730,2109625643747786017824911181217800),(735,38388006850642804872568861),(744,222108194725954),(745,1153060608465928389),(769,99136086609449551411879944),(788,1639378441600868428),(789,1639371844329504812),(790,1639378441399271468),(796,140754468438189),(797,1135039063399170220),(806,13503521126143398363182),(807,13503584177088541343790),(809,16108085454),(810,16040706222),(840,15385134060406556999730),(868,7969714099905478402181),(881,188188649182078803550041849860),(882,14351864145614343290884),(883,14499438098204019703812),(884,14647012050793696116740),(885,11400650838089163833364),(886,14352044302795457003554),(887,14942159955973048942596),(888,3318039),(889,15089733908562725355524),(890,3514711),(891,126035128903311658865688636),(892,314471832406338143370275766292),(893,105560163221545),(894,1153027620096827559),(895,3547445),(896,14020097521899197530204),(898,3318025),(899,3350799),(900,3547409),(902,14295670917),(903,3252503),(905,9297848146914051948629),(906,3350807),(907,12654610563498200170504),(908,3547417),(909,3350811),(910,3547421),(911,3547423),(913,3350817),(915,3252519),(917,3350823),(918,4280113050045236551700),(919,111225861386506744800010288),(920,14352044320389790793794),(921,14499618272979467206722),(922,14610298719827390726178),(923,14905446625006743552034),(924,115465033918152339079348286),(925,14794766178158820032578),(928,14942340130748496445506),(930,3416373),(931,42540184515162581868990440970974199952),(932,67102393593621030745907350),(933,170158797070213366351379405195609278300164),(934,990910679573143700),(935,3252537),(936,131952670482472),(942,123617351082568498106712094),(943,129202415255684),(944,3547457),(945,3252549),(947,3252551),(948,3285317),(950,218259904028738),(953,1540298698834763798),(954,22079766632),(955,124826092304153396034289690),(956,126035018123768025208995866),(957,14610298737421724516418),(958,3318097),(959,224307217981506),(960,80273342496803),(961,756685010740740136),(962,2271892346101135253292025345753104),(963,900800198816596040),(966,8855121781692070961176),(967,37783433354950489835978772),(968,314474552673922235021151223861),(970,29319919527919614859411478),(972,114852565098911132782338093),(974,12617949205),(976,954843394345042004),(977,864771401797632064),(978,1134987379439861884),(983,80273342496894),(987,3023201),(988,3514721),(989,103366240927877),(991,1080944183911415920),(992,80273342496854),(993,80273342496870),(994,14093884498192089227295),(995,3449191),(996,3481959),(1002,684627416702812184),(1004,15053047628335000698926),(1006,3088753),(1008,11141300287),(1009,140754468872380),(1011,15237560107816880586802),(1012,1008886589873487968),(1013,7969898756287098986644),(1014,810728206269186100),(1017,12544348966810663952413),(1018,92366023761960),(1022,657604719426961424),(1023,4280108547545120710678),(1025,3481969),(1026,309519165997544756919897989124),(1030,3137877),(1031,864775251229179968),(1041,8892344072205713875080),(1046,8892344072204908036229),(1064,887298197302730884),(1082,12148088980),(1099,62871559003799854343397511),(1116,309520072249205632218578780192),(1118,72846082639502610793832584),(1131,810695766582026292),(1141,900818887359651892),(1154,8052963392049551181626759792738308),(1166,1080962875139153972),(1178,574469467638996422422275620996),(1180,99517144924293),(1182,810733703222796349),(1184,7859128219301800099880),(1186,810732055700734004),(1188,4280153591237036081169),(1190,77379886400860856299815057),(1192,1153027619291521184),(1194,77380587561785990764036241),(1239,12618036868861838114889),(1240,12618036870511105556559),(1241,1153027619224289430),(1242,99517413433477),(1243,1720444885033271358),(1244,1540282755446382614),(1245,940937193163764747767149928516),(1246,1720444882952806462),(1247,35062317171089103640510484),(1248,12618009843414641926169),(1249,106115020071060),(1250,3383639),(1251,12654934849062871531528),(1252,3416445),(1253,8560194582591139020881),(1254,309521886338974382107604516896),(1255,58337681405923517195878537),(1256,14093884496544566927422),(1257,140754468872412),(1258,544759509646406076895413289100),(1259,8302039248048467902494),(1260,12544308438262644121620),(1261,10066845735),(1262,3383679),(1263,3137917),(1264,314474553190408551085338230815),(1265,689133764974657566),(1266,1067452076055724084),(1267,9297884160865784561694),(1268,8302007698110253547656),(1269,7969862721992052097160),(1270,1044934630695026824),(1271,8006697660041149349940),(1272,3137913),(1273,990910679572979865),(1274,314474553079809160784370073648),(1275,11274821672),(1276,2271904730338006202848682145497134),(1277,869283249036984350),(1278,65287639638491247896166430),(1279,37782510954692559136620573),(1280,2892119),(1281,38387896273767753061204000),(1282,1724931989905735712),(1283,3468379745758919294996),(1284,977365238222061640),(1285,13577312605488175251504),(1286,977365238222078024),(1287,2941271),(1288,3416405),(1289,2892117),(1290,1049444271125954600),(1291,139104396050628),(1292,8006751703236677795904),(1293,129755862565033),(1294,29319919527919614859722784),(1295,3449173),(1296,1720444884026638419),(1297,9445818439365111021737),(1298,8006751703237483102272),(1299,977365240235425864),(1300,8006598580850152505374),(1301,7121168378863580069916),(1302,14462382474972792766470),(1303,57429843203460139597349006),(1304,689132662241525788),(1305,70729281728435107755532450),(1306,67101249760377172994998414),(1307,8006589573650897764380),(1308,7121199885915272224808),(1309,7379386762146062336052),(1310,12147957893),(1311,12751912999),(1312,1153060609002799292),(1313,689132665060360244),(1314,8855126288044705611828),(1315,1855536379099480096),(1316,2150158270771006118241827568320546),(1317,117110606307475),(1318,25703645288),(1319,1153060607593291957),(1320,104464947265671),(1321,106114214781063),(1322,5903665252851260743816),(1323,7305671843998910709895),(1324,1153060607593193629),(1325,65287861030954679275782280),(1326,1053947328648847525),(1327,29319661241973535297241117),(1328,139100368904340),(1329,104465350074518),(1330,3514709),(1331,9297843613625530097688),(1332,6641553030194527731764),(1333,725163659089330240),(1334,8892375584755768656008),(1335,725165861937872960),(1336,9445818463005819084976),(1337,725165861937872926),(1338,127554691555464),(1339,3449209),(1340,13422633001),(1341,3383655),(1342,1720444883154198590),(1343,206715971493961),(1344,905316444773875824),(1345,9445746394416664543325),(1346,38387564200847578690469936),(1347,16040648878),(1348,22885073000),(1349,8560158544446727987336),(1350,9445818439365110866080),(1351,7969862734086948462728),(1352,711649014467035166),(1353,972894627433619589),(1354,8892235973167320187016),(1355,84122774044798),(1356,9445872482559699689625),(1357,4612208493164942221372),(1358,114852565098911131708653597),(1359,118761551634580),(1360,7969898751338826875025),(1361,127557376254148),(1362,120960776315085),(1363,869298093920936096),(1364,9335106449725394895010),(1365,7969714102104837128325),(1366,123160269275291),(1367,127557644656804),(1368,5213094309532466471032427897823368),(1370,633896030576466281221019943071),(1371,1724930340168548422),(1372,1481737609893511200),(1373,257520848017045989606123896840),(1374,4280113052794485342240),(1375,99136086640987943144570948),(1376,262470492258846274375257702404),(1377,9298240005718614311108),(1378,76171182140357687318487176),(1379,9335106447525834768546),(1380,117111142907997),(1381,314474553190431072931765723165),(1382,309521886338924840862301519904),(1383,309521886338924839761984585760),(1384,12618144956902162448454),(1385,8560081976655388745861),(1386,12147916861),(1387,12617949357),(1388,38387896215219308503482400),(1389,12986944728738130296861),(1390,262470492037476336092465086468),(1391,139100368904339),(1392,139100368904325),(1393,12544222866021097578525),(1394,15570600005),(1395,14020097521899197399100),(1396,309520072655047512638869700640),(1397,1153027620096925856),(1398,1535780805556273184),(1399,38386973855493775927328800),(1400,114852565098911132782395437),(1401,3514697),(1402,77379886400854259230040221),(1403,12987016787982039646225),(1404,810733700538114069),(1405,3121493),(1406,1139534415280119956),(1407,8892402627796626964589),(1408,114852565098911131373248581),(1409,8707908145668477493415),(1410,277331515939624790701357154348),(1411,3547433),(1412,23019290728),(1414,864776896871931929),(1415,1720444882952634419),(1416,1135013221788254238),(1417,869298093987987615),(1418,102762974748764479068282900),(1419,12986944728738600034329),(1420,7121298999746992791697),(1421,12618144956902162473030),(1422,127557644353669),(1423,66497856775239681491239059),(1424,29319919505397767626555414),(1425,120960574455941),(1426,120960574455877),(1427,120960776315081),(1428,92365487071272),(1429,716158662482231443),(1430,959354142341644435),(1431,4686035998005518393373),(1432,38386973832974677473402909),(1433,72845455238512379174199438),(1434,66497856775238581375541381),(1435,2535603292888472296343974051045405),(1436,37783433305411991298629661),(1437,7084252354570109820981),(1438,972865491113812104),(1439,8633945525140149616802),(1440,9298023809293577584788),(1441,12147916933),(1442,9445872479810383380520),(1443,14093884496542821785631),(1444,12581242475301330190396),(1445,4280153585191131619360),(1446,113260906135695),(1447,103367843513964111937658905),(1448,13208364209916567248966),(1449,886468435344661454830246084630),(1450,77379886400857008009109649),(1451,117110606307481),(1452,206715971575881),(1453,38388006841633956014825492),(1454,12617949317),(1455,62870636662092569238446216),(1456,14093884496544566927454),(1457,14093884498193834369118),(1458,12544348966810663755796),(1459,972894630655205529),(1460,12544348967910376710164),(1461,70729281750958054164439202),(1462,8633945526239661170850),(1463,16913170549),(1464,3137895),(1465,42540407589468783513700220804445634732),(1466,103366240952467),(1467,869298644079460476),(1468,7822131103828367581207),(1469,8633945525139679756445),(1470,572025879132880958),(1471,140753260478588),(1472,2576140873485644109582156943425570),(1474,864738962110472256),(1475,56826191999930014394032168),(1476,77379886400854259230048413),(1477,77380144839928221734797469),(1478,13208422760010325221446),(1479,114852565098911130903347229),(1480,77380587521266241387438240),(1481,103065538357668497993728060),(1482,9335137997463043195040),(1483,7969898751339095335045),(1484,99136086640987943144554504),(1485,106114013454486),(1486,77379886400857008948658336),(1487,972865490711134341),(1488,3894601498590536225347564347064373),(1489,972865490711117959),(1490,12987070831177568526368),(1491,8892384591956164354210),(1492,8781442908838572581009),(1493,77380144839928223479644320),(1494,572025879132864572),(1495,3088727),(1496,8633945523490613641361),(1497,9445818464106471563440),(1498,468426044132204566),(1499,995365345026703420),(1500,4686036001855956811805),(1501,4280113051144748154902),(1503,4612154440623094734868),(1504,8633945526239191466146),(1505,855787295844065437),(1506,515044718053547161499015979150),(1507,6198669009302264971304),(1508,35062686155514022157951014),(1509,972864940955279495),(1510,9298023808193663434908),(1511,14227914835),(1512,1080973869248733255),(1513,1720444885033402430),(1514,4685941416917932957718),(1515,99136086640974748669059080),(1516,1067447680156934276),(1517,77380144839928223009882272),(1518,7822131125819338842196),(1519,999895335282401430),(1520,6641539505101927538740),(1521,12080840745),(1522,869298093987987519),(1523,4280113051144748154950),(1524,103370241550161298137358400),(1525,633901773306150836338985001113),(1526,139101174407316),(1527,14093884498192089202719),(1528,113260906021007),(1529,106115020071065),(1530,307042076882473917298936135724),(1531,38388006895683750760792096),(1532,12544308441011691626564),(1534,12987079838376621940768),(1535,106115690905630),(1536,2576153251072795879983591515750420),(1537,59545574077252983581696132),(1538,887303695062114436),(1539,959366236432547907),(1540,65289669037080275546341511),(1542,981897982156210240),(1543,62870636594536924620849285),(1545,841875699979859155524937990164),(1546,12987016787981905797152),(1547,14093884496543291498527),(1548,1711506404651393084),(1549,117268165960611931365933084),(1550,14020088509750529499195),(1551,14020088509750529450013),(1552,1720444884831576111),(1553,1531287651155091523),(1554,12752044055),(1555,13208337187768711176199),(1556,869298644079050780),(1557,139101174407332),(1558,869294244891705468),(1559,210015244607582),(1560,1720444882952659003),(1561,1157494381789184064),(1562,72846562344937562421198993),(1563,72846340826363998915141768),(1564,108312969494662),(1565,4686036001856762134559),(1566,3088713),(1567,1720480069539807326),(1568,1720444884026376251),(1569,3088743),(1570,940937193163764738970587111501),(1571,277331515939624790701357154365),(1572,119860593524822),(1573,1153027620096835759),(1574,1153027620096835743),(1575,972894630990749843),(1576,117110606307485),(1577,117110941851805),(1578,14905473675745324285998),(1579,1153027620096835647),(1580,1134993975838253151),(1581,314474553190431072933779046432),(1582,314474553190431071832119705631),(1583,12617949347),(1584,959366236432547868),(1585,106115020120092),(1586,972894630655205523),(1587,13023923784178958221332),(1588,287231409033736142291944603668),(1590,711638567697113118),(1591,1720444885033402462),(1592,1531340429323894851),(1593,13208337187768711651407),(1594,1477290635920277571),(1596,28253782120),(1597,23690379368),(1598,4280113052794485440544),(1599,114852565098911132446892085),(1600,117111478493332),(1603,3088737),(1604,972894630990749849),(1606,139100368904345),(1610,14757530380152145592326),(1611,139104395993308),(1612,12986944728738130567197),(1614,103366241001625),(1615,2576153251072795848445747727147028),(1616,1153027620096704671),(1617,92366560895016),(1618,14093884491596093440062),(1619,7748766879002470705780076850241606),(1620,7969898762884168753285),(1621,115457101755155197662339103),(1624,109962437926952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611506,get4 s2611506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c51c81ed1599 0xdbc47e886d0d42 0x2394063834706e2 0x239c05788490662) (w 0x1b2a063c8ff13ee 0x4b4379419b8c8a 0x1dec21c89050252 0xb9e24084828377)) (q (w 0x27744e2864507ee 0x109e50785ea86bb 0x239a22fc1191685 0x2ec41e14481866a) (w 0x2ca40634483841a 0x3cc5b488f0818f 0x2bc424836f10da 0x1a843588807143e))) (q (q (w 0xdc447e869311fe 0xc6455745b7868e 0x2f1c4768509153e 0x2eb42f985b711de) (w 0x23f41a380c711e6 0x2c9a2dbc8ff06e2 0x19c025465f8a12 0xb5c41288fb0e7f)) (q (w 0x83c55a8b5517b6 0x1fbc4e28b4f111e 0x22bc47c85fb0d3e 0x23d447880c711e6) (w 0x23b23a9c0af1092 0x31c47987530cbe 0x149447f869306da 0x23f42db854111de)))) (q (q (q (w 0x16de1b7886d06e2 0x223a3a9c94109e9 0x50447888f5169e 0x2bc42482550656) (w 0x20940338bd6900f 0xf6c1f780a301b6 0x2d0c2e0809309f2 0x201c4a087530642)) (q (w 0x1fe447789c515e6 0x1a7c29285410fde 0x23cc47685ff175a 0x2124349886d018e) (w 0x197c4794093815e 0x328c5d645c1818e 0x23ec47e85c10a4a 0x23bc0d188f08b83))) (q (q (w 0xefc47d80930b82 0x23cc2db86d9077a 0x21b41b68347018e 0xe641b888fd06de) (w 0x23e459f80af1092 0x2d4a049c8ff115e 0x26fa1dfc9c514f6 0x1504478812b0b1a)) (q (w 0x21b444786c111fa 0x23cc10c820f0b76 0x3ac47f8695018e 0x2bc42488ef063e) (w 0xe5452e45b78126 0x16dc1e38b9d0b77 0x24c18e88af11f2 0x22bc47c8b6a8b6f))))) (q (q (q (q (w 0x2f541dc87828b83 0x2a9c195812701c6 0x23c447a82950bea 0x23e42e083c3053e) (w 0xc7c18e88ff115e 0x2f521dcc09316ba 0x5e444785c18256 0x23d407285f50246)) (q (w 0x1d4e1ca834511e2 0x1b642e188fb0772 0x212418f8b5d0b6e 0x24c06388f3015e) (w 0x23fa1dcc8ef11fe 0x1b6447d88ef0ea6 0x31c4798b5d063e 0x16de04980af1092))) (q (q (w 0x170e2e384990cc9 0x1b2c1e1857105ae 0x14944ee88030432 0x1cb43f787f710da) (w 0x17d431f869f177e 0x23ec1dc88f111ea 0x23f435086990db2 0x3ac47f88ef0dae)) (q (w 0x24c06388f3063e 0x23e418e85b716d6 0x2db21dcc093115e 0x24c18e88af11f2) (w 0xcac16082568b6f 0x864091801301c6 0x2d742db83c7078a 0x31c47980af063e)))) (q (q (q (w 0xc721dcc3b90126 0x23e41e383cb0b76 0x132c33f45bb8126 0x201e2c688f08ea7) (w 0x10ac37e8b870655 0x5c1a28403052a 0x15242a885bd030a 0x23b432f850907d2)) (q (w 0x23c447a812b0ffe 0xa7c4a0810b100e 0x23e4349831d063e 0x23fc0578849115e) (w 0x83c44782190772 0xf1406388f30b76 0x1b020c2c0930b6e 0x23cc0c288fd0aa6))) (q (q (w 0x6161dc8093018e 0x504195805503a5 0x15c42c6888f041e 0x277436686cb070e) (w 0x17d431f869f0fde 0x1b6447d88f111ea 0x1b5c47e86930d42 0x61418f894111fe)) (q (w 0xee404980c711e6 0x31e0c981c08127 0x23920c2c22112a9 0x2bc42480930662) (w 0x2bc049c8490902 0x15cc26e8794815f 0x8645ed41938a52 0x150449f88730db2)))))) (q (q (q (q (q (w 0x7064a388bb0a66 0xc7413a824f167d 0x2bc2f98301047a 0x28443f8869f066e) (w 0x1a544a781c109ca 0xf3c1e989471176 0x2f020e0c3311206 0xc0411b83c51896)) (q (w 0xdc46158337015e 0x251c45d81c10daa 0x7064a583311206 0xa7e279803b09e9) (w 0x308a1dcc07f1555 0x3262240c5330d32 0x79c57b45b78af6 0x15f40ee87948b77))) (q (q (w 0x1bf628589f28b7b 0x13ea403c3311205 0x2afa412c11b07d6 0x25061e783d10bfe) (w 0xc6a4aac3e91265 0x30f420949f3847a 0x283e24581d293ef 0x1b0250fc3770d89)) (q (w 0xc0454c4a3986ee 0x2ace1048166954f 0x31c2585c08b02d1 0x24fc4398b4f8a6a) (w 0x2d4e49b821f0426 0x59a5b5c5610d85 0x2140b14b6d843e 0x7a42d24b83840e)))) (q (q (q (w 0x2e760758168970f 0x70a5dec0b711d1 0xc0c33e4bc183ae 0x2fee08b8902978f) (w 0x1dd2605ca07126d 0xf0a4a0c9410bfe 0xdc44f94c11872e 0x30f662185ea9847)) (q (w 0x1722232c4650d89 0x302a625c6d7043e 0x1af2605c0eb022e 0xc0433f4c6b8a4a) (w 0x1d3608b874c98ef 0xf22641c20b1129 0x18ea164c2750592 0x1b5c5274c858562))) (q (q (w 0xf444fb869e9917 0x118427949f7879e 0x2bc61a98af0991f 0x324617184ab0cc9) (w 0xf32649c2af0c75 0x169264dc07500fe 0x14343a64ca38afa 0x32b654484e48e9b)) (q (w 0x2d3c49b4caf8a66 0x21cc108882a969f 0x1ee42088adb0952 0xf4434f87f915e6) (w 0x32ce0eb8695079e 0x2e765088b9d09d5 0x32d61978c9b11d1 0x326c65bc10310e9))))) (q (q (q (q (w 0xccc19688e91206 0x32ee26584329973 0x32f649f857d1129 0xc8265fc57b12a5) (w 0xccc474823d1816 0xf441968903197e 0x2d3a605c93b079e 0x14043cb8a1116ce)) (q (w 0xf445f98cbf10e6 0x2d3e49f893b07a6 0x24ec1e88b3112a5 0x32fe65f893a9983) (w 0x253c1e683771669 0x120402681370a4a 0x3ac0b3816d09ca 0x33044398213140e))) (q (q (w 0x28445a78903079e 0x246c65f85010f2e 0x24ec49f83d11816 0x54427b4b3587a6) (w 0x14940eb8a1c82a3 0xf4c1e884fb02ce 0x41465a4cc19276 0x2d3c48181511982)) (q (w 0x24fc605891b197e 0x24ca0a8cb35126e 0x16a424c84a90866 0x2d3e0eb821b1056) (w 0x41408a813d0799 0x5445a7816d02d6 0x27143d88b35126e 0x302c48d8cbf0a02)))) (q (q (q (w 0x24ec1e983d1127e 0x252c416893282a3 0x1a7c4a185f50bf6 0x14141e689c50fde) (w 0xf44093813d026e 0x2fec49b482d87a6 0xf4c3c584eb065a 0x240a59ac0eb079e)) (q (w 0x16344a94b4f865a 0x246c59a89c50a02 0x5a44f4821f112a 0xf4c1e8882d02d6) (w 0x32e4416c1511276 0x2ef664d8bbc966b 0x3ac2758937020a 0x2cd448d821f02ce))) (q (q (w 0xf3c1e987f11422 0x250a59ac82d02a2 0x302e4998bfb8bf6 0x1a7c05b802b0116) (w 0xae4168151166a 0x20b401581371779 0x41454f402b82a2 0x4f403b816a82a3)) (q (w 0x2cd65b38902905b 0xac34a8697126e 0x2ae655c8c748057 0x2e725dec6950d3d) (w 0x2ef44fb87f100be 0x2e7634a83cf07a6 0x2cd6474832f1669 0x2cd265ac115153d))))))) (q (q (q (q (q (q (w 0x246a59ac02b0c16 0x59c65ccb530666 0x13ac28280eb024e 0x1fc43f78a11138a) (w 0x2cd449b86950d3e 0xf4c1e8860b11d2 0x24ec01585f3079e 0x31d4255882a966b)) (q (w 0x1fe449f8af3043a 0x5ac34b869f1282 0x41408b8c9b1206 0x24cc5ce893709ee) (w 0x183e2f986570c1e 0x8741038cbd0a01 0x1fbc0b5882b138a 0x27dc34f805f00d2))) (q (q (w 0x24dc5b389030d2e 0x23a41e983d1173a 0x17cc307894b0c12 0x24ec59a89330056) (w 0x240c08a8b428c1f 0x250634a8697126e 0xf344e287ef0d3e 0x49c09e81370a0a)) (q (w 0xf4c1e8893b0c1e 0x250a015c02b0be6 0x2e544a5860f8bea 0x2984481832d1236) (w 0x120429a894f10e6 0x143449f893718e2 0x22ec5fd89330a1e 0x28440ab8153128e)))) (q (q (q (w 0x24ec1e985050f2e 0xf344a0812707a2 0x1fbc34f813d026e 0x24ec1e98505138a) (w 0xf344a0812707a2 0xac0a9c13d026e 0x18fc61e8bbc82af 0x25062fd83d507a2)) (q (w 0x1c1603687050e51 0x2cd648d823d169d 0x23a45a9860904f2 0x3ac124825d02c6) (w 0x284453d84eb0bde 0x27dc3f887ef00be 0xf3c1e983d1177a 0x1a5427085fb07aa))) (q (q (w 0x25064a989411296 0x1a045a1cc3f0655 0x205c2f7869f0492 0x271437a87c90fde) (w 0x254c568857b0f36 0x24dc285893f1276 0xf4c1e885fb1282 0x2b444a9479b87aa)) (q (w 0x1a7c3f789c5102f 0x250634a83d307a2 0x205e1e983d1102d 0x240c5a7c32d1235) (w 0x21cc0b18a6116a6 0x120429a80eb129e 0x1e5c5088c7109d6 0x17f4474808b102e))))) (q (q (q (q (w 0x24ec49b86951282 0x24cc287850d127e 0xac1e783d30f36 0x1a7a015c94302ae) (w 0x22c21941579886 0x205e2a984f28903 0x2d3a5cec1170641 0xfc44284c3d843e)) (q (w 0x2d1c641893e987f 0xf444e289dd15a2 0x17c4fb4c4387a6 0x1e6c4a14c7182d6) (w 0x320e01583e91266 0x1a7c6388c430fdd 0x250c35085fb0f36 0xfa449989531276))) (q (q (w 0x2ae2621c6930056 0x21cc415853b0952 0x87c109821b127e 0xfa44998c7103ae) (w 0x310c48d86930056 0xfa44998bfb1906 0x8f45ce482b8056 0xccc48188e91573)) (q (w 0x45c5f64c43865a 0x87c36b8bea98e3 0x2b442c6893f112a 0x251c45d83d10a02) (w 0x1fbc4e2893b07a6 0x31c448186970d3e 0x20ac4a78c431236 0x2fec4aa482b92a6)))) (q (q (q (w 0x22ec61f882b0056 0x32cc0b1482b8056 0x139463a80eb0b3a 0x17c5088af309d6) (w 0x1a7c4fb87f10ff2 0x24dc34a83cf07a6 0x25564998bfb1056 0x246a5f5c5250d85)) (q (w 0x1e5c1998a1116a6 0xc401d816d0a0a 0x49c42881531276 0xac1e988bb07a2) (w 0x54e41589370d2a 0x58c3cd84211265 0x24da210c02b02ce 0x10823cdc82b177a))) (q (q (w 0x284427580eb1972 0x17f40a9879b0fe2 0x24dc34a83cf07a6 0x302c4a041539056) (w 0x22ec428893b07da 0x1e6e41589370056 0x2cd613c8a951669 0x21cc07582130841)) (q (w 0x254c2bd8b31140e 0x32dc481832d1236 0x252c59a8253079a 0xf3c1e889410bea) (w 0xac1f6882b126e 0x23a43cd89550116 0x1e6e49d894302a6 0x143c4a0c08b02d5)))))) (q (q (q (q (q (w 0x246c499821f12ab 0x1a5434f832d17f6 0x28443f8882b126e 0xf3c1e980eb09d6) (w 0x24fc41589370d2a 0x23a465b89030f36 0x108259ac94302a6 0x32dc4818b35187a)) (q (w 0xac45d8851079a 0x24fc4a1815311d2 0x1fbc5de43cd8f36 0x17ec12485ef14f6) (w 0xfb401e893304f2 0xac1ea83d10062 0x54c474882b126e 0xe545a744219286))) (q (q (w 0x9ec11e8a5d1206 0x94c03a832b04f2 0x23a42108851079a 0x251c45d894302a6) (w 0x12ac382402b8056 0x17bc63a8643049a 0x1fe453d8af30bd6 0x250c5de89f70fde)) (q (w 0x1824305894b1266 0x1c00283d104b2 0x24dc34a814507aa 0x1601585f31056) (w 0x1447481531285 0x1e10a8162800b 0x9244a185fb0bdd 0xd12015c3d507a2)))) (q (q (q (w 0xcd4427415382fe 0xcdc47443cd800a 0x246c615823d0843 0x201c002884f079a) (w 0x2252321c005109e 0x49c095832b0736 0x271453d85050056 0x1442783d307a2)) (q (w 0x1a4c5fd869e8057 0x24ea382c643129e 0x246c38287ef0056 0x1e413c402b879a) (w 0x21d411e8c0704a6 0x213c30583311206 0xac4998421000a 0x21ca015c005109e))) (q (q (w 0x3ac079831f06de 0x1a7a210c005109e 0x13ac50887f10c1e 0xcc40e089030842) (w 0x253c349802b126e 0x213c1e783d30c86 0xae1e6891b000a 0x5c008801b0f41)) (q (w 0x44c3d041c192e2 0x8f418e43cd8206 0x183e1fe8b1a8843 0x101a321c2e91465) (w 0x10a4219848f00a2 0x2b8c0ee8aec8e0b 0x145c21c479b8a6a 0x1a844e6480788ba))))) (q (q (q (q (w 0x91a415c6990a66 0xdf4438403d807a 0x17bc15e824c90a3 0x52c2d448738bd6) (w 0x1a84501414b882a 0x7a440f48958a66 0x1b5436248bb83f6 0x3f437948e986ee)) (q (w 0x14cc37b491b81e2 0x5c00d87d48def 0x6224a5c85f0022 0x130400b494f8686) (w 0x17fc4cb49f7896a 0xcfc14a4a338bf6 0x1b0435e82af15db 0x14c09d80b8966b))) (q (q (w 0x9ca5a7cbf10656 0x7325a9c039005a 0xd6454e41cd929e 0xd5c358494f8d42) (w 0x2fee286816c953b 0x79c2d44c078116 0x21c2884c0b8952 0x100261ec16302ce)) (q (w 0x21d44564c3f88e6 0x2b3263ac5fd1887 0x233a641c53b06aa 0xa841394c9b8c7e) (w 0x8ac1fc85ee9967 0x18fc2f64cb9845e 0x236465fc8cf197b 0x1a4426c88c69983)))) (q (q (q (w 0x1a842f9869f0fe2 0x330e1168693045e 0xd1c662cbb709f1 0x2e7418f85d7198f) (w 0x17cc66188c3022e 0x45c663831e8baf 0x32f665e88d89987 0xcdc45686091981)) (q (w 0x29ec2f9822f0456 0x1a4c2f9869f0fde 0x24e22ebc5d7108a 0xcd44224cc1823e) (w 0x175e2eb88e0998f 0x2374664c23d1855 0x2e746634ccb8bae 0x333666588b5047a))) (q (q (w 0x1a7c3f78a7b197d 0x3334461869511c2 0x8bc115860911b2 0xccc4564cbf8be6) (w 0x1cb44634ccd997e 0x2fcc07588690a6a 0x1a5466688b517da 0x21142eb88dd0be6)) (q (w 0x31c419988b4999b 0x175c46e8ccd1186 0xcdc4228cbf115a 0x22b22ebccbf115a) (w 0x175c4658ccb016e 0x332e0898938997f 0x333609e81370f01 0x175c46580b71885)))))))) (q (q (q (q (q (q (q (w 0x182453d8cbc9887 0x1a54467869f0fde 0x238462181171186 0xcd405b8845115a) (w 0x175c4658cbf116a 0x8ae117822b0be6 0x1e04129807513d9 0x21d411581030226)) (q (w 0x8ec01682788baf 0x1e0402689ec9887 0x8ac07183291886 0x27b61cc8a628457) (w 0x89c11e831d167e 0x331a115c22b11a6 0x21d411588b50bae 0x14ec37e88ca8457))) (q (q (w 0x2ee44618bad0a4a 0x2fb41b788dd10d2 0x31d418f834711c2 0x132c33c45d7919e) (w 0x1f4e3b387d298eb 0x233a65ec57d1115 0x32fe11588ad0bfa 0x14d4396c6950e59)) (q (w 0x3ac08b88691186 0x32fc2eb8bf3118e 0x2dc4658337108a 0x8ac4568333116a) (w 0x175e51085028457 0xf1a510c1571971 0x182c2ee4cb98412 0x116c2084cbf847a)))) (q (q (q (w 0x333e3e385ec998f 0x1b2a668c21f0791 0x1aba669c6a10af6 0x14cc4ec4cd58c56) (w 0x336625485aa99af 0x1082608c2091821 0xd644344cdb86c2 0x8b40758111062e)) (q (w 0x8ac458869b0452 0x2e5c666816699bb 0x320445f4ccd8a1a 0x1d16461874519ba) (w 0x58a66fc5fb119d 0x2882670c13d00ea 0x338e4678a218bf6 0x1d1411588b10d36))) (q (q (w 0x33961f484f88e8b 0x339e11583311161 0x328a3a2c745108a 0xcb44584ce983c6) (w 0x8fc13e4ceb8456 0x23845f7888a99db 0x21a2677c3870736 0x84c465888b165e)) (q (w 0x8ac458821f0412 0x333466f88be99e3 0x22c419888450222 0x2e0c4104ccd8456) (w 0x1bfc0f8813b19ba 0x2cbc4058acd1116 0x3334434894f0a76 0x1b641a388cb0af6))))) (q (q (q (q (w 0x1a8467883c90786 0xc0419888450d36 0xcb445a832f115a 0x33bc470822b1162) (w 0x8ac458832d116a 0x20863a288111186 0x8ac458869b0d3d 0x208641087450fe2)) (q (w 0x333646c85f5119d 0x22c434d88210d3e 0x1d163a287f10456 0x17d41e1830111b1) (w 0x89c12788cf16f6 0x1634445482191a6 0xcac093813b1372 0x33bc3f988691042))) (q (q (w 0x1fc4408878b0d3e 0x1a8434887e70f2e 0x1a6c117822d11c2 0xcb445a874509b2) (w 0x8ac458832f115a 0x21a42be89fe845f 0x82410988cb1116 0x22d411781d7043e)) (q (w 0x1d1411588b1065a 0x8bc1988844845f 0x190a117c22b1162 0x2a64109874595d6) (w 0xf2a410c8d3044e 0x232c10f87458e8a 0x208427488690a6a 0x234c1138347062a)))) (q (q (q (w 0x2bae11588b10d3a 0x87c66ec32d1169 0x21a266fc22b1162 0x14942ad84e901f6) (w 0x33be11588b10d3a 0x1bfc3608347062d 0x8b42ff869f0ff6 0x8ac458869d0452)) (q (w 0x22d44d98aa899e3 0x234c11386c1065a 0x49c46e822b1162 0x143c2e485711372) (w 0x236466f8cf1117e 0x8bc46e8845192e 0x337e11588b101f6 0x337c678c6d719b9))) (q (q (w 0x339c11588b1138a 0x8bc46e84d919de 0x22d41bb882099bf 0x22c4197832d115a) (w 0x143c3f548218456 0x21a467888208fd7 0x22c411788dd19be 0x337e67388450456)) (q (w 0x8ac458869d19c5 0x4ec65e89b899c7 0x22fc0458163024e 0x22c2884cbd99c6) (w 0x232a671c16702c6 0xcbc4564cbd997a 0x32f611588b1197a 0x32f260ac5311829)))))) (q (q (q (q (q (w 0x337c6738845138a 0x22c41098cdc997b 0x326c3684cdd8456 0x2384195857b070e) (w 0x236419788ad04a6 0x4f467588b5172a 0x32f408681010f02 0x232c571886919ba)) (q (w 0x2774673884519be 0x8bc46e88d3044e 0x1e0611588b109b2 0xd7c1f087690ea9) (w 0x232c46c8ae30bfe 0x116457586d70daa 0x8b427484eb062e 0xa0413f82290006))) (q (q (w 0x22b445a869d11ba 0x22c41988845065e 0x1b5466640038456 0x3ec434882104ff) (w 0xcc445a88450006 0x8bc46e869f065a 0x8ac458869d09b2 0xe3c087430fde)) (q (w 0x222c140c57d15b5 0x75c10f82091196 0x89c41088690e8a 0x211419788ad11a6) (w 0x89e11588b10662 0x21a41a380fb062d 0x211413f8821044e 0x1a7c1968331116a)))) (q (q (q (w 0x284437f87b30fe2 0x8a411680030f26 0x22c434e822f11ba 0xbac5af40038456) (w 0x8a624385ce844f 0x13ca116c6a70d21 0x101c00b827f8a9a 0x182c2178433090a)) (q (w 0x22fc286808b07d2 0xc46188d31442 0x22b434b822f11ba 0x22c41988845065e) (w 0x14341f2435f8456 0xd7c51088bf07cb 0x237400188c3119e 0xcc44228697045e))) (q (q (w 0x5b2001c22b1162 0x131c33f422b80fe 0x155c232422f8c6a 0xe00188c686bf) (w 0x1742002c005109d 0xf543b6446587aa 0xf561ea877e8ba3 0xf32237c46f1909)) (q (w 0x14340a843cd822e 0x1d0e284882282a3 0x323a3a2c3310009 0x184c403475588c6) (w 0x1dfe2a689d28edb 0x2fd23c0c69b129d 0x1a4c54448078c26 0x208e3428a9a9043))))) (q (q (q (q (w 0xb223fac6050fe9 0x1b5c0c242c985d2 0x211634c8c44830b 0x31f21aec58906b9) (w 0xccc057484f8d26 0x211629e884490d3 0xd72445c69b1595 0x8dc615435d8936)) (q (w 0x149c29884388937 0x22c653c8cb0915b 0x1f3a371c0030dc5 0x42c43a477d8efa) (w 0x172c2658514916b 0x2bec5b248bf8b92 0x1a64345868f0d62 0x231e1fc85ea9187))) (q (q (w 0x1fe45798b250821 0x141402285f09197 0x1bcc23283fb0c7e 0x1a341ae84390e82) (w 0x233e0018a7b138a 0x9e2469c1290a05 0x16aa46cc07504a6 0x49246ec69f190e)) (q (w 0x1642470c0130016 0x14122c8c7330f5a 0x7fc0c447ad87f2 0x13920c4c1d303aa) (w 0x1bcc37184390a56 0x2c0427241d58006 0x1b8e4e48a110a7a 0x139435880290e95)))) (q (q (q (w 0xc4e48a1109d2 0x1b9438580fe8e97 0x44c36440ff8006 0x142c10f816c8d93) (w 0x253e25488dc8e17 0x2d2a510c53b1759 0x15f44c24a7983ba 0x15ec4554a9b8b02)) (q (w 0x219a54dca9b113a 0x2072565c81f03e2 0x2b2e56581dd03ce 0x2bae25684a912c5) (w 0x5c008801b0ff9 0x8a42e44b259072 0x168c50089b88453 0x156c3614a018a66))) (q (q (w 0x66e344819a96bf 0x19843328299100d 0x28165028b60900f 0x2bb25b2c3530d61) (w 0x6ac0d682cf055a 0x1b2a0d5c1cf146a 0x175a51ac6a70b06 0x2ba576c12b0b1a)) (q (w 0x2fd628780b71282 0xc2c185891491 0x16a422985a4988b 0x256001809498fb) (w 0x1b925c0c0031701 0xc00446e58006 0x1b9e00186e68013 0x1ba2379c0030de5))))))) (q (q (q (q (q (q (w 0xc37746e98006 0x1cde00187368ddf 0x13b20e2c0030389 0xc39a44ed8006) (w 0x1bb600186ec8e6b 0x2412141c0030505 0xc52449058006 0x6ee00181ba9493)) (q (w 0x9ea001c0031235 0x321603a891b84a6 0x323e42d8085106d 0x292264dc6ef0e6d) (w 0x9ca658c78505ba 0x12a441e4cbd810a 0x18bc3704ccd92ca 0x93266ec6c30d82))) (q (q (w 0x1fa266fc7350e4e 0x262c00d8011002e 0x18d4261867499cf 0x33ae37984388c6b) (w 0x31e2677c4a715b9 0x19da678c7b50d0a 0x18bc33f4cf38c12 0x1b0c4314cf58996)) (q (w 0x9d267bc5250a66 0x2ba67cc27b005e 0x192c2f84cfb97c6 0xc2e883fb0496) (w 0x92e52484390ef6 0x33f62c483f70a01 0xfe41fd800307a9 0x28b63738a2c99ff)))) (q (q (q (w 0xe06142828d0701 0x1dea680c0df01fd 0x33aa681c5790ae6 0xec0b64d0587ba) (w 0x13ea683c3f30062 0x34261f581150a1a 0x342e4cf830111f1 0x19d2686c32f11f1)) (q (w 0x343e30d861d0996 0x268a688c61b0d7d 0x186c29285330d8a 0x269c54d89b68d8b) (w 0x1fbc4ee83870736 0x3442689c6970d3e 0x229268ac3af076e 0x344c6734d1797de))) (q (q (w 0xcdc5ab885e9a33 0x1dec3b384009a37 0x43c5df88829a3b 0x17443bd4d1f81d6) (w 0x1eee08987ba8ba3 0x34864b8872d12fd 0x34842fe823d11f1 0x3ac08b89710a82)) (q (w 0x2fcc18f831d1106 0x45c68f89709a43 0x344469089a29a3f 0x34864ca83b7075e) (w 0x23e403a813d02d5 0x348448983b5065e 0x2584025897e9a47 0x269c0b5805f0116))))) (q (q (q (q (w 0xc04592899f026e 0x111c22082d705fe 0x1d7c4ca83b50896 0x38c0b6404b9a46) (w 0x12c6864d2382d6 0x1d7a025cd211226 0x2e7a686c137027a 0x12e1da804b064e)) (q (w 0x34442858d191345 0xc9e22584470882 0x111c6738d1316fd 0x22925bfc44b0882) (w 0x14042c68d198736 0x269c34f87ef138a 0x2dfc287896107f2 0xc9c4b8869709b2))) (q (q (w 0x18741828746864f 0x1d1e30d84470882 0x111c22083271891 0x26541d783b70896) (w 0x12e0258d211226 0xc9e2fa85fd1a15 0x23e2025c9950096 0x12c4a583af866e)) (q (w 0x12e22084470896 0x12a5bfc6a113a1 0xe1c5bf899f0602 0x1a4c52689a7132a) (w 0x176a025cd151346 0x345630d8d0b87d2 0xc9c0254d2192c2 0x2dc3a3404b932a)))) (q (q (q (w 0x7c429a88dc8e8f 0x11042238ce71106 0x34964b886950896 0x252c36281f711b9) (w 0x1a546928a8f06de 0x107420f8ce712e2 0x12643a38d0f1a2a 0x176c2ee8675007a)) (q (w 0x23e430d861d0516 0x112c2238305164a 0x75c46e441f8882 0x1b1634a83c70d8a) (w 0xdbc3a3c32f1225 0x12a44b88d250d8a 0x112c220844719ce 0x14ec0f888dc8d8b))) (q (q (w 0x346c6298b771106 0x12a41978913051e 0x268c5bb86be951f 0xcbc4898a8f0d26) (w 0x11041478ce70d8a 0x1b1630d844b088e 0x268c48983710d7d 0x343e30d86930d2e)) (q (w 0x181c4b080b70d89 0x2c9447c804b083e 0x11042258447060a 0x2a3c4b0441f864e) (w 0x1e7427346c587d2 0x284436289710a66 0xf6c01e869f0fe2 0x268c2ed85dd0d26)))))) (q (q (q (q (q (w 0x1b5433983bd19ce 0x186c145841f0db2 0x111c1828b2511f2 0x107e19384410896) (w 0x162422a82b9095d 0x175c3328a350af6 0x251c308863f0e5e 0x175e36186da895f)) (q (w 0x217c68d8bf30ace 0x2dc19783371226 0x186c2258441077a 0x2292339c41f11f2) (w 0xd1c2c083c7041a 0x18fc3508bad0d96 0x1ac435089a68d8b 0xd1c4b886950a4a))) (q (q (w 0x1d1a3cec9a3078e 0x2a3e47c8d1106e2 0x1b2c332859d0d89 0x1fbc3fb89dd1006) (w 0x1b16350863f0bf2 0x1a7a68dc0b711f1 0x268c68d8ce70d8a 0xb5c68789a7151e)) (q (w 0x12c22584470882 0x17e4147828b0612 0x19cc47c841f133e 0x107e3118a488613) (w 0x204339c1150e15 0x1c2e19889128d8b 0x186c14786bf16ee 0x2fac2d54a8f9346)))) (q (q (q (w 0x7dc50587e50f72 0xef436b8ce7095a 0xbfc592861b05ae 0x18fc220844b088e) (w 0x269c1848301133e 0x5b23f2c9a3151e 0x1fc4b88beb822a 0x5aa68dcd0d0b5e)) (q (w 0x154c04589710b5e 0x12ac4c589610a1e 0x1fdc4018a0b095a 0x1afc35e83bb0d3e) (w 0x2c9430d82d71a1e 0x1104225844705fe 0x267c19389a30c7e 0x217c4d383090602))) (q (q (w 0x31c44894d258fca 0x1a7c34a869712e2 0x12b450587df14ee 0x217c69286d719ce) (w 0x2c9416b83270fca 0x1104225844705fe 0xc044cf89a70c7e 0x172a3f2c9a30612)) (q (w 0x2bb4452820f0f3a 0x3454287894b12fe 0x1264256898b0c16 0x200c5b08a0b0ae2) (w 0x1fdc4e489c513ba 0x110434f87f10fde 0x1aac31f844b088e 0x15b23cec6930d42))))) (q (q (q (q (w 0x34542e285cd0432 0x1264256898b0c16 0x200c5b08a0b0ae2 0x11043f787f713ba) (w 0x1a84355863f0896 0x1a4c193879d0d3e 0x2c94180899f134e 0x1104225844705fe)) (q (w 0x1f9416b804b0612 0x1f7c53b8b588097 0x12c4b084ab1416 0xbfc59282d70d26) (w 0x18fc220844b088e 0xc24180899f0fca 0xec3af404b934e 0x348c0b5843300b2))) (q (q (w 0x22c3f5850f0862 0x126425589610c16 0x1a7c3fb88031416 0x112c2238b250db6) (w 0x267c355863f0882 0xb5c2fa8693134e 0xc24180899f05fe 0x12e02583c10fca)) (q (w 0x12ac4b08cbf0e15 0x1a7c3fb88031416 0x18fc30d85f50d26 0x12c4a589a7133e) (w 0xbfc1808b250fca 0x111c22082d70612 0x2ddc688404b8896 0x176a184c9a3051e)))) (q (q (q (w 0x58a01ec5dd007a 0x28f46864327821a 0x40c089875e8783 0x15c02a81888863) (w 0x2dc05740558026 0x626082816680af 0xd1c5bb86a1171d 0x1b5c2b386c28adb)) (q (w 0x112c22089a30612 0x12c4ca45c58c36 0x1e7630d86bc8097 0x34a3efc61b06fd) (w 0x4ec4f447e58146 0x244a65fc08b0a1e 0x34561968ce78fbe 0x231c2f584ff095d))) (q (q (w 0x18fc4e886d10d0e 0x20e4181899f0bea 0x29ec4e2899505ae 0x4ec19544af93ba) (w 0x268c26c8c129a4b 0x3ac08b835512e2 0x186c64e831f1106 0xcb44954c13868e)) (q (w 0x3482673cce70096 0x43c1c14d218bf6 0xa4c145831d0642 0x12c434892a8707) (w 0xfe41514d2799ce 0x34a6080875e8547 0x34ae08081351705 0x34b609387e11379))))))))) (q (q (q (q (q (q (q (q (w 0x1bd440a850715a2 0x1bd62bd87cb0f92 0x12bc1d681ef1105 0x200c1c18c1306fa) (w 0xe1c18e87611422 0x1fec3f887ef0fee 0x1a542d7869f0656 0x244c42f8b9d12e2)) (q (w 0x21a4196833504e2 0x24ac69385f305ae 0x9c64bf89a70096 0x339a257c3871849) (w 0x95a138c27104d6 0xa8a134c04f04d2 0x2c0a3e4c9c514f6 0xfe44b047cb84d6))) (q (q (w 0x21a240ac50f12fe 0x12e025892b04e2 0x1aba138cd1510d1 0x29ec4634b038d42) (w 0x16a450287b10d0e 0x15ec31f84a70bee 0x304e2948b80940b 0xf12612c36f1105)) (q (w 0x12c149828b16e6 0x7b461283ca96e7 0x220a612c04b03ae 0x15ec2d14ce78a76) (w 0x59a697c4a71a4f 0xe1c6924d318222 0x28fe09d8a3e9a67 0x199a69acab716c1)))) (q (q (q (w 0x1f1c4634d378942 0x2d8469a88130d1a 0xf2a3e3c3f90c7e 0x14ec441821706de) (w 0x262c2698c2511ba 0x343c02584470882 0x18746794c258932 0xc22679c04b0c36)) (q (w 0x18341d74c25984a 0x12c30d861d0cee 0x23e461287469a1f 0x17cc4958d0f19e6) (w 0x267c30e867b0cee 0x15a3a3c04b0c36 0x187433b8c258c12 0x1d1c4cf804b0c36))) (q (q (w 0x15ec4bf474790be 0x133441c81f70b52 0x1a4c34f8c870932 0x17f43ef88f8990f) (w 0x18740258679190e 0x321e4ca870b0c36 0x1c2a17dc57b05f5 0xfe44bf470b8fbe)) (q (w 0x2bcc38588f900d6 0x26542fd869f0ff2 0x19e424c8c8712c2 0x269c025861b0c3a) (w 0x268c34986d91316 0x1ae4cf892b0daa 0xd1c1b78ce71759 0x267c30483ae8e17))))) (q (q (q (q (w 0x1924365406b80d6 0x1ac3a34c878afe 0x1ae42f833510be 0x2cb215cc2b90965) (w 0xcd442f44b3827e 0xc56e84ea8e8f 0x31061c48c4099cf 0x66e239819b0a01)) (q (w 0x2d7e30d837d16bd 0x33ce5da81470e59 0x16942d485290939 0x4a409686f29a1f) (w 0x1a941a586ae9a73 0xebe1d7885e9a77 0x1e7269ec5f51329 0x1b5c547479d8aa6))) (q (q (w 0x262c42f87471256 0x34f403547479346 0x26545b189a6951f 0x2a3c34f87ef13ba) (w 0x1d1e03587470d26 0xcc44958cc91225 0x217c1d789a3066a 0x14cc6798ba49a7b)) (q (w 0x220c29d8b169a7f 0x1ee469f897118a6 0x25fc349869f0ff2 0xcd4198892b1226) (w 0x217c3a38d3d151e 0x2c5e2bd89a68e8f 0x199a6a0c0eb10e9 0x114c3304d4388a6)))) (q (q (q (w 0x1fc44e486210d5a 0x220a6a2c7f71006 0x1a4c147836f0ada 0xe2439b456d9a7a) (w 0xe6c1e44d478716 0x21d4085875e9a93 0xf0c2b689711982 0x1fc4529820f1392)) (q (w 0x12c2c6869f114a 0x244c5478693075e 0xcd449589a70662 0x346469e874710be) (w 0x24ac4d3897f0b1a 0xebe3a3885f066a 0x16043858c4d1149 0x269c1d7898b0db6))) (q (q (w 0xcc44958913151e 0x1d1c69e86ab066a 0x12c42f806b0cae 0x20b4218816680d7) (w 0x1ac1fc881512c2 0xebc31f85f0875f 0x1b5c18443af932a 0x9241d743099346)) (q (w 0x2e0c12b43af8656 0x74c02a8bf10862 0x111c149828f0656 0x15b6035813b0896) (w 0x1b8a1c1c23d0705 0x1b644cf46e389b2 0x87c02583c9075e 0xe6c68b43af80d6)))))) (q (q (q (q (q (w 0xf041d74747870e 0xebe4bf806b0e8e 0x27421e0cd1f00d5 0x17c434382490fc2) (w 0x258431f8815118e 0x287a3f0c06b0a1e 0xc9242fc6d70ab6 0x1b4c12f4a1f8c7e)) (q (w 0xe0c025861b0c3a 0x27744ca87e1133e 0x2ef42d787ef14f6 0x97e035850b12e2) (w 0x59c0b580750861 0x3a43af438380d6 0xcac12984310fc3 0xe0c10583a3030e))) (q (q (w 0xa3c5af8ccb1a1a 0x2a3e035844b0526 0x1d403f81870fc1 0xe0c0b4820b042a) (w 0xe0e035844b0526 0x16bc6868cc112e1 0xf044d147e180d6 0x1f8412f8a8f0706)) (q (w 0xeba12fc05712fe 0x1a7c3f78a7b13ba 0x97e12f83090d26 0x1e5c5088c6b13b1) (w 0xc2626c861b0a02 0xe0e03588151329 0x229407d858d0611 0x1b5c42f8d491106)))) (q (q (q (w 0x87c34b804b0c36 0xe0c035850b12e2 0xcac12485f08613 0x26544cf863f0b5e) (w 0x27743a38b730db2 0x268c34f87ef14f6 0x142c4b883830612 0xc26489869700d6)) (q (w 0x3ec62585250e59 0x352444189710b32 0x111c36b885f0f3a 0x87c025861b0896) (w 0xcb4495830900d6 0x2ee21c1c25f1226 0x414441897106b2 0x5ac03a875f0202))) (q (q (w 0x268c68d8167173e 0x87c02b83090706 0x97c489832d1256 0x269c4c5897f00d6) (w 0x267c63a896084bf 0x186c30e85f50bf6 0x97c2f9898b0096 0x2fcc2e2425f932a)) (q (w 0x1ac355837118e2 0xe0e0878ce28613 0x18fc5b086870bd9 0x34941248995075f) (w 0x277453d825f0af6 0x32944ca45af80d6 0x97c2bd85af070e 0xa8c4ca45af93ba))))) (q (q (q (q (w 0x29ec4e28d250492 0x2b6c4b842a380d6 0x1aec4418d0903ba 0xf0c1e486db06ee) (w 0x97c2cd806b0096 0x86c57b88388b8b 0x1d1e12f806b03ae 0x2bdc24c8bc51071)) (q (w 0x220c5a681dd0b52 0x1b6c68683770656 0x1d1c1e183c90b8a 0x111c220828b0cae) (w 0x229412f859b0096 0x1b544d145c580d6 0x1b5433b47478cf6 0x26bc4cf89610c1a))) (q (q (w 0x26f44d18995194a 0x2bdc2d787b08f3b 0x15b40eb82071072 0x111c2cd859700d6) (w 0x97c4d3857b0896 0x16bc3f74815870e 0x16be4d386970d3e 0x1af41be8ab90acd)) (q (w 0x24ac37088691a22 0x186c22584410612 0x268c32b859b00d6 0x269c2bd881516fa) (w 0x16be2d7891304be 0x24ac12b82671a29 0x15b421882090642 0x4ec1958055051e)))) (q (q (q (w 0x97c2cd859700d6 0x156149844b088e 0x25845a7860d1869 0x1fbc10482a303a6) (w 0xcb434f88f91256 0x1544898697065e 0x165c025861b0c3a 0x15ec22584470b36)) (q (w 0x16bc4cf825f134e 0x345202ac06b0276 0xe6c49588690c12 0x1562d7899f00aa) (w 0x268c1e0870b063d 0x3a212bc25f0612 0x10c43af8a61030e 0xcac4d182531996))) (q (q (w 0x21a41c687e116fa 0xa3c12b892b0746 0x15ec035844b0526 0x154452825f134e) (w 0x1a1c4638960830f 0x15ec5b0863f0b8a 0x29ec196892b00aa 0x1fe43dc87ef13ba)) (q (w 0x97c4d386970d3e 0x1560c38913132a 0x25844b88111180d 0x268c5d682fb0a66) (w 0xf0c36a8347070a 0x12c149828b0792 0x24ac4d3825f00d6 0xcbc47c8995065a))))))) (q (q (q (q (q (q (w 0x1544cf81871226 0x12643c0874684af 0x75c10985a91106 0x187402a899f04ae) (w 0x15ec035804b0c36 0x1fc44e4832d1256 0x1a5c34f87f90f72 0x97c4d381871226)) (q (w 0xe1c689879c80ab 0x1fbc4e289dd00aa 0xcb434f88f91256 0x61c4898697065e) (w 0x15ec025861b0c3a 0xc9a02ac25f134e 0x2b6c441418780fe 0x97c03581d70426))) (q (q (w 0xd6436189a284af 0x112c22088830ace 0xd1c12f859b0c36 0xa3e1098d308517) (w 0xa4e035810d1a51 0x19e2151c2090785 0x1544bf43098c12 0x1542f9827080ab)) (q (w 0x11c23d81d484e3 0x2b4466980df0052 0x27144ee84e509d2 0x1ecc3d88a110dc6) (w 0x14cc2bd85a31402 0x1b544d189a70d42 0x267c33c86770932 0x184430e86010c0a)))) (q (q (q (w 0x17cc02589470c36 0x136412f869500aa 0x12c642829283ab 0x338c03580550be6) (w 0x97c270859b0426 0x1ac4bf81d511f2 0x1f7a149c2711256 0x75447c80550be6)) (q (w 0xc9e138892b12fe 0x35244d186d5133d 0x95c46185f5114a 0x2c5c18b89950f36) (w 0x15402582350516 0x3ec29a869509c2 0x28443d987930dfe 0x1364441891315c6))) (q (q (w 0x341c2ef425784be 0x9f40ad815f0116 0x12c30d844104ae 0x23e427080550be6) (w 0x229212bc06b03aa 0x58c0eb82090502 0x2b8c50887b300d6 0x97c26c88831226)) (q (w 0x25fc149832704ae 0x267a12bc2711256 0x258426985ff0cf2 0x95c140c0850116) (w 0x18744bf81d511f2 0x12c30d84470882 0x17cc12f859b00d6 0x95e138892b00aa))))) (q (q (q (q (w 0x23e443481d51255 0x1ac11f8d0c83ab 0x1542f9804b04fa 0x75414081d504ae) (w 0x186c22384410c3a 0x97c2cd806b0096 0x12e4bf80550be6 0x12c4b88d211329)) (q (w 0x1992025c0550be6 0x340202ac47f08ea 0xffc282406b808e 0x199a0eacd390de6) (w 0x31ba12bc8450c42 0x97e2c4850108f6 0x9c639d87a90a8d 0x36424880ad080d))) (q (q (w 0x10dc2a34281885a 0x158c2ca8c0c8517 0x2142149c92d117e 0xcf4187432786e2) (w 0xf063d385468747 0x29243e686a519a9 0x227a218c52b0e62 0xdc458983cb0dae)) (q (w 0x11065cd88a8886f 0xf0639884310781 0x227a218c6611339 0x2ba223c2030432) (w 0x31bc48c444b866e 0xf44295843908f6 0xafc1c945639222 0x2eb46378b7d0676)))) (q (q (q (w 0xc3e377830e8acf 0x162435086e30871 0x1dc3d2456d8b06 0x17163178a708b5f) (w 0x14ac52483490781 0xf7c1fb8cea8693 0xdc436b83ca8783 0x19b433584288c23)) (q (w 0x149467b8a590dc2 0x14d4420837d0b36 0x21c230dc53310c6 0x222230ec92f191a) (w 0x4099466b991a 0x144568add0e2a 0x2222377c52708b2 0x86c40e46ff97e6))) (q (q (w 0x276c652470b8426 0x1b544c68747875e 0x1fbc53d89dd149e 0x1fa409e89870d3e) (w 0x263c5f689910206 0x28f434a85250a82 0x1cb43afcbf310fa 0x112c4868859124a)) (q (w 0x187630e884c8f27 0x1cc24c878d0ccd 0x1e36430842f0852 0x1e3442989af10b5) (w 0x33dc30f862f0baa 0x2b7c5708c2b0faa 0x138428988631082 0x14cc29a8c2909b2)))))) (q (q (q (q (q (w 0x11ec31f8d1c8f1b 0x1dc21684990cc2 0x21fa3cec3f510ee 0x1754442879d135e) (w 0x293c36186d50c3e 0x30ac5ae8103003a 0x221a3cecc8d17da 0x11c3c6879d17e6)) (q (w 0x140461783db07ea 0x27144ee880309d6 0x1fc43f787f71422 0x136434a869f176a) (w 0x149c292844b000a 0x14cc29a8c290a62 0x1bfe37f88648f1b 0x14cc225861d0f1a))) (q (q (w 0x2dc43487930a6a 0x1cbc12d83ae8f1b 0x2464361861f121e 0x200c36086d5122a) (w 0x1fbc3fb8a7b13ba 0x245c43783770d3e 0x14cc29a878d1202 0x21a43c986950a4a)) (q (w 0x33aa12dc72d016e 0x1e3607c852d0a7e 0x1e4e105821d103d 0xc7a3cec66b10c9) (w 0x11ec33047df9852 0x1d7c49247e188e6 0x112c05b886910b2 0x20561ee84388ebf)))) (q (q (q (w 0x2eb241cc21f0c21 0x24945f6898f15aa 0x3ac3af80b710d2 0x305a3afc31104b6) (w 0x1a9c21c48458d52 0x214636886cf08f6 0xff431f8a3515b9 0x11ec138485f87f2)) (q (w 0x220e36786d10d4e 0xf0467f86a70fcd 0x229607884d907ba 0x143c26586070851) (w 0x23e636b86c09187 0x244e43b88c31109 0x244c1bb855b11f1 0x176056805c9227))) (q (q (w 0x1d7c05b832f1219 0x3e40ee8a2c8ebf 0x24ae06f800515b6 0x212a30ec61d1201) (w 0x11ec3a0494797da 0x1a2c58786cb0746 0x6dc2d443a3985e 0x1b3a4b0c85108e6)) (q (w 0x22b24b8c6a90676 0x2586617853112c2 0x4cc23d87151159 0x1435488450d96) (w 0x3124bfc047185e 0x1c841c981fd056e 0x16a4378870f0eb6 0x2144239847d0266))))) (q (q (q (q (w 0x30bc00288ad12c2 0x3164bf8531008e 0x251c61e8bed104d 0x1bc63ef891688fb) (w 0x1c8615b82bd04c1 0x2ae0558bc108f9 0xb6c20085e904c1 0x1c8439b80ab1816)) (q (w 0x2ae617859b0da2 0x9864a3870b08f9 0x6f439b82db0185 0x1dac0558391036e) (w 0x49c00287410e66 0x16a2055c047185e 0x98405581e708e6 0x1c540ba81330de2))) (q (q (w 0x25fc06287070e36 0x2fe429885330c3a 0xa4012802709ca 0x3ac06f80ff0042) (w 0x21a4197825b1256 0x27743dc8501008e 0x1c7c3848a11138a 0x1fbc3fc8127160e)) (q (w 0x1a7c5da87fb0fe2 0x1a54270875f0b36 0x86225800509b2 0x1cc43b483f707c1) (w 0x11642a387a70f52 0xfdc1fc85d08157 0x31623287e68187 0x3fe29e852b0ef5)))) (q (q (q (w 0x6f64ad855b10ed 0x98631786070bbd 0x213449688c3123d 0x10d414542db924a) (w 0x8405b89908517 0x22a42ad8866886b 0x151e40a84e488fb 0x1bc42e8c79d1231)) (q (w 0x14cc29a88690c3a 0x3ac21a80210896 0x1aa010c32f04b6 0x271427285010052) (w 0x2ed43f887ef1422 0x1426c86950d3e 0x17a65f6891880d7 0x1ee428080471255))) (q (q (w 0x2ed43f787f9138a 0x1ac26c86950d3e 0xcbc12d802100d7 0x2e2a010c4350896) (w 0x238c44489ab0426 0x26b212dc04b10ca 0xfec1e044358bd2 0x4c400143c187ba)) (q (w 0xf741e084390a0a 0x162c2c280f109b2 0x17a610588668b0b 0x249212dc25b1261) (w 0x23a2378c6d30daa 0x116c33347078c5e 0x9c422e8d428ccf 0x10e202ac0550a2e)))))))) (q (q (q (q (q (q (w 0x2642333c49d0cce 0x1412384c9310dae 0x1c4423c858b0266 0x136400180090872) (w 0x2607880fd000a 0x1c2e42c88bf10c1 0x263c4928c2b1219 0x14d42e889ac8e23)) (q (w 0xcbc010844b0af6 0x1c8654484ea8ba3 0x74c05680b5169d 0x4f444f89fb0736) (w 0x40c4c887e90b1a 0x263c492890d17da 0x15c422585d110b2 0x21a405b832f0042))) (q (q (w 0x21644868a3d0e5a 0x1d7e05b832f0896 0x24522e8c5d10e59 0x3123b4c90d0da6) (w 0x1d7a062c6c70c7e 0x4f43d245d18ba2 0x3bc3c646c7826e 0x24345f689248ebf)) (q (w 0xcbc05b8869131e 0x24c23d4c5d101d6 0x21a43efc91917da 0x3ac3d4857b135a) (w 0x174619780210ba2 0x119a14ac04b0529 0x12c1cb44678096 0x1ea60258af4872f)))) (q (q (q (w 0xd9a1b5c04b06d5 0x12c56143678096 0x23a60258b3e902b 0x2e22495c04b16f5) (w 0x12c5ed497f8096 0x26560258a5c9317 0x2ad24cfc04b1755 0x12c55449a38096)) (q (w 0x27660258ac6934f 0x2532008c04b0021 0x12c5d8494d8096 0x5e02580169403) (w 0x2d5200dc04b0035 0x12c5d34a598096 0x29c60258b9494bb 0x120a544c04b1715))) (q (q (w 0x12c0c244838096 0x2a3e0258b34830b 0x27da321c04b0c85 0x12c0d549f78096) (w 0x12e0258c108357 0x58a554c1f10b55 0x219454d8ab58276 0x842bd899a9587)) (q (w 0x1a546574ac784b2 0x2c1e05b898695eb 0x2c3e00280df1459 0x1e92563cac7160d) (w 0x2b5435a4b07826a 0x272430986191222 0xd6c31546b58fe2 0x180c34386ad0d62))))) (q (q (q (q (w 0xfe403187cd184e 0x2b7439886f30f5a 0x65435b40638872 0x18c228845b0b56) (w 0x15e4225800501de 0x14cc12c80210ae6 0x272426c8af50052 0x1fbc53d89c50fe2)) (q (w 0x1a7c3fc87b915e6 0x1bfc49840638d2a 0x1a7c35a80631232 0x112c34a85d10a66) (w 0x15ec56380eb065e 0x2642031c2590042 0x2fcc1a3887d1772 0x21644868925063e))) (q (q (w 0x964197844b016e 0x210a031c06301d6 0x6564fd8859041e 0x21f2301c9c31111) (w 0x262a35ac213043e 0x49c3d646ff8db2 0x270e0b68163144a 0x18e12c80630ba1)) (q (w 0x24c42bd80571249 0x2892010c2590042 0x58c0b3805f082a 0x2c5e299872c958f) (w 0x24345df8bf310f9 0x964197844b10b2 0x15c0318b170042 0x443f6402184b2)))) (q (q (q (w 0x96401085d080c7 0x4ec1cd840c8043 0x17460a0832a881b 0x30745b286e31491) (w 0x8259ac6951392 0x2222010c25910d2 0x1bb460d4b3f8426 0x2d563af84ea969b)) (q (w 0x2d7e287808713d1 0x2132049c0210125 0x2dee4808b738662 0x2e2648c833110c9) (w 0x2e2e045860d1975 0xf3c46e8c1519dd 0x1a5434f87f90f72 0x28443f88bbc972b))) (q (q (w 0x21f41078866974f 0x21d40494447888e 0x93c4744bab81d6 0x2eae5d5872c9763) (w 0x18e00d801700c5 0x17725d5cbab1711 0x2f0630482390c66 0xf040fe80610829)) (q (w 0x199c56e87230006 0x3ec014800504ae 0x84057406181e2 0x95e304827483fb) (w 0x177a333cbff0785 0x1c8e30482390c66 0x10242888a9702cd 0x116c2ef8add047e)))))) (q (q (q (q (q (w 0x12c1a386b70c3e 0xa43f889c90e46 0x2bd4104869f07b6 0x166c2bc85731536) (w 0x1434a84d909c2 0xc0447180eb028a 0xb244744af58c12 0x3ec12d4bdb847a)) (q (w 0x1b641e58bdb1232 0x182457a8991043e 0x238c0a289ab0602 0x190c1ce83c884b7) (w 0xe7666d89f311d2 0x18444482d70f51 0x16841ce891901f6 0x2a6c36d8b950412))) (q (q (w 0x166c2be85790ae6 0x195c47180eb028a 0x200c3fc8af31392 0x284427280290fee) (w 0x26b412d869f0fe2 0x1a5426c8bab03fa 0xe5c2dc83c680c3 0x6a42ac80a10772)) (q (w 0xbd43218179035a 0x87c471866705fe 0x10c20a439d9156 0xf0437484750a0a) (w 0x1a9431187350b22 0x1ac435b82b50a32 0x22241ce83471256 0x246407d80f10b0a)))) (q (q (q (w 0x1fac4b383dd10ea 0xa40308991043e 0x27244e28af309ca 0x1fc43f787f91422) (w 0x26b4471825b0d3e 0x1434a84d901d6 0x1cb45d581fd028a 0x28543d6892680c3)) (q (w 0xfcc03f827c84b7 0x1860308930873b 0xe5c28cc6430785 0x24c6648b888ab3) (w 0xd94321409380c2 0x16e6075872c8b0b 0xc7a311c2091455 0x3492333c3710b72))) (q (q (w 0x5145ff8ac3139e 0x9f2352ca9b0412 0x2b0e0258a2b8472 0x3ec44483770d49) (w 0x15f401088ff01d6 0x199e39686671232 0x18463088cdb0c85 0xf2c1e383950c85)) (q (w 0x269c32189508d4b 0x87c4a8c6a506ca 0x2e56384899115eb 0x24c47f88e30cce) (w 0x10ba030c0610042 0x8fc13c4093942a 0x18603089308ccf 0x4e405a81cd03a5))))) (q (q (q (w 0x210c07b8890816b 0x243c07681d4839b 0x21ca0eac4d91096 0x133406d4bab984e) (w 0x2fe643a81fc97b7 0x30563968c1181d6 0x218c425834f0d61 0x306e1968918982f)) (q (w 0x307642c80f71219 0x22f261ac3351095 0x21d245ec50f0116 0x18bc2ef45b98b72) (w 0xfec2824c4d8c12 0x31d61be89f298d7 0x27a2657c20b0fd5 0x32bc43b4cbb8116))) (q (q (w 0x8c41904cd590ce 0x2e2e2878b8a99df 0x2be442080fb1095 0x33fe30485da99ef) (w 0x17a653985e910f9 0x29ce0ff82071039 0x29cc4338211103d 0x341e306875294e7)) (q (w 0x343600c800f1521 0x1860308c151835 0x2b1a60ac37d0841 0x27145798505024e) (w 0x9ea563c7ef0ff2 0x688c3030c1a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(3,8301741982433502462088),(4,465523892145839736004465362548103865081862),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,57180443811881),(21,67),(30,1062977067489263784),(37,58337607564905675761115289),(42,500916249433730844350698202408922258997276),(43,1843368),(46,59847953106111429574983815),(48,38085074496031039651766357),(49,981897982156111924),(53,2109610787560546441577093042208789),(73,4381498186133613593810054096093224),(74,3166850113202627131669033295454382120826470417),(78,39881383643390443131807643919503704200),(85,168797668211071234015058216751266124759044),(87,1376296),(90,4503234736435614099234905578946695),(91,1843241),(97,262473212563341868572330221634),(98,8377635460247557398709697350615090),(99,5801001907481576369783034735730710),(100,9445818460806795862192),(101,5903665252851260727429),(127,119688268305299409180672066),(161,86871620378757),(165,58492684702407144246499531251719020567),(168,117111478493331),(169,855787295844065427),(171,24093032552),(174,4503205020737253030085446568378502),(176,851250156950847580),(184,99135754491495030840434705),(194,1139534413736198289),(195,6235720159176139391109),(196,7969952794534355320979),(201,4612122917624860639254),(202,869283245211238424),(205,945889557857589533980372901967),(209,38388006850642804537008153),(211,66800826099900788803485832),(213,36890539414285154468593473806165786772),(221,465523892125557326400555437718122614956036),(222,9335047906772287815708),(224,981901280825409620),(226,3189150858733424164177580376726053472253952017),(230,6641539518845151330325),(234,67963718314292629407490691870258012164),(254,92365956767829),(275,62870599741582824055120008),(276,9445746396616225054880),(277,7969754636150751002757),(278,126035202690291252641546290),(279,77380587593332632860598448),(288,309521886338902317915691253780),(291,810742502202318980),(293,17978397957210331305040564430511291637126983978425291637096469),(294,1324083581899038726),(299,1085464278562291876),(301,846821413884134242736748691478),(303,115465033918169381509677135),(304,1139543210366369956),(308,97318457368713),(312,2515281263158786803703400460992540),(319,1139531116745236676),(320,4706034071859284608583636526178440),(321,1769972931565568044),(324,105565935476894),(325,12839492374438441771036),(327,7969952812676565639318),(329,191585055112009721740536234831554243045865917214752832),(330,102266259734690),(334,130870204740245898366582796),(335,120960776315013),(337,7121298999746992791705),(338,42540427909024748703890405990354649232),(339,12148121748),(347,1720444882952527919),(348,2271892347914856037619194541916176),(356,77379812613877415105822880),(365,490283500006225885933737607192),(371,68629144009654251201440942259461283910),(381,4686036001307006525513),(387,38388006850641155605127190),(388,8892402629995650220201),(391,19949416080169151068422148),(402,108202919607636519171989542),(403,1139514621720789020),(420,2329486768818076099167292585872298860717289813557358460956),(430,15237582624165011775561),(431,77380587521266241387331744),(435,851279847053607069),(437,1139514621251829917),(444,7084401004151520624668),(447,129757942816937),(448,864795044384989340),(449,554661217346772489492417945750),(459,869299742987010207),(462,4706043976286440924873786215661721),(465,63473212897509327714118340331534966802),(467,38388006895679902000398401),(471,945894393560867997995703713830),(476,7969754636151019479173),(479,124825649627337670324174870),(480,2150158273491421285300415744196626),(486,815235655193903188),(490,27381252195),(491,887298196832829572),(492,896305396087570564),(496,1459208065542299652),(497,1459212463857246212),(498,1139527817472057497),(505,954875284611965060),(512,12027736546106405347334),(514,13826064583),(515,13826056326),(518,8191223655824838877337),(527,20771479616327491572077834781940203566),(528,12617949353),(531,12654961887705280823366),(536,111230030337156604477898832),(538,869276100399693876),(539,76471679349086047502598174),(540,15053020595190753755202),(542,923326993851793540),(544,9298028299147228971038),(545,932334193106534532),(547,869283245211238428),(548,986377388634980484),(549,1376281),(550,119860593524899),(559,12147990661),(562,27112816739),(563,77379554463061318557016224),(564,15570935972),(567,138554573168781),(574,8302030215556687446044),(576,70125667467947571225632921),(577,58337681405932862709162129),(582,14966907014),(587,3914973049549123985351988359110680),(589,1139516820744937641),(590,123314603042287727034376258),(599,11140587543),(601,117108659953811),(607,72845418376549428609794188),(627,1531274456545656852),(630,1842030525603495980),(652,58337681405932863178948768),(653,126941712488478997090025498),(675,555397317357814416417362688845659675107394),(684,477901681540642181157739561119),(689,67798376111195500999202731406769315892),(691,7748667836847930531011633986666526),(692,1135030266232471708),(694,69294284817881582947115519375483510850),(695,12986944724889504325663),(699,12986944727088862855199),(706,9334921799940844101794),(712,2555846082366163931527589801771038),(723,14056855885013754445856),(726,314474553190377023139033096212),(727,76169742915970285777748092),(728,1139534415749677217),(729,130870499888153826834022420),(730,2109625643747786017824911181217800),(731,106390158035979087915786269),(732,6678482520200662671445),(733,12987016787982039638033),(734,29319845718422569682706454),(735,38388006850642804872568861),(736,4685941416917932957721),(737,61149051897978828111922237476950573104),(738,9445872508950126600368),(744,104464746012807),(745,1153060608465928389),(747,9482707447554684715196),(756,725163659088871452),(769,869294243817963548),(775,103367843513969610435764303),(776,76472859994752709825937568),(781,294037365889487360497210729440112649347096),(782,7084108205846123741208),(785,869283249036443676),(788,1639378441600868428),(789,1639371844329504812),(790,1639378441399271468),(794,77380587593335931865243849),(796,140754468438189),(797,1135039063399170220),(801,869296994543542434),(806,13503521126143398363182),(807,13503584177088541343790),(809,16108085454),(810,16040706222),(815,123709823819977),(819,1044928033423687813),(821,1139510221795737628),(825,8301994206003068993669),(840,15385134060406556999730),(850,9445602263832808669344),(858,869283249036984348),(866,8301994210403799998597),(867,1134991228871409788),(868,7969808679346279424133),(881,126035128930346450903801933),(882,1751936540138848260),(883,1769950938648330244),(884,1787965337157812228),(885,11400650838089163833364),(886,1751958533056086060),(887,144295842350401367136423780682254497538054),(888,1157564208629153856),(889,1842008532686258180),(890,13245509912287100198982),(891,126035128903314407644758076),(892,314471832406338143370275766292),(893,105560163221545),(894,1013430876733087897),(895,8892344059559182352544),(896,14020097521899197530204),(898,8818588621107931717828),(899,1139543211641413789),(900,1157564200911634496),(901,5192846570411012556323919779069976),(902,14295670917),(903,3252503),(904,8264880003536931782708),(905,9297848146914051948629),(906,3350807),(907,12654610563498200170504),(908,3547417),(909,3350811),(910,3547421),(911,3547423),(912,4280113046196610170900),(913,132504305901737),(915,3252519),(917,3350823),(918,468424944620576788),(919,111225861386506744800010288),(920,14352044320389790793794),(921,14499618272979467206722),(922,1783483730447679532),(923,1819512527466643500),(924,115465033918152339079348286),(925,14794766178158820032578),(927,314470925933311835585707712529),(928,14942340130748496445506),(929,1085491219550249096),(930,548917),(931,945894394409481280728995782750),(932,67102393593621030745907350),(933,312047864918742110069964456201002068973286597073190918),(934,990909029500231833),(935,3252537),(936,131952670482472),(937,77380144848956865694474416),(938,118761551700173),(942,123617351082568498106712094),(943,262471398990104467994314973190),(944,3547457),(945,3252549),(947,3252551),(948,9482765963555997745204),(950,15053034108739421585474),(953,1540298698834763798),(954,22079766632),(955,124826092304153396034289690),(956,126035018123768025208995866),(957,14610298737421724516418),(958,2990417),(959,1153060609002791125),(960,14020097521897922011165),(961,756685010740740136),(962,2271892346101135253292025345753104),(963,900800198816596040),(966,2150165700526935801809428260470790),(967,37783433354950489835978772),(968,314474552673922235021151223861),(969,1013398437112299536),(970,29319919527919614859411478),(972,114852565098911132782338093),(973,29319919496391666742583325),(974,1139510219982995480),(976,954843394345042004),(977,864771401797632064),(978,1134987379439861884),(980,9445602257235269116061),(982,12618036865013211799574),(983,80273342496894),(987,3023201),(988,3514721),(989,103366240968837),(991,1080944183911415920),(992,80273342496854),(993,80273342496870),(994,14093884498192089227295),(995,314473646385417427664969064521),(996,124825428261900238379884582),(997,1062957276078612647),(1001,3006791),(1002,684627416702812184),(1004,15053047628335000698926),(1006,3088753),(1007,1139492078041432116),(1008,13577312604388730724423),(1009,140754468872380),(1010,4219246329085289787507094672441476),(1011,15237560107816880586802),(1012,1008886589873487968),(1013,8301940149613870915732),(1014,810728206269186100),(1017,12544348966810663952413),(1018,11275149385),(1022,657604719426961424),(1023,4280108547545120710678),(1025,3481969),(1026,309519165997544756919897989124),(1027,61147003104704681136571173945312116802),(1030,3137877),(1031,864775251229179968),(1034,1135039063063625924),(1035,1139534415280120004),(1040,22885146728),(1041,563007134200651836),(1042,8117540287063193264261),(1045,38388006945224996063715360),(1046,972888031169290375),(1052,9335065917328211706009),(1058,1720444882952609823),(1063,4612154446121257369632),(1064,8276168942867201469388755357417534),(1071,519972560441801817345535937475277471891460),(1076,1376321),(1081,886453928013460644046087454726),(1082,12148088980),(1089,4259615216966928964569845422441027113862021148),(1093,38388006895683748747452445),(1098,38388006954232195318456352),(1099,62871559003799854343397511),(1106,309054892186277237209020881590771383074555415610171398),(1110,123314344747336099095494722),(1112,13423149161),(1114,117110136447123),(1116,309520072249205632218578780192),(1117,711647912471830561),(1118,8892344063958369771673),(1119,633898146196781235403209572504),(1121,8892344063958369992857),(1123,108202919607636519910301769),(1125,933473288400235097203642277958),(1127,37726427264749282499526175994953913115166671781892),(1129,12617996332616565071891),(1131,810695766582026292),(1132,1044928033289609351),(1134,4280113052794351124512),(1136,954862087519248519),(1140,869298644079460514),(1141,900818887359651892),(1148,1139534415548391612),(1154,983027757818548728225922727940),(1161,5132006762590611102262245712265244),(1165,1044931881915711623),(1166,1080962875139153972),(1173,869298643609600157),(1178,574469467638996422422275620996),(1180,99517144924293),(1182,810733703222796349),(1184,7969898756287098986646),(1186,810732055700734004),(1187,9334921779597931872280),(1188,4280153591237036081169),(1189,981897982155882520),(1190,9445602263832338890897),(1191,35062686128491323942240273),(1192,9445872482559229968544),(1194,8301940149613870915734),(1200,4549872030445510235590201543533733273726607383),(1208,1720444882952626235),(1215,9445602257235269124253),(1221,9445818439364506828960),(1226,105015844151461),(1231,9445818439364976591008),(1233,77379554359460933129224351),(1235,1139516821281816738),(1239,12618036868861838114889),(1240,12618036870511105556559),(1241,1153027619224289430),(1242,99517413433477),(1243,1720444885033271358),(1244,1540282755446382614),(1245,940937193163764747767149928516),(1246,1720444882952806462),(1247,35062317171089103640510484),(1248,12618009843414641926169),(1249,465538182665307046970408052584657457922112),(1250,3383639),(1251,12654934849062871531528),(1252,3416445),(1253,8560194582591139020881),(1254,309521886338974382107604516896),(1255,58337681405923517195878537),(1256,14093884496544566927422),(1257,140754468872412),(1258,544759509646406076895413289100),(1259,8302039248048467902494),(1260,1139514621721690274),(1261,10066845735),(1262,3383679),(1263,3137917),(1264,314474553190408551085338230815),(1265,689133764974657566),(1266,1067452076055724084),(1267,9297884160865784561694),(1268,8302007698110253547656),(1269,7969862721992052097160),(1270,106114617516182),(1271,8006697660041149349940),(1272,3137913),(1273,103366241099924),(1274,314474553079809160784370073648),(1275,1013429776953188487),(1276,2271904730338006202848682145497134),(1277,869283249036984350),(1278,65287639638491247896166430),(1279,37782510954692559136620573),(1280,869296994543485073),(1281,38387896273767753061204000),(1282,38387564200849228427763744),(1283,3468379745758919294996),(1284,977365238222061640),(1285,13577312605488175251504),(1286,977365238222078024),(1287,67103094659984316997820566),(1288,3416405),(1289,2892117),(1290,1049444271125954600),(1291,139104396050628),(1292,8006751703236677795904),(1293,129755862565033),(1294,29319919527919614859722784),(1295,886403455692537632954362961958),(1296,4686036001856762118173),(1297,9445818439365111021737),(1298,8006751703237483102272),(1299,977365240235425864),(1300,8006598580850152505374),(1301,1044931882184417416),(1302,19948382936384840604368900),(1303,57429843203460139597349006),(1304,689132662241525788),(1305,16106987593),(1306,1720444884026613847),(1307,8006589573650897764380),(1308,1153060607593291933),(1309,7379386762146062336052),(1310,12147957893),(1311,104464276201511),(1312,1153060609002799292),(1313,689132665060360244),(1314,8855126288044705611828),(1315,1855536379099480096),(1316,262470492037476332793191841836),(1317,117110606307475),(1318,25703645288),(1319,1153060607593291957),(1320,104464947265671),(1321,106114214781063),(1322,5903665252851260743816),(1323,7305671843998910709895),(1324,9445602259984048185489),(1325,65287861030954679275782280),(1326,1085473625552068770),(1327,29319661241973535297241117),(1328,139100368904340),(1329,104465350074518),(1330,3514709),(1331,9297843613625530097688),(1332,6641553030194527731764),(1333,725163659089330240),(1334,8892375584755768656008),(1335,725165861937872960),(1336,1139543209829220512),(1337,725163654659670032),(1338,127554691555464),(1339,3449209),(1340,35063018169885750225788957),(1341,3383655),(1342,1720444883154198590),(1343,206715971493961),(1344,905316444773875824),(1345,9445746394416664543325),(1346,38387564200847578690469936),(1347,16040648878),(1348,9445818439363231744157),(1349,8560158544446727987336),(1350,9445818439365110866080),(1351,9445872497404113436834),(1352,711649014467035166),(1353,972894627433619589),(1354,8892235973167320187016),(1355,84122774044798),(1356,9445872482559699689625),(1357,10603995231),(1358,114852565098911131373051949),(1359,118761551634580),(1360,7969898751338826875025),(1361,127557376254148),(1362,120960776315085),(1363,77380587593311188625367193),(1364,12986944727638283100177),(1365,7969714102104837128325),(1366,123160269275291),(1367,127557644656804),(1368,5213094309532466471032427897823368),(1369,7969862721992052097172),(1370,720663361822556296),(1371,1724930340168548422),(1372,117110136447129),(1373,257520848017045989606123896840),(1374,4280113052794485342240),(1375,99136086640987943144570948),(1376,262470492258846274375257702404),(1377,4705996929728359232140798472691848),(1378,76171182140357687318487176),(1379,4203951833368481233748786171692991010761654336),(1380,117111142907997),(1381,711654512695975969),(1382,309521886338924840862301519904),(1383,309521886338924839761984585760),(1384,12618144956902162448454),(1385,8560081976655388745861),(1386,12147916861),(1387,12617949357),(1388,38387896215219308503482400),(1389,12986944728738130296861),(1390,262470492037476336092465086468),(1391,139100368904339),(1392,139100368904325),(1393,12544222866021097578525),(1394,15570600005),(1395,14020097521899197399100),(1396,309520072655047512638869700640),(1397,1080973868241920017),(1398,115465033918161135172050969),(1399,38386973855493775927328800),(1400,114852565098911132782436397),(1401,3514697),(1402,77380587521253594587480217),(1403,12987016787982039646225),(1404,810733700538114069),(1405,3121493),(1406,1139534415280119956),(1407,8892402627796626964589),(1408,114852565098911131373248581),(1409,14020097521899197530172),(1410,277331515939624790701357154348),(1411,76168193389470842753155196),(1412,23019290728),(1413,7969898756286629200020),(1414,864776896871931929),(1415,1106912743459423043588),(1416,1135013221788254238),(1417,869298093987987615),(1418,102762974748764479068282900),(1419,4612154446120787550228),(1420,7121298999746992791697),(1421,12618144956902162473030),(1422,127557644353669),(1423,66497856775239681491239059),(1424,29319919505397767626555414),(1425,120960574455941),(1426,981897982155816976),(1427,120960776315081),(1428,92365487071272),(1429,716158662482231443),(1430,959354142341644435),(1431,4686035998005518393373),(1432,38386973832974677473402909),(1433,72845455238512379174199438),(1434,4649875535349972493188054355566512753055637550),(1435,2535603292888472296343974051045405),(1436,37783433305411991298629661),(1437,7084252354570109820981),(1438,972865491113812104),(1439,869283249037230108),(1440,9298023809293577584788),(1441,14094060152324136845406),(1442,9445872479810383380520),(1443,14093884496542821785631),(1444,12581242475301330190396),(1445,4280153585191131619360),(1446,262462633392378466706752110620),(1447,927845987111796879),(1448,13208364209916567248966),(1449,792726454291046533),(1450,462803294968580892117430001136235794636806),(1451,117110606307481),(1452,206715971575881),(1453,38388006841633956014825492),(1454,12617949317),(1455,8301940144115842990225),(1456,14093884496544566927454),(1457,14093884498193834369118),(1458,114852565098911131373150253),(1459,972894630655205529),(1460,12544348967910376710164),(1461,1139540462392541341),(1462,8302007716801951219860),(1463,16913170549),(1464,3137895),(1465,105563317338165),(1466,103366240952467),(1467,869298644079460476),(1468,7822131103828367581207),(1469,105565197107264),(1470,572025879132880958),(1471,14093884498193834369086),(1472,314470321470415540720478142508),(1473,6235715653377287422097),(1474,864738962110472256),(1475,12986944728738600329247),(1476,12080840830),(1477,8892344063958235553945),(1478,13208422760010325221446),(1479,114852565098911130903347229),(1480,77380587521266241387438240),(1481,103065538357668497993728060),(1482,626455996784927989131194925120),(1483,7969898751339095335045),(1484,99136086640987943144554504),(1485,106114013454486),(1486,117110136406169),(1487,972865490711134341),(1488,3894601498590536225347564347064373),(1489,972865490711117959),(1490,12987070831177568526368),(1491,22884974677),(1492,8781442908838572581009),(1493,886453928013460644046087454743),(1494,572025879132864572),(1495,3088727),(1496,7121294492298605027490),(1497,9445818464106471563440),(1498,468426044132204566),(1499,995365345026703420),(1500,4686036001855956811805),(1501,4280113051144748154902),(1502,25233784917),(1503,4612154440623094734868),(1504,16174653609),(1505,855787295844065437),(1506,515044718053547161499015979150),(1507,77380144857964063808102545),(1508,35062686155514022157951014),(1509,972864940955279495),(1510,9298023808193663434908),(1511,14227914835),(1512,1080973869248733255),(1513,1720444885033402430),(1514,4685941416917932957718),(1515,99136086640974748669059080),(1516,1067447680156934276),(1517,72845197015620544095158408),(1518,7822131125819338842196),(1519,999895335282401430),(1520,6641539505101927538740),(1521,12080840745),(1522,869298093987987519),(1523,4280113051144748154950),(1524,103370241550161298137358400),(1525,7969952794534355206277),(1526,139101174407316),(1527,14093884498192089202719),(1528,113260906021007),(1529,106115020071065),(1530,1013420427815624854),(1531,38388006895683750760792096),(1532,815232903394549845),(1533,7859218286896569548936),(1534,12987079838376621940768),(1535,106115690905630),(1536,2576153251072795879983591515750420),(1537,59545574077252983581696132),(1538,887303695062114436),(1539,7859218291844841676948),(1540,65289669037080275546341511),(1541,12986944728737324982289),(1542,981897982156210240),(1543,62870636594536924620849285),(1544,815208712997871637),(1545,21104030009139818081447655068085469228),(1546,139100369002653),(1547,7707939625574704835118157600923672),(1548,1711506404651393084),(1549,12080627777),(1550,8264952076524132671509),(1551,14020088509750529450013),(1552,1720444884831576111),(1553,1139516820744904852),(1554,16175145185),(1555,13208337187768711176199),(1556,869298644079050780),(1557,139101174407332),(1558,869294244891705468),(1559,210015244607582),(1560,1720444882952659003),(1561,1157494381789184064),(1562,98966247579700),(1563,72846340826363998915141768),(1564,108312969494662),(1565,4686036001856762134559),(1566,67707668038566549719777425),(1567,12027736547755672788998),(1568,1720444884026400827),(1569,8560104494653659848837),(1570,2576128491667288936085707345477676),(1571,277331515939624790701357154365),(1572,119860593524822),(1573,76472860125378542650794137),(1574,1139543210030604452),(1575,972894630990749843),(1576,117110606307485),(1577,117110941851805),(1578,14905473675745324285998),(1579,1153027620096835647),(1580,1134993975838253151),(1581,314474553190431072933779046432),(1582,314474553190431071832119705631),(1583,12617949347),(1584,959366236432547868),(1585,106115020120092),(1586,972894630655205523),(1587,13023923784178958221332),(1588,287231409033736142291944603668),(1589,12617964804669790404615),(1590,711638567697113118),(1591,1720444885033402462),(1592,1139527816666587289),(1593,13208337187768711651407),(1594,1139510222869733524),(1595,77380144848956864553558185),(1596,28253782120),(1597,23690379368),(1598,1585320401457225760),(1599,114852565098911132446892085),(1600,117111478493332),(1601,309521886338924840860489351197),(1602,1044931881915850887),(1603,14093884496543895789647),(1604,972894630990749849),(1605,1139534415548391605),(1606,139100368904345),(1607,761183660417417232),(1608,111225344864159680946511889),(1609,1135039063399170237),(1610,14757530380152145592326),(1611,139104395993308),(1612,12986944728738130567197),(1613,262463237744553761983627837444),(1614,103366241001625),(1615,2576153251072795848445747727147028),(1616,1153027620096704671),(1617,12986944727638752886815),(1618,14093884491596093440062),(1619,7748766879002470705780076850241606),(1620,7969898762884168753285),(1621,115457101755155197662339103),(1622,4280113050045102309444),(1623,8301940149613803806868),(1624,1248986025796747394734326425294449235749904430),(1625,6973648475517619568776),(1626,972894630990520453),(1627,99517144965267),(1628,9445602264933595340953),(1629,68010047252079178109100182),(1630,6494015113553259995281),(1631,1013420428419653785),(1632,117110136447109),(1633,64382531833391551414771816),(1634,64382531684758469925994556),(1635,99135939067026007887781958),(1636,139101174407337),(1637,99517144965253),(1638,9298059812248247607377),(1639,15532653963203970875430),(1640,9445746381771072995481),(1641,14093884498193632993367),(1642,557124100550373124896297566236),(1643,102763306875732796166021140),(1644,12986944727637813362705),(1645,106115422920873),(1646,1139533865792569532),(1647,32038674249289998237229062),(1648,761196308224704647),(1649,67707668079102794858152084),(1650,120960574890132),(1651,306081193073570516176098842312084008909543208933965828),(1652,12986944727638752878617),(1653,262470492037476332790507159556),(1654,1044931881915711621),(1655,12148039828),(1656,23690281043),(1657,31435539712245216116482073),(1658,77380587593332632860565680),(1659,810733705034899477),(1660,1044931881915957381),(1661,12080971928),(1662,12618144951404268740681),(1663,132506990444713),(1664,163423802254450953630540414980),(1665,119687567288493311217205314),(1666,17614096571487847391846150224063021060),(1667,77380144848953015792959657),(1668,990909029500002437),(1669,129757943079113),(1670,89620801962014),(1671,8276094665860639745236720700375072),(1672,8892235959972979155080),(1678,2150187984958800258232302042628102),(1681,972865490711109768),(1682,104464746012825),(1683,12987079838376689066064),(1685,6235715655576511996049),(1686,14094060139677538213911),(1687,106390158108042179981795401),(1689,91270136668223),(1690,314473646385412919117069566022),(1691,111225344855152481960271920),(1692,15089828501747556081668),(1693,14020088509751603191861),(1695,871547570426130338869020368921),(1696,12148088853),(1698,933444573054567718107344601165),(1699,14905541226988472623148),(1700,1153027619291398303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344e11e860b04f1 0x3456045850f02d1 0x216268bc3351201 0xcb45374d198662) (w 0x294609e8a509a37 0x347e080810d0fd1 0xa52690c32d1249 0x1e92694c2ed05f2)) (q (w 0x23f4454892f14a6 0x15617180549a63 0x34f610282191125 0x350e10f821510e1) (w 0x1fc08689c3124d 0x247a4e1c59b09b2 0x270c4078bf5170a 0x28944a0891e9387))) (q (q (w 0x31ae0988c6a970b 0x22246a5c36f0841 0x23fc48c80610a82 0xe7c14a4d4d8042) (w 0x43c43a4d4f8742 0x24c419a88651aa3 0x8447f89191a9a 0x353603085411112)) (q (w 0x24ac2414d538662 0x73c1278b4f02f2 0x4ec692847103a6 0x15c4455859117fe) (w 0x264410c88e312a6 0x22c54b816a9aab 0x355e51389670772 0x1ba409787ad1335)))) (q (q (q (w 0x1364635895307be 0x31ac00484ea9ab3 0x1fbc50889c51ab2 0x3fc6ab869f0fe2) (w 0x354c4328d550b16 0x145c34a84d90432 0x14f44a9802111fe 0x150444485331322)) (q (w 0x24c26a9cd4d00c2 0x35346a98d55865a 0x222456f87ae9a9b 0x2d7454d853514a6) (w 0x322c4c84adf86e2 0x26b4292891915be 0xddc3524adf9262 0x16146a44d538432))) (q (q (w 0x1841988ade8b0b 0x21946a6802111fe 0x146256fc865066a 0x73c1bb851982f2) (w 0x2ffc104813b1112 0x15c42be8a9b0a6a 0x238c4988b9511c6 0x14d43358c1a972b)) (q (w 0x35344d68adf172a 0x355e030802111fe 0x1d7c68a8c6b12cd 0x31ae4a984d901d6) (w 0x40c3d782531a25 0x35644b3808b1a2a 0x13643f88a1109d6 0x23fc54b89910d2a))))) (q (q (q (q (w 0x1a7c4558d138042 0x31ac689869e9ab3 0x145c34a877b0b22 0x14fc6ab899112a6) (w 0x332c54b80610cd6 0x23fc56f8d4d135a 0xe844ec45178042 0x9242108d250b23)) (q (w 0x22ac0ab88e30be2 0x1a5423c847f0b16 0x55e01088ff1336 0x1a540ab8b090a2d) (w 0x306c6a689ad15be 0x23fc0308adf172a 0x1866a689ad0042 0x26445138cbb12cd))) (q (q (w 0x1a5463d8ba482af 0x145e0958bb488f3 0x2c5c23c8cf300d5 0x162e07e8b0e88f3) (w 0x10b2035c06b0e59 0x247c0458adf8c1a 0x12641ed83f50816 0x16940eb8ce2972b)) (q (w 0x1cb43fc80eb0f72 0x166c34a84e10d3e 0xc72635cbb5024e 0x5c00e4c7b846e) (w 0x28aa65dc0110036 0x21d448642f985f2 0x332e0938bb49457 0x1f52679c1770355)))) (q (q (q (w 0x344e42081070232 0x1ff23bcc6a30ef1 0x1d4042807f196e 0x1d40bb87ec9a9b) (w 0x22cc0b181ab00fe 0x27a628789e88357 0x355e265860d0cf9 0x2d526adcbaf0a01)) (q (w 0x1a5426c83f70782 0x347c6714b558a5a 0x25926aec6b510fa 0xe5414a4d5f92aa) (w 0x34fc11e8c2c9ac3 0x1a5434f87f90f72 0x10ba616c02111fe 0x34fe1e189cf04d6))) (q (q (w 0x2e226b1c3311231 0x1844328991185a 0x35960798b68985b 0x23a418e82631625) (w 0x22ac5cd820f049e 0x24645da81270256 0x8447f886511c6 0x9ac13185e09acf)) (q (w 0x30b41988d6684d7 0x30b6498806110ca 0x1aa6b3c53318d5 0x26b448c879d0a6a) (w 0x51403089911ace 0x1ae01088ff185a 0x1e76513894112cd 0x266c5ac83f91ab5)))))) (q (q (q (q (q (w 0x1e7447186ff1356 0x166c10f8bb5024e 0x1a5426c891900d6 0x8447f8c2d00c2) (w 0x1e6c455406b9262 0x136410982091112 0x182c6424a279262 0x5ac1db85111ab7)) (q (w 0x1a943d7807514a2 0x22241bb810d0202 0x26b4471872d0a6a 0x289c67180eb1ace) (w 0x1ac4c88bb5024e 0x24c401088ff00c2 0x266a035c4e1185a 0x13645f38a2787f2))) (q (q (w 0x2ed4093879d0d2a 0x1ac2cd821f00c2 0x8447f8c2d1262 0x1a944d989a680d7) (w 0x1ac19a8864985b 0x846a088fe9ad3 0x26b26b6c72d1ad7 0x23fc6b385350cd6)) (q (w 0x35643bd466b8042 0x1a5426c850107fa 0x55c4cd8d6b12a6 0x14b44b38d150226) (w 0x1e7410a88890a7e 0x264401088ff1996 0x35b40308d690cd6 0x2f9a0abc6951612)))) (q (q (q (w 0x13644cd815707f2 0x15ba030c0610d2a 0x55e377860b1396 0x18603580611835) (w 0x1ae2bd853308f1 0x30e29580c30fcd 0x11e6426894710c5 0x31f469c84730871)) (q (w 0x51c07a85a917fa 0x11e20a3c3d10af6 0x2ed4075814700d6 0x2b443fc87b90af6) (w 0x1a5434f87ef138a 0x27ca035c4d900c2 0x298443841479852 0x19ae0a3853f925e))) (q (q (w 0x1e8a377cc290841 0x2b84083842f00f2 0x1bbc4978871142a 0x1e1a3cec3db0042) (w 0x2b84083889914a6 0x247c43b89650256 0x144c335879d10a6 0x2b441fa84e10b36)) (q (w 0x15ec5da87ef138a 0x13a429a84eb162e 0x1fc450884d900d6 0x7f434a80610d3e) (w 0x6ec377884c8cd7 0x15ec3358cfd07be 0x1fbc4e28ad107a2 0x149c2758459162e))))) (q (q (q (q (w 0x136403584e90a6a 0x18434f87f11422 0x241a335c1fd0d2a 0xe6c1018b9b1a7e) (w 0x4a41bb88910782 0x212c48b886f0256 0x144c0fe866b1202 0x2ed409384e10b36)) (q (w 0x2b441fa83d10af6 0xf6c58b87ef138a 0x13a429a852709d6 0x1fc450884d900d6) (w 0x1ae34a80610d3e 0x19ae34a8d390ad9 0x125e24b80eb13e5 0x72377cd4b03f9))) (q (q (w 0x93c5cd8b5301c6 0x10841b088e90c86 0x1bbc435886714a6 0x2efc2c681fd17f2) (w 0x1562377c0611822 0x31ec14a455982f2 0xcac1d0839f06f2 0x4643d182530282)) (q (w 0x224c4388875020e 0x30445df86ef116e 0x466030858d03fa 0x752377c5590359) (w 0x15b43f789c501ea 0x1a7c3f8884b1206 0x75608c869500c2 0x15b61e182f50ddd)))) (q (q (q (w 0x1fb400f885f121d 0x49c09f89150a0a 0x93c4d18b9b0db2 0x240c495837305d2) (w 0x1fb21b9ca531166 0x6bc0e7803301c6 0xf0c2b682f50ab2 0x1494529839b06e6)) (q (w 0x21bc0ea84eb09d2 0x212c448820f1aca 0x464459890d1202 0x15c403581fd09b2) (w 0x1fc43718a110b1a 0x1fbc4ee89c50d42 0x46634a80610d3e 0x51c0798bed10c5))) (q (q (w 0x31d4438414781d6 0x51c426892f01e6 0x24e4698414781d6 0x22a41278441027e) (w 0x6be18f837116ee 0x93c14a41d58042 0xdce1cb8b9b068a 0xc0430687051aad)) (q (w 0x1e7666489e68ddf 0x1fa432180e50689 0xe6c21b83710476 0x227c4c7871114a6) (w 0x30ac46f4437919a 0x38c69849478462 0x190c127844116a6 0x1844210836116ee))))))) (q (q (q (q (q (q (w 0x1e740108437128e 0x1842c6811903aa 0x1e8a220c1fd00d6 0xe841958141027e) (w 0x24e418f89d9049e 0x271412d4939916e 0x48c621869f0fde 0xe84195812701c6)) (q (w 0x81421089d9049e 0x8434a84d909c2 0x16344498939116e 0x94c2e8425b80c2) (w 0x279e07281ce9397 0x353c4e587a301c6 0x22dc18e8b5d046e 0x6640608a0a942b))) (q (q (w 0x1c6438e8803029a 0x5bc34f87fb0fee 0x20a40e8863f03d6 0xbb417582c5125a) (w 0x38c0918b5305ae 0x93c1958927024e 0xdf41bd89d91a9e 0x96c50a8347064e)) (q (w 0x213449788931272 0x51c2208925116e 0x1ac0fe869509c2 0x464030858d0ae2) (w 0x83c2c286a48183 0x245c44881478dae 0x304459890d1202 0x1842c6806b03fa)))) (q (q (q (w 0x3fc2b340c18232 0x125c07a86e90eb2 0x2ed402383d101be 0x1a844ee86cb08f6) (w 0x1a7c3f789c50a02 0x46626c869500c2 0x93c0ccc8e9063d 0x46409588470656)) (q (w 0x49c5be838701d6 0x221a08cc061176a 0x145c0d741eb97da 0x464075802108f2) (w 0x119208cc1fd0182 0x1b2c19e87e70bce 0x34720d7c6a113ba 0xe8c1e087e70bce))) (q (q (w 0x11c34a8393025e 0xf3c3a0875b057e 0x14044ee86cb08f6 0x1d040d784d9138a) (w 0x140436583cf08f6 0x28444e289dd09d6 0x1fc43f7853d0a56 0x2df434f872d176a)) (q (w 0x18434a84d90d42 0x2e6c12483ae84b7 0x49c53d89dd1332 0x22a434f8bb50fde) (w 0x251c37f86111352 0x1a540ea879d086e 0x96c0fe806b00c2 0x218a19ec0c10232))))) (q (q (q (q (w 0x7f419e85171992 0x466060811904b6 0xcac1278379063d 0x2df45da8387024e) (w 0x3ce07580f30a7e 0x93c07283450529 0x353c4e5832b0f46 0x22dc18e8b5d046e)) (q (w 0x353c531433d9272 0xcf4220c37b13b2 0xcf645b8bb5024e 0x24bc19e85c11125) (w 0x46442680f304b6 0x3ce06081fd00c2 0x14043ac85630acd 0x1b8c4e289dd0dd2))) (q (q (w 0x1fbc096812b1a72 0x1a8434f8bb50fe2 0x466481869509b2 0x245c19ec6d71aa5) (w 0x33dc07680f50232 0x3b642589011166 0x245c0a385c11121 0x240442580ed04b6)) (q (w 0x30407988b3121a 0x1ae0fe806100d6 0x3063af86f30a8d 0x44c00e8a5310cd) (w 0x2efc43a810f0206 0x3b66a080610b1a 0x3b4030858d03a9 0x251c3088d3081e7)))) (q (q (q (w 0x190c13e4119886e 0x75611e8cdb0c16 0x44c08c44378a22 0x27ec07680f30206) (w 0x15ec010806b03fa 0x21c2076c0610b1a 0x3ce2dc85411aa2 0x46603a813902c5)) (q (w 0x302232c13519e5 0x224a060c0f901de 0x24bc030858d1272 0x1644528449781e6) (w 0x44c3d188b7142a 0x24bc24b85178206 0x2494449820b01e6 0x15c403581fd01da))) (q (q (w 0x3b6030858d0af6 0xf0c0b1824f04d1 0x3ce1cd813b1a4a 0x1494134c13b0355) (w 0xd1c5dc8bad10de 0x2244480857101e6 0x1ac53481fd0b1a 0x125e07680610af6)) (q (w 0xf2c29fc2f5072d 0x190c4d145479972 0x1b5c2a3837506ca 0x40452987ec8ac7) (w 0x3ac5df886f021a 0x22442b18917092e 0x22cc4868a691202 0x1842bd858d01da)))))) (q (q (q (q (q (w 0x7aa076c06b03fa 0x84c6358d670a6a 0x125e56a8bb883d7 0x1ad424b8c23131d) (w 0x2a520f5c21f03d6 0x21dc442856784a6 0x743dc8c0b15ee 0x14d43fc8623103a)) (q (w 0x75c34a8c6b0d3e 0x35822c8c2130436 0x126c52885c18732 0x164446687e9131e) (w 0x40c089815b04b6 0x18410f81eb01d6 0x7ae076806b03fa 0x1d421bc43702d5))) (q (q (w 0x21ac0818113003a 0x14d4093838319c6 0x13842cd8c6b176a 0xc6c13783c28707) (w 0x1d045eb8c5484df 0x207429584e307f2 0xdbc5dc8bad146e 0x11ec15f826f068e)) (q (w 0x1404637805f010a 0x2774579816302ce 0x1fe409386e3138a 0x2ed41c387f10fde) (w 0x1a845be825b0d3e 0x14030869509b2 0x3b40f58383028a 0x298a137c1fd00d6)))) (q (q (q (w 0x1e922c8c3990e26 0x1c4e03a807f196e 0xc7c1b8859116ed 0x9be0fe806b04de) (w 0x13845da8127086d 0xe0c46687e900ea 0x25941fc89988707 0x1e9403a816b0a1e)) (q (w 0x317c3084437824e 0x271421b85008b23 0x136434f8bb50fde 0xe0e1c185910d2a) (w 0x190c128807504e5 0x2ddc18c88df0f4a 0x96c1c1837106c2 0x9bc07581030226))) (q (q (w 0x3b403581fd03d6 0x3ac24b887083d7 0x1846b3825b14de 0x7ac076806b03fa) (w 0xd8629a8c6a84df 0x140448f8b550b71 0x4c450889c51a2a 0x1fc43f78127025e)) (q (w 0x1a5426c869f176a 0xd844928145000a 0xd84492820b1126 0x298a1c1c31f064e) (w 0x276412882730586 0x53c3d184210632 0xe0c081811302b6 0x1ac0fe826f125e))))) (q (q (q (q (w 0x56e0f588b701da 0x24946b383610c39 0x2fa45c2426f828a 0x2ed43f78127138a) (w 0x166c34a84d90d3e 0x7f40f5815b04de 0x21ba0adc0ed00d6 0x2404534821306c2)) (q (w 0x13846658ce283d7 0x2714475850084df 0x136434f87ef0707 0x7ac13787eb0d2a) (w 0x56c0fe806b01da 0x10de304827a84df 0x24541c38ca5121d 0x1fb44598a7114a2))) (q (q (w 0x1fbc086810113ba 0x24341b0869f10de 0x1ac0f589010d2a 0x96c48b806103fa) (w 0x56c076826f01d6 0x22cc0938c2c86c3 0x158c36b889117aa 0x3ac12d891706c2)) (q (w 0x22cc48081eb04de 0x7f403580ed02b6 0x143c416406b80c2 0x82c2ad846481db) (w 0x7ae1ef8d0482b7 0x96e09f81410fd1 0x21fa137c13f0fa9 0xd221b0c99914c2)))) (q (q (q (w 0x31ea1a4cb7f0c96 0x8145ef8d4f06ce 0x344c42089cb0282 0xcd442388591086) (w 0x16342bd8571177e 0x2b7224bc06101d6 0x110421045b9879e 0x7c09180e30883)) (q (w 0x216a308c84709c2 0x160c2dc475987fe 0x1eb442d45b98b12 0x18444e284d90b72) (w 0x11022dcc58d1086 0x210c43185b9024e 0xcd4030858d108e 0x1fbc24b8271031a))) (q (q (w 0x160c39684590af6 0x3ac27583cf0b12 0x1a7c3f88a1109b2 0x1ac5fc869500c2) (w 0x191c366444183fa 0x1c046a3862b092f 0x27242718b65166a 0x1b8c3a087cf13ba)) (q (w 0x11922dcc6a10d2a 0x104a3afc7870032 0x27141fd85050086 0xfee3fc8af30fde) (w 0xd223cecd4f1a49 0x353c43f86cd052e 0x21ac00e8a51070e 0x27243508bbf10ce)))))))) (q (q (q (q (q (q (q (w 0x51400287ef13ba 0x284426c84eb08b2 0x1cb434a869f0fe2 0x2764210434980c2) (w 0x282e46889991347 0x94c13982a11a9d 0x8f4210807514a2 0x353a50ac8df0f4a)) (q (w 0x2764528831d046e 0x231c34389d094c3 0x349431f838715ab 0x31344ec823311b6) (w 0x2854505823d0842 0x298a505c1030226 0x282e09d8a0b0742 0x94c4ec82c304e5))) (q (q (w 0x8f4210807514a2 0x282c454888d1522 0x29ec505c1130206 0x13ac1ed87ef13ba) (w 0x1fc450884d901d6 0x357a50ac6950d3e 0x298256ec98f0416 0x22c4f44a61802a)) (q (w 0x29824f4c7870fd2 0x2b744f48a510742 0xd4431649e98276 0xb8c45083ad0e5e) (w 0x75c3c988a7070e 0x2a444168b8b14a2 0x27a444f88991452 0xd241388a150c5b)))) (q (q (q (w 0xf6c22c87410f9e 0x40c089872d09d6 0x13645fc80eb021e 0x1fc450887fb0ec2) (w 0x1ac34f87f71006 0x160c2c6857b0d2a 0x140fe80610b12 0x2502220c441028a)) (q (w 0x28562f48877146e 0xe2c38780ff0e95 0x1f143508b7d0266 0xf444ee8c310fe2) (w 0x271426c8501008e 0x2ed434a869f0fde 0x1a84061470f80c2 0x30e1e8869509b2))) (q (q (w 0xe340978b551105 0xd245054a378f8a 0x271467e89dd14f6 0x44c081810f0fde) (w 0x136407584eb07b6 0x18434f87f11422 0xf444ee8a370d2a 0x1fbc4e28501008e)) (q (w 0x13642758459176a 0x1a5434f87f11422 0xd2603080eb0e5a 0xd246b3856f1415) (w 0x3ac27583db0816 0x29ec3f88a1117f2 0x14043fc87b913ba 0x1fbc4e284d90882))))) (q (q (q (q (w 0x1a54030806b0d3e 0xff4398434983fa 0x18b44f487cd1142 0x28542a0852d07a2) (w 0x1fdc40187fb0ec2 0x102e34a80610d3e 0x143c6af8c9717a1 0x256c6ad87e88adf)) (q (w 0x15be2b7816a8c5b 0x87441788bd1075 0x18b46a683f50ade 0xd441d682d705ba) (w 0x76c68e8ca51702 0x1a9c368888308f6 0x102c3e28b47071a 0x277461887fb0ec2))) (q (q (w 0x140402383d1024e 0x1a7c3f789c509b2 0x14940308bb50d2a 0x2b7a16ec45907b6) (w 0x2a3c44286c30cda 0xe1c1678ca513b2 0x22c5288a5710fe 0x21dc4358887003a)) (q (w 0xf6c16e85b71ace 0x44c39684eb0a4a 0x2fe4075810f0206 0x27743f88a110692) (w 0x49c0fe87f90f72 0x110428083f5176a 0x1a7c3f789c509b2 0xb3e34a806100d6)))) (q (q (q (w 0x14ac21c80f51a71 0xf4435086e30e1e 0x13943f789c50a02 0x284426c84eb01be) (w 0x2ed434a869f0fe2 0x3ac1b040f580c2 0x13643f88a1109d6 0x37c3c680f50d2a)) (q (w 0xfe402384eb09ca 0xf445da87f11422 0x271426c8cfd0a02 0x18434a869f0fde) (w 0xc3c1ea822c85bb 0x4a41ef83c11a72 0x1fc41fc885b05ba 0x11c1e889dd1862))) (q (q (w 0x1fbc4e284d90a02 0x11045da86950d3e 0x8b6167806100d6 0x2774637847b01e9) (w 0x1fbc4e284d90a02 0x3d634a80610d3e 0x284426c8c1109d5 0xb7634a869f0fe2)) (q (w 0xc3e06f84e30e95 0x179c34880e10745 0xc3c396852b1a3a 0x31bc371838b08f6) (w 0x30c43f886a116fa 0x140402383d113ba 0x1a7c3f789c509b2 0x1840358bb50d2a)))))) (q (q (q (q (q (w 0x210c60a8610861f 0x28b21a4c33510c6 0x140402383d1066a 0xd863f789c509b2) (w 0xb3c0fe834917f1 0x2ed4116830f06c2 0x1ac34a869f0882 0x1a9c138434985ba)) (q (w 0x21821b0c3fd16c2 0x218c42d8ca5192e 0xd2419a838d10b2 0x1a5434f87ef13ba) (w 0x1104116830f059e 0x1ac608872d0a4a 0x9821a4c2dd00c2 0x214c42f8861047a))) (q (q (w 0x4094886310b6 0xf440fe89dd0692 0x1fbc4e284d90a02 0xb3c5da86950d3e) (w 0x1104116830f07b6 0x184608872d08b2 0x186c429400185ba 0x136428083f5074a)) (q (w 0x1a5434f87ef138a 0xcd4270859b0a26 0xf6c608872d0002 0x1104167822d05ba) (w 0x9a4472400180d6 0x7f647584108253 0x4a428a85c70932 0xfec060886f040a)))) (q (q (q (w 0x1fe457984e10812 0x160c2b880211206 0x22442bd890d0b12 0x13ac07580010b1a) (w 0x1fc450884e50a4a 0x1a5426c80610d3e 0x241c6578c348183 0x136427580eb0182)) (q (w 0x1ac34f87f11422 0x243401088e50d2a 0x1842c688910af6 0x279467f40c18002) (w 0xf0420a84ab122a 0x17c03f87ed01ba 0x2e0c0b18ce1104e 0x1fbc3f880eb0b72))) (q (q (w 0x1ac34f87f915e6 0x16242c189030d2a 0x82c4aa890707b6 0x224409d857b121a) (w 0x8447280610b1a 0x2472094c0c10002 0xe1c6a786cd0e46 0x43408087ed14a2)) (q (w 0x1a842a0886f0356 0x6ae292813b1166 0x126425587690b95 0x1fb406e83c1082a) (w 0x3384413805f00fe 0x241c4818b8302c6 0x4ec486820b12aa 0x233c613890e845b))))) (q (q (q (q (w 0x105424c85cb0ed2 0x2bcc53d81eb0086 0x448689030ff2 0x271428283dd07be) (w 0x1a54030869f0fde 0x187c3e5404389b2 0xb5c17b86630f3a 0x324424c882701b6)) (q (w 0x313448a80c5100e 0x1fb403f80330072 0x141402180dd01c2 0x63411688e111d6) (w 0x14940d5891704e2 0xf743a081290e5a 0x4ec1058955120e 0x27744e284d909c2))) (q (q (w 0x200c3fc8af30fde 0x1a54035869f0fee 0x22cc01088e51206 0x24342c485830ae2) (w 0x1842c688910af6 0x30d406083db0002 0x235a019c00100d6 0x1fbc4e285010002)) (q (w 0xcc34a869f09b2 0xa741a38cdc8087 0x70c3148b81017e 0x209c1c68cab0da2) (w 0x943e781750266 0x1c6c38a8211004e 0x16a44378d010e82 0x16dc2988527115a)))) (q (q (q (w 0x243c48681d70c1e 0x241c0458d1502c6 0x1c7c1d281450086 0x240c3fc87b90ff6) (w 0x2774618802111ca 0x27142808047024e 0x13ac06f80eb0fde 0x28442728525176a)) (q (w 0x1364030869f0fe2 0xcc07a89170d2a 0x461a800100d6 0x31ac486402580d6) (w 0x239407584e31a2a 0x9e5da81270042 0x10ac51a8499100d 0x22f42878915123a))) (q (q (w 0x2432021c08b1206 0x1cb422c804302ae 0x22c48783fd004e 0x1fe43dc89dd028a) (w 0x11c1fa87f71006 0x102418783db176a 0x271426c850111d6 0x184035869f0fde)) (q (w 0x401088e50d2a 0x1ac61a8033004a 0x4ec45040018002 0x1eb420b805f02c6) (w 0x242c585e908a6 0x2bcc27580eb01f6 0x1fe41fd8a11138a 0x136434f87f10fde))))))) (q (q (q (q (q (q (w 0x16342bd80010d2a 0x960a280610b06 0x249c4cc88d1028d 0x213402a8860804f) (w 0x105c03686d70da6 0x114c38185c910c6 0x2437382050a7a 0x3f467b8c1d039a)) (q (w 0x13ac07b80f101f6 0x28444e28af31006 0x1fbc3fc87f707f6 0x136434f87450fe2) (w 0x418880210d2a 0x160c2c6857b0ae2 0x102428a852500c2 0x814385403389c2))) (q (q (w 0x3dc67b8c1d039a 0xca021c31109c2 0xfe40134025804a 0x15610585628067) (w 0x1a5426c80251959 0x58c03f875e804b 0x1fac66a88990276 0x3ec2f4806b99c2)) (q (w 0x8cc5cd406d81d6 0x1c8205fcb85028e 0x434a84d900da 0x14942c6857b0ae2) (w 0x58a060c061004a 0x31607580fb0bd2 0x227c045813b0e42 0x1a5426c80c112b6)))) (q (q (q (w 0x1842c6857b0002 0x1a5426c8cad004a 0x3061968000804b 0x298c09387590a09) (w 0x21341cd856d1256 0x2442382050182 0x3ac07b8cf7039a 0x1fbc50889c509d6)) (q (w 0x136429e869f0fe2 0x163400083110d2a 0x149401280610b06 0x218436980428013) (w 0x18fc42d404381ee 0x117422980430cc2 0x3dc07d886304e2 0x1fdc508880309d6))) (q (q (w 0x136434f87450fe2 0x15ec2b880010d2a 0x1842c485830b1a 0x51c42640438a4a) (w 0x2402140df90c6 0x9468c8cad004a 0x15ec000869509b2 0x2601080af00c2)) (q (w 0xa52012c6d91511 0x21c43918d4f0e92 0x1b645464043916e 0x2f7c02180e18736) (w 0x24ac28c81ce8087 0x2214094c39b01eb 0x55e5ef88db125a 0x21fa0bac92b0a31))))) (q (q (q (q (w 0x9241198175143e 0x2f7c1cd8b9b039e 0x6ae1c38a5082eb 0x40449387a316fe) (w 0x172c24c8ac71742 0x5d443886dd1386 0x2774196804302ae 0x1a7c3f789c514f6)) (q (w 0x136435586a10a82 0xf6c00080610d2a 0x10e105813b0a4a 0x55e36c86d3125d) (w 0x29d44708d4f02b9 0x133c20a805f02c6 0x55c2e584990976 0x4ec5ef86090e46))) (q (q (w 0x51c496415d8416 0xcc0ae89a911b6 0x93415d86cc82bb 0x231c2f88687008a) (w 0xcc28280270c7e 0x15c43ba815c804f 0x29ec4ee802682bb 0x57434f87ef138a)) (q (w 0x10c138818d0182 0x8434a84d909c2 0xf6c2bd80010622 0x116439987250a4a) (w 0xf3c03085890b06 0x247a013c5710012 0x1e1c5298043865a 0x2854035810d0202)))) (q (q (q (w 0x4ec4aa85250a82 0x30405f415d8416 0x4ec013815d15ba 0x15ec2b880010416) (w 0x2282013c0610b1a 0x329c45040bf8f5a 0x49c27f8025114e 0x13641968893017e)) (q (w 0x27142c6888d0002 0x1a7c3f789dd14f6 0x2a420aec69500c2 0x25540768b9701c6) (w 0x57444c8a2900d6 0x15c42a085e910ce 0x184292858d0af6 0x49c4e280be80d7))) (q (q (w 0x1b5c34f8c2d0fde 0x1364060889313f6 0x22a42bd888d0d2a 0x576030858d00d6) (w 0x28a4625832d1125 0x9c03588a902ba 0x15ec2b880010a4a 0x247a013c0610b1a)) (q (w 0x1b8c53d80f30496 0x1fc43f780eb0fce 0xc4c1a783570696 0x2eb434f872d068e) (w 0x18434a84d90d42 0x1e92035c3cf0002 0x82c23285cb0da6 0x5dc6a781ce82bb)))))) (q (q (q (q (q (w 0x5742ad87a50e46 0x82c670813b07b6 0x8c462688de82bb 0x1efa0aec3db02ba) (w 0x5744d488db02b6 0x1e720adc20b19c2 0x22143918c4d04ca 0xf6c0ad886b110e)) (q (w 0x309c647415b80fe 0x12640ad88cf0956 0xf0402f8505082a 0xc4e28a7b15e6) (w 0x3ac07880fb018a 0x1a7c39687ef0ff2 0x4030869509b2 0xf7c09d8145079e))) (q (q (w 0x15c41ee843907ba 0x1ac1e7858d0af6 0x9c105813b12aa 0x1842c185890012) (w 0x3ec0de806c82b7 0x1ac0ad8add0e5a 0x4105813b12aa 0x160c2c6857b0ae2)) (q (w 0x9c00480610b12 0x226446788a680d7 0x224c37187eb004a 0x3ac07880fd0fce) (w 0x17a443387f10fde 0x1a7c3968313069e 0x13643508bad06b2 0x223400080610d2a)))) (q (q (q (w 0x49c58480be80db 0x172c36988a6817f 0x105440f84990956 0xf0423e805f010a) (w 0x3c407d80c515e6 0x1a5434f872d0ff2 0x2fc45483cf0002 0x3ec2f487eb1132)) (q (w 0x1ac036872d01d6 0x434a84d9004e 0x160c2c6857b0ae2 0x9e00483cf00c2) (w 0x338c68f8a531a41 0x28443f985e910fa 0x1364270869f0fe2 0x227c09d80010d2a))) (q (q (w 0x1842bd858d004e 0x1fc4f3812480d7 0x27f455989fb0736 0x10240608511124a) (w 0x15c4000831109c2 0x15ec2c6889f0276 0xf82036c18d00c2 0x73c07287e9003e)) (q (w 0x1d9419689250736 0x338c47083cf0e62 0x13840c6889f0276 0x348205fc0010622) (w 0x9c403680bf0412 0x160c2b8800108b2 0x163444f83cf0b12 0x338a036c0610af6))))) (q (q (q (q (w 0x1cb407580fb0bd2 0x227c09d806b00da 0x15ec00084e1004e 0x9e00480610b1a) (w 0xf3c1e0830d0185 0xe6c5ef80f480d7 0x211c420884d040a 0xcb428281270cd6)) (q (w 0x160c2b883df00d6 0x1fcc4e286a10dc6 0x1a541e784d91422 0x2fe19887d480db) (w 0x50409f83e1003e 0x1a8437187310eca 0x1b41e785830b12 0x1a5434f87f10fde))) (q (q (w 0x2132036c0610002 0x2f7c42388410252 0x1fcc2b8806d0662 0x1fc419684d91422) (w 0x2401386950d3e 0x814438406d8002 0x28443f9806d041e 0x1a7c3f8832d09b2)) (q (w 0x210a036c6950002 0x9c2c6806d0662 0x15ec68c800100c2 0x1b60308001004e) (w 0x1f9c430824b1009 0xd2c07e8205004a 0x210c420884d0626 0x305c54e884710b2)))) (q (q (q (w 0xcc45d6872d0e02 0x16342bd831100da 0x241e785890b06 0x1b8c4e486ab004e) (w 0x1fcc3f78a7b0d42 0x18434f87f11422 0x2626c80010d2a 0x2036c84701bd)) (q (w 0x1b442140c38662 0x15ec06080c310b2 0x2401380610b1a 0x3fa004c021015e) (w 0x139407880fd0dd2 0x5ec074402789d6 0x25543c388770202 0x298c6ae8233052a))) (q (q (w 0x1b635a8a510656 0x86449586d9133d 0x2164420886114c6 0x7c16d806d108e) (w 0xa5c095812f0de6 0xcb439b839316c6 0x1d9c3ab81af0802 0x1ccc3a0843900d6)) (q (w 0x138429580ff0a66 0x1a843718127070e 0xf6c15f83f50fe6 0x2774637847b004e) (w 0x28444e28501008e 0x9e26c86950e8a 0x25c407880fd1935 0x9c5d684e9153a))))))))) (q (q (q (q (q (q (q (q (w 0x14046378047057e 0x28444e489c513ba 0x1d145da87f10fde 0x13643508b7d0d3e) (w 0x2400080610d2a 0x249c19e8998804f 0x247a035c23310fe 0xa5c03583f900da)) (q (w 0xe1c1c8832b0e6a 0x18fc489406d8b36 0x105c2008d5f123e 0x2144227845307e6) (w 0x17c03f806d0da2 0xa2c1968d4302c6 0x1bcc422876b0f4e 0x2c3c37386e50dd2))) (q (q (w 0x3f41fa80471a2a 0x140407580f101f6 0x27144ee8af309d6 0x1fbc3fc81271422) (w 0x138434f8bb50fe2 0x4030869509b2 0x51400280270012 0x271c280406d8b36)) (q (w 0x87c61640c387f2 0x2e144608c2c818b 0x37e2cd89551abe 0x3d648f88bd1259) (w 0x258407fcd1b10f9 0x11c6718a2d0de6 0x3ac07880fb01fa 0x27743dc84eb0a02)))) (q (q (q (w 0x1fe40938a11138a 0x1a7c5da87f10fde 0x18434a84d909c2 0x51400280090002) (w 0xcb4426406d80da 0x218c423833d0253 0x284427580f719ee 0x1a5426c869f0fe2)) (q (w 0x1b401380010622 0x211c19e884c82b7 0xc4407b8cf710c6 0x28b4379896082bb) (w 0x3dc07880fd008e 0x27743dc84eb0a02 0x1fbc3fc8a11138a 0x1a7c3a28bb50fe2))) (q (q (w 0x4030869509b2 0x56c68c41758012 0x1b6000806d02ea 0x2ac03586a71685) (w 0x224a055c59b079e 0x1b5c06240338066 0x2ac5aa812f0066 0xf7c1fc899911a2)) (q (w 0xce0238127079e 0x357c06f86d71709 0x22c04940c58b36 0x31410f891f144a) (w 0x14041fa832d0066 0x49c50889c513ba 0x1a7c5da87f10fde 0x184010869509b2))))) (q (q (q (q (w 0xf6c01380090002 0x2212019c59b00da 0x24b2049ca71067a 0x65206fc91f1716) (w 0x2d5461681bb025e 0x1b5c05588d10a5a 0x33f41fc8999124e 0x166c22c83cf07be)) (q (w 0x13642808047024e 0x8bc16386348157 0x16541498c0d06d6 0x183444988bf0b26) (w 0x247c09581571a7a 0x22dc426892d10e2 0x55c544415b925e 0x237c4d4812b1a7a))) (q (q (w 0x21aa0abc863110e 0x4ac42041759472 0x5d4049833d088e 0x166c0ad81570dae) (w 0x1aa414b84ec8127 0x1b3c42882950c8e 0xe1c1ca83990da2 0x1ac493832b11a2)) (q (w 0x184270809306c2 0x166c22c83cf0a4a 0x14044ee8bb5024e 0x1a5434f87ef138a) (w 0x183467a406b89b2 0x218442986d70602 0x2e6c686409390c6 0x24a0abc0150466)))) (q (q (q (w 0x1d72049cb730662 0xebc5b084390576 0x249c0958ca507fa 0x11641e78061109a) (w 0x277453d8bb500da 0x1a7c3f789c50a02 0x56e00484d90d2a 0x1d5c1c9812b10b5)) (q (w 0xadc14c86a90506 0x1f8433286cb0da2 0x1d1c68e847308f6 0x2ac035852d0126) (w 0x200c28080470182 0x28444e28a7b13ba 0x1fc43f787f7024e 0x1a5426c869f176a))) (q (q (w 0x9c004800100c2 0xcc0368459079e 0x5ac03a87c28067 0x28b431180dd173e) (w 0xf040978127028a 0x249c4c385270a6a 0xf7c1fc85110182 0x1b41e784e10812)) (q (w 0x271428080470066 0x136434a869f0fde 0x29c2035c009176a 0x26644cb887f0426) (w 0x2a9a049c8d1124e 0x25944b188770daa 0xe7c4ca40ab923e 0x224c52888d9190a)))))) (q (q (q (q (q (w 0x43408081e70892 0x130c6718829181a 0x10b40eb84cd096e 0x21c45ca860d0b52) (w 0xfd41ed8925125a 0x1e92060c08b1502 0x29c401c88870202 0x12642d481d719c6)) (q (w 0x183413e8c85085a 0x2e0206ec08b0602 0x21143688295052e 0x229c1c383950732) (w 0x4043df8a5314a2 0x22141098ce3021a 0x22c540827101ba 0x1ad4538898c81bb))) (q (q (w 0x30406e8527131e 0xff4055808b1502 0xf3c1ed84e10126 0x2902049c3f508b2) (w 0x22c13d824f134e 0x1bc44ad83010c1a 0x23344c78925131a 0x149426c809315c6)) (q (w 0x6ac3e14093824e 0x11ec08681010da2 0x149c1098d1d19c6 0x1384493898710fe) (w 0x30457189868183 0x1ac19680930e8e 0x27743dc8501008e 0x49c50889c514f6)))) (q (q (q (w 0x2ed43f887ef0ff2 0x18434a84d90d3e 0xf3c01380090002 0x1ae019806d08b2) (w 0x261c29381bb10b5 0x13642808cfd07f2 0x24e22c83cf07be 0x30618086d50789)) (q (w 0x298c3a389a7131a 0x4ac44f839b130e 0x2164466898f124a 0x12642d440dd824e) (w 0x2104383886082eb 0x2dcc292833110c6 0x29ec4dc80dd0a6a 0x271401389dd065a))) (q (q (w 0x1a54030869f0fde 0x4004806b0066 0xf0c4d386da82ef 0xe1c16b8a630792) (w 0x16a4368866503ae 0x3474468847308f6 0x5dc32b815b0e8e 0x9c19680dd0a4e)) (q (w 0x277453d8459079e 0x1fdc40187f90f72 0x13642808047024e 0x1fbc4e280931372) (w 0x1ac34a80010d3e 0x184004806d0066 0x1ae393877a8067 0x214434581b90eed))))) (q (q (q (q (w 0xf7467e88a503d6 0xc4ee80f109ca 0x13a44e28501008e 0x312036c4d90d2a) (w 0x1b443b8215065a 0x345428080470b16 0x2ed43f78127138a 0x9c00480610d3e)) (q (w 0x3ec0758331000a 0x136434a8ba709d2 0x338a049c0010066 0x49c07580fb01fe) (w 0x13845da872d18d6 0x12dc32a40c58002 0x2404980c481bb 0xcb40ae40938066))) (q (q (w 0x30fc3a384b0818b 0x168c0f3847308a2 0x1b406288590b4a 0xc2c5876f0f12) (w 0x1ee42728501008e 0x28444e28a7b13ba 0x1fc43f787f9024e 0x1a5434f8bb50e5a)) (q (w 0x14013800900c2 0x136400080330662 0x269c15240018126 0x8400080ae8007) (w 0x2622984108003 0x1fbc53d88c71325 0x1a5430b86150d3e 0xd1c21040278002)))) (q (q (q (w 0x186430986af0067 0xcd449440619222 0x217403089a1028e 0x16344c488a3197e) (w 0x27244ee86cb0af6 0x1a5434f87f10fde 0x23dc30a861911aa 0x4013895f0042)) (q (w 0x2692030c001134a 0x1b665f88a30b1a 0x2172049c57b1349 0x24c4c4806d0662) (w 0x257c030802111ee 0x2692010c001004e 0x277430a80210d96 0x1a5430c869f0fde))) (q (q (w 0xba449540018002 0x84c010c6a512fe 0x15041ac8b92804f 0x82c0b340618fe6) (w 0x2b94209406d8276 0x177c237803e8127 0x3fe3db8664818b 0xafc0adc29b1699)) (q (w 0x16dc29a8c6682bb 0x32cc18e417789b2 0x4f409141ab846e 0x2d02091c0e30016) (w 0x33820d7c31f13b2 0x22468841bb83fe 0x7360fd8cd8837b 0x7ae176825104f5))))))) (q (q (q (q (q (q (w 0x19ea116c4cf0b9d 0x18fc5c6422f8ca2 0x18bc30485dc846f 0x336c32188388497) (w 0x9f416089a284a3 0x22c305826184f2 0x85c1e14269847a 0xa2e03a87ae84e3)) (q (w 0xa4e03f80750f49 0x98611e8a7504c1 0x107a14ec1e30f29 0x4d43f642a58c42) (w 0xa762be829c826b 0xade43783771201 0x22da15dc2190041 0x8f412542c7928e))) (q (q (w 0x152c2ab8062859f 0xb7609c8b0685b7 0x10bc2198485080d 0x8fc1f685de861b) (w 0xfb42f0430f8c16 0x15f45c34313847e 0x4fc0a087a4867b 0x15b40e481ac8693)) (q (w 0xd861a38be48393 0x1a84669865b0f1d 0x1ecc2d1853309b2 0x13a43c58a1113ba) (w 0x109a1cfc53309b2 0x1f1c1fc89af0d0e 0xe7e2bd839e8747 0x132c45e84671715)))) (q (q (q (w 0xf3e1048d488783 0xf5609b813d0f0d 0xf7e109892b0795 0xf86118823304e9) (w 0xfee1ff83fd19d5 0x1e7411c82f704e5 0xedc6424401810a 0xbac14a440b94a2)) (q (w 0xbfc58942eb85ee 0x8242c2854685ef 0x31e0cb80c6883f 0x1eba0cbc60b0625) (w 0x7ec57b44278272 0x10ae25682e301fe 0x22221d1c63f0745 0x1edc2d4444181f6))) (q (q (w 0x92c46d44478cc2 0xb444d3444f8462 0x12641e583c90cfa 0x114663485a303ae) (w 0x80c3d4853f078d 0x140c093874688a7 0x11764e28a7b13ba 0x28020b8c4a902e1)) (q (w 0x8344a683c906ca 0x2034368420d8736 0x119e044822688cb 0x3472237c2091941) (w 0x128c0cd865d146a 0x27144ee87b30b46 0x26fc3c58a11008e 0x136407d8ae31662))))) (q (q (q (q (w 0x66e29a857b0d3a 0x11f61f682450bc1 0x2ba251c84714e1 0x190c13d44e3865e) (w 0x1e6c4c344eb94ea 0x2544013821f10fe 0x138c20f88a10b1a 0x13fe42d84d911a2)) (q (w 0x144e460808b14e9 0x239227fc4ff1335 0x211a28ac9150c02 0x1f8c4cb45198a26) (w 0x9a447a45278c02 0x257448783710a4e 0x13fc000885b11a2 0x118c24484d289ff))) (q (q (w 0x19fc33b821f0436 0xc043178a410796 0x22c42f98a3310b6 0x55419545278812) (w 0xb3416884eb0792 0xc044d3862f0cee 0xd94519885b11a2 0x13fc20488b10a4e)) (q (w 0x265a0aac0010be6 0x427fc8f50c02 0x338a293c1550daa 0x291a296c101026e) (w 0x20dc4e284ad03ce 0x4ec17f89b91142 0x8fc0c3827d024e 0x84c205852d0f86)))) (q (q (q (w 0x754487819b10fe 0x261c4cd808b0af6 0x138442d895d132e 0x149c2f98519000a) (w 0x55436b86d50002 0x40aa86d51466 0x18e42e041559326 0x27741d7419b878e)) (q (w 0x1f8c43043af94f6 0x22143cd898c8a4f 0x24544a88027043e 0x258c45382690b1a) (w 0x14c620f84d90fc6 0x146429887e31355 0x42f98527168a 0x5fc18981248a4f))) (q (q (w 0x190c17a83730ab2 0x824079813b1586 0x339a189c2690116 0x6fc23888ad014a) (w 0x1ec42bb85a518fa 0x79c008871f1422 0x5f43cf8797138a 0x6b44dc883b02de)) (q (w 0x18dc09380990c86 0x43401f827d0d72 0xfb411f830f030e 0x84c29687bf003e) (w 0xc4c453879b110a 0x9a42bd89150816 0x218446d898d0116 0x30cc4ce896311f6)))))) (q (q (q (q (q (w 0x17d429386d50dae 0x434a85f30bfa 0x1435584d909c2 0x4ec4d9403f82aa) (w 0x93c27540a58412 0x297a0dfc08b02fb 0x19fc0eb88590932 0x190c31784a30ea6)) (q (w 0x214c42488611082 0xc4e00085f3108e 0x11c627582cd0ced 0x22c4d384a38c5e) (w 0x221443580ab0c86 0xddc1b286ab10da 0x2b8c50984508157 0x1a5426c857b0a6a))) (q (q (w 0x114607d80010be6 0x149e4768cf511e5 0x256a251c08b0945 0x114429384a315ea) (w 0x114600085f314ba 0x6fe4b181bf11f5 0x17cc1b289a708a2 0x144c45744518002)) (q (w 0xc4c05584510a4f 0x17cc01f837706ca 0x55400085f50bfa 0x67c04b80948157) (w 0x23fc2518966812b 0x42fe85f314ba 0x17cc1b289a7037e 0x149c00085f50bfa)))) (q (q (q (w 0x17cc01f80ab10ca 0x25e0aa80010bfa 0x22c4d3864308e1 0x22cc472891513ca) (w 0x1aac04b89071096 0x17cc01f837106ca 0x55400085f50bfa 0x22c0be89a6812f)) (q (w 0x258c47d886111b6 0x17f42fa80970daa 0xfc1b280010be6 0x17ec000403f82aa) (w 0xfe0aa803f012f 0x1712055c49b0b81 0x1c5c4dc41558996 0x1f8c48a417d80be))) (q (q (w 0x13404741bf8662 0x4400b87868627 0x2ac1e244518036 0x23ea238cb450602) (w 0xcdc0df84710842 0xf8618083e0837f 0x17cc0df88af11b6 0x243a0dfc3370002)) (q (w 0x42fa84718662 0x126c21084fe8937 0x6fc00085f50cae 0x12ec32a8676837f) (w 0x128e19888b28937 0xfa293c33711fd 0x14d463441bf837e 0x75c093817c8a5b))))) (q (q (q (q (w 0xb345388a6304f6 0x17cc317867705a2 0x227a0becaf90002 0x334047815504b6) (w 0x298c13d8cf9009a 0x19fc2e0824f14e2 0x5f42c6857b0c5e 0x23e00085f3028a)) (q (w 0x33648a85f5121d 0x5f600081558662 0x269c0578643011e 0xdc41bb836506ea) (w 0x23e1b883370946 0x6fc04783711ac5 0x5f401f408f807e 0x1d420bec08f0daa))) (q (q (w 0xfc0be83370842 0xdc404786d50002 0x1f8c496403f82fa 0x17d4493408f807e) (w 0xfc000808f02fb 0x6fe2fd8926811f 0xdac176824f086d 0x132c543867484b7)) (q (w 0xdae32b891f01ea 0x20a424c83030cfd 0x31a43d981f10b46 0x15ec57185351422) (w 0xe0407d836b124a 0x1364317825b10e2 0x24042f98695116e 0x239c426808b011e)))) (q (q (q (w 0xfc48f80010df6 0x5f60be892c811f 0xcc401f8001011e 0x6fc498803f1202) (w 0x239a047c03f0002 0x17cc31786fb06fe 0x23e047803f0002 0x239c45b82691099)) (q (w 0x4047817c84d3 0xcbc480408f807e 0x54c1eb436b807e 0x298c5288893052a) (w 0x17943688387036e 0x1ecc56889b90b4a 0x1e2c50889c513ba 0x22dc26c83db09ca))) (q (q (w 0x203c2bd86950002 0xbe400085f30bb6 0x17cc04586c30a4a 0x195c61986f10002) (w 0x247c18786ab011e 0xdac49388e70c5e 0xab46024153807e 0xc0c26680db085a)) (q (w 0xfd40eb81f11052 0x3ec29a8b3118d2 0x22c0a9825b10e2 0x247c1878331109a) (w 0x17cc34a88b709b2 0x15ec31789010002 0x23c32b8c330de2 0xfc1b588e70d56)))))))) (q (q (q (q (w 0x5f401f8001037e 0x20a9c03f0002 0x14b2156c03f0df6 0xdf419380eb161a) (w 0x8f4134831d10ea 0x54c34a84d9123e 0x15ec01f82ad11ce 0x23c32b8c330de2)) (q (w 0xfc00081bf0d56 0xfe01f800102fa 0x23e16682c10ced 0x54e63486811405) (w 0x58a0dfc94502d5 0xdc60242698422 0xb063498700855b 0x2d6217cc5f50e5d))) (q (q (w 0x14516436b8d26 0xe060028d0086ff 0x92296c69b0f31 0x1a6c63f40258432) (w 0xf0628783c08a63 0x24e229fc6990ded 0x4c05a455797da 0x18634d8060816b)) (q (w 0xa922a3c2090a8d 0xf441fd42a58c26 0x158e2fb87c687f7 0x15622b6c6970d3d) (w 0x33bc0d745598406 0xe8e2fb83a2835f 0x7120e4c2030391 0x145c2ab41c583b2)))) (q (w 0xdf61be8c508a2f 0x2d22b7c3710b21 0x82420640b5888a 0x3ce10480f2881b) (w 0x10a214ec12b0539 0x1364634457787ea 0x12dc328867c8b0b 0xb17)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,42540427909024748703827352296633925776),(2,548888),(3,8301741982433502462088),(4,99135754550044025355288644),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,9445602253386978427037),(18,1085491218207752349),(19,9445602253386978402457),(21,67),(25,12148088893),(30,1062977067489263784),(31,139094060081216),(33,109964048269365),(37,58337607564905675761115289),(42,76472859994746112286384281),(43,1843368),(46,59847953106111429574983815),(48,37783433354946641343717405),(49,981897982156111924),(53,10884056434532395089986),(54,1013428674085724308),(71,9445818463007429484711),(73,99140477236297311950782472),(74,3166850113202627106908418604445470220431294481),(75,56630687998025),(78,39881383643390443131807643919503704200),(82,1153027619224281241),(85,9334921801040624165026),(87,1376296),(90,67103020661321796974485639),(91,1843241),(95,684627416702812213),(96,9335137974922853712041),(97,257522661479593917990119702536),(98,623994323909180582197724250245),(99,708130115659372115451963482134),(100,9445818460806795862192),(101,5903665252851260727429),(102,131953475788852),(110,1085498915863208110),(111,557132262127893157295816245312),(112,8892344059558377029791),(118,1013420427815624839),(121,7121289982101236686996),(122,557132866590802964610403598400),(127,13023910283276955811888),(140,6235720160275651002503),(145,954848893044170887),(148,105563317248024),(154,54407528636407517608443956),(161,86871620378757),(163,9335065917327406284959),(165,58492684702407144246499531251719020567),(168,117111478493331),(169,2576138395792324455420294068437012),(170,131953475788825),(171,106113812054046),(173,269902967459890680502558244892),(174,2251617368972795316747496375877660),(176,851250156950847580),(184,99135754568056224505733137),(186,1585381974309847072),(187,314471832406315624271284772884),(190,131954281095232),(194,1139534413736198289),(195,6235720159176139391109),(196,7969952794534355320979),(201,4612122917624860639254),(202,869283245211238424),(203,13490266245),(204,869294245563089044),(205,9445872482560505036960),(209,38388006850642804537008153),(211,66800826099900788803485832),(213,815246651652620424),(215,7084410011350776119444),(221,6235715655576512004231),(222,1085478022457639057),(223,65288635807716573019406388),(224,981901280825409620),(226,389300641935232441916208542080267184160785),(228,4462608014484280901109552730267796),(230,12986944727637813633041),(234,7416460411876467294344),(245,8892375574860163776647),(254,6653125580418961248447455465865268),(262,9445872482558760181905),(275,62870599741582824055120008),(276,9445746396616225054880),(277,7969754636150751002757),(278,77380144799410672119316625),(279,77380144848943670346776751),(283,108203546882508916916019270),(288,309521886338902317915691253780),(291,810742502202318980),(293,139104395534500),(294,1324083581899038726),(296,76472859994752709825937561),(299,1085464278562291876),(301,76473450272542072482537608),(303,115465033918169381509677135),(304,1139538261221646472),(308,5792966772361092276360),(309,107764019175591),(311,5866749245605119295512),(312,7121298999746992775313),(319,1139531116745236676),(320,4706034071859284608583636526178440),(321,1769972931565568044),(324,105565935476894),(325,6235688627930359955582),(327,7969952812676565639318),(329,9297920205609078169724),(330,102266259734690),(334,3579082729299630088217),(335,120960776315013),(337,7121298999746992791705),(338,309519165997544756919495245870),(339,12148121748),(342,108313439338637),(347,9334903780586948034588),(348,2271892347914856037619194541916176),(349,9445746381769663594653),(352,1711437685778645084),(355,99516742074432),(356,77379812613877415105822880),(359,139104395632809),(365,9335065932723052249140),(366,9297875169613139968124),(371,68629144009654251201440942259461283910),(373,837766848812695697),(379,7121289982101303845009),(380,13577375657532561612848),(381,4686036001307006525513),(387,38388006850641155605127190),(388,8892402629995650220201),(390,8560262138234817020038),(391,129755862343813),(393,7379382259649973657732),(402,108202919607636519171989542),(403,1139514621720789020),(414,12986944727638753157151),(420,1134994527406293116),(430,15237582624165011775561),(431,77380587521266241387331744),(432,869291495843684413),(435,851279847053607069),(437,206716575555657),(441,477901681024119832446497931414),(444,7084401004151520624668),(446,139102516584605),(447,1106912743459221716996),(448,15717068780757343856017412),(449,124828970383539561921396788),(459,869299742987010207),(462,4706043976286440924873786215661721),(463,314474553190503132176749076500),(465,38387564200847579160395849),(467,38388006895679902000398401),(471,124826276857169123925016614),(476,7969754636151019479173),(479,124825649627337670324174870),(480,77380144799400223604736153),(486,815235655193903188),(487,1153027619291390105),(490,900804048248143944),(491,887298196832829572),(492,896305396087570564),(495,77378373691277921869865113),(496,1085495066498506915),(497,1459212463857246212),(498,1139527817472057497),(505,954875284611965060),(509,262474421489161483201370275844),(512,6235747183523085361297),(514,13826064583),(515,13826056326),(517,9482671395114474217607),(518,999905231423922329),(527,77380587377125211902304409),(528,12617949353),(531,5866753749205551972478),(533,34156213156237184156049425),(536,111230030337156604477898832),(538,869276100399693876),(539,1085464278562291848),(540,15053020595190753755202),(542,923326993851793540),(544,702630816807034901),(545,932334193106534532),(547,279807698323500492044639010848),(548,986377388634980484),(549,1376281),(550,119860593524899),(551,139099563647088),(552,981897982156275784),(553,77378373745318368619258013),(558,1022576860013929463193736503378),(559,12147990661),(562,1535797299304448062),(563,62871558999301202585575569),(564,15570935972),(567,1153027620096696473),(568,12080431129),(572,5608476799326570840088),(574,127556839186565),(576,70125667467947571225632921),(577,58337681405932862709162129),(582,14966907014),(587,14093884496544566591535),(589,633898146602654643769671286958),(590,123314603042287727034376258),(593,12080930841),(599,11140587543),(601,117108659953811),(607,72845418376549428609794188),(625,1376309),(627,1531274456545656852),(629,8560158547195238596744),(630,1842030525603495980),(639,131952670482534),(649,1044928033222500424),(650,1080962877890568244),(651,5131999333136433150153901657497664),(652,1044928033221836824),(653,126941712488478997090025498),(659,11275321369),(662,14020088513050473570349),(664,14020088513050138124341),(671,15385147560759206117436),(675,77378373745318368619258009),(683,9334867745748991246400),(684,477901681024119832446497955995),(689,38387896287281850478157897),(691,8892235973167319941255),(692,1135030266232471708),(694,25233784885),(695,9335065917328211648672),(699,8560262142083443753031),(706,287231409033736143391657558036),(709,77380144830928721678827695),(723,14056855885013754445856),(726,314474553190377023139033096212),(727,76169742915970285777748092),(728,1139534415749677217),(729,130870499888153826834022420),(730,2109625643747786017824911181217800),(731,106390158035979087915786269),(733,12987016787982039638033),(734,29319845718422569682706454),(735,38388006850642804872568861),(736,106115691282594),(737,61149051897978828111922237476950573104),(744,104464746012807),(745,1153060608465928389),(747,9482707447554684715196),(769,869294243817963548),(782,7084108205846123741208),(785,869283249036443676),(789,1639371844329504812),(797,1135039063399170220),(801,869296994543542434),(806,13503521126143398363182),(807,13503584177088541343790),(809,16108085454),(810,16040706222),(815,123709823819977),(819,1044928033423687813),(825,8301994206003068993669),(866,8301994210403799998597),(867,1134991228871409788),(868,7969808679346279424133),(884,1787965337157812228),(885,11400650838089163833364),(886,1751958533056086060),(887,5192893613643810465444967877189801),(888,1157564208629153856),(889,1842008532686258180),(890,13245509912287100198982),(892,314471832406338143370275766292),(893,105560163221545),(894,1013430876733087897),(895,8892344059559182352544),(898,8818588621107931717828),(900,1157564200911634496),(902,14295670917),(904,8264880003536931782708),(905,9297974257601169399932),(906,3350807),(908,3547417),(910,3547421),(911,3547423),(913,132504305901737),(915,3252519),(917,3350823),(921,14499618272979467206722),(922,1783483730447679532),(924,115465033918152339079348286),(925,14794766178158820032578),(927,314470925933311835585707712529),(928,14942340130748496445506),(929,1085491219550249096),(934,990909029500231833),(935,3252537),(938,118761551700173),(944,3547457),(945,3252549),(950,15053034108739421585474),(953,1540298698834763798),(956,126035128804232467466305562),(957,14610298737421724516418),(958,2990417),(959,1153060609002791125),(960,14020097521897922011165),(961,756685010740740136),(962,2271892346101135253292025345753104),(963,900800198816596040),(968,314474552673922235021151223861),(969,1013398437112299536),(970,29319919527919614859411478),(973,29319919496391666742583325),(974,774710406245769369),(976,954843394345042004),(977,864771401797632064),(978,1134987379439861884),(980,9445602257235269116061),(982,12618036865013211799574),(983,80273342496894),(988,3514721),(989,103366240968837),(991,1080944183911415920),(992,80273342496854),(993,80273342496870),(994,14093884498192089227295),(996,124825428261900238379884582),(1001,3006791),(1002,684627416702812184),(1004,15053047628335000698926),(1006,3088753),(1007,1139492078041432116),(1009,140754468872380),(1010,4219246329085289787507094672441476),(1012,1008886589873487968),(1013,8301940149613870915732),(1014,810728206269186100),(1017,12544348966810663952413),(1018,11275149385),(1022,657604719426961424),(1023,4280108547545120710678),(1025,3481969),(1031,864775251229179968),(1034,1135039063063625924),(1035,1139534415280120004),(1040,22885146728),(1041,563007134200651836),(1042,8117540287063193264261),(1045,38388006945224996063715360),(1046,972888031169290375),(1058,1720444882952609823),(1063,4612154446121257369632),(1076,1376321),(1081,886453928013460644046087454726),(1082,12148088980),(1093,38388006895683748747452445),(1098,38388006954232195318456352),(1099,62871559003799854343397511),(1112,13423149161),(1114,117110136447123),(1116,309520072249205632218578780192),(1117,711647912471830561),(1118,8892344063958369771673),(1121,8892344063958369992857),(1123,108202919607636519910301769),(1125,933473288400235097203642277958),(1129,12617996332616565071891),(1132,1044928033289609351),(1134,4280113052794351124512),(1136,954862087519248519),(1140,869298644079460514),(1141,900818887359651892),(1148,1139534415548391612),(1154,983027757818548728225922727940),(1165,1044931881915711623),(1166,1080962875139153972),(1173,869298643609600157),(1178,574469467638996422422275620996),(1182,810733703222796349),(1184,7969898756287098986646),(1186,810732055700734004),(1188,4280153591237036081169),(1189,981897982155882520),(1190,9445602263832338890897),(1191,35062686128491323942240273),(1192,9445872482559229968544),(1208,1720444882952626235),(1215,9445602257235269124253),(1221,9445818439364506828960),(1231,9445818439364976591008),(1235,1139516821281816738),(1239,12618036868861838114889),(1240,12618036870511105556559),(1241,1153027619224289430),(1242,99517413433477),(1243,1720444885033271358),(1244,1540282755446382614),(1245,940937193163764747767149928516),(1246,1720444882952806462),(1248,12618009843414641926169),(1250,3383639),(1252,3416445),(1253,104464947339399),(1254,309521886338974382107604516896),(1255,58337681405923517195878537),(1256,14093884496544566927422),(1257,140754468872412),(1258,544759509646406076895413289100),(1259,8302039248048467902494),(1260,1139514621721690274),(1261,10066845735),(1262,3383679),(1263,3137917),(1264,314474553190408551085338230815),(1265,689133764974657566),(1269,7969862721992052097160),(1270,106114617516182),(1271,8006697660041149349940),(1272,3137913),(1273,103366241099924),(1274,314474553079809160784370073648),(1275,1013429776953188487),(1276,2271904730338006202848682145497134),(1277,869283249036984350),(1278,65287639638491247896166430),(1279,37782510954692559136620573),(1280,869296994543485073),(1281,38387896273767753061204000),(1282,38387564200849228427763744),(1283,3468379745758919294996),(1284,977365238222061640),(1286,977365238222078024),(1287,67103094659984316997820566),(1288,3416405),(1291,139104396050628),(1292,8006751703236677795904),(1293,129755862565033),(1294,29319919527919614859722784),(1296,4686036001856762118173),(1297,9445818439365111021737),(1298,8006751703237483102272),(1299,69275071619143),(1301,1008899235196436532),(1303,57429843203460139597349006),(1304,689132662241525788),(1305,16106987593),(1306,1720444884026613847),(1308,1153060607593291933),(1309,7379386762146062336052),(1310,12147957893),(1311,104464276201511),(1313,689132665060360244),(1314,8855126288044705611828),(1316,262470492037476332793191841836),(1317,117110606307475),(1318,25703645288),(1319,1153060607593291957),(1320,104464947290247),(1321,106114214781063),(1322,5903665252851260743816),(1323,7305671843998910709895),(1324,9445602259984048185489),(1325,65287861030954679275782280),(1326,1085473625552068770),(1329,104465350074518),(1330,3514709),(1331,9297843613625530097688),(1332,6641553030194527731764),(1333,725163659089330240),(1334,8892375584755768656008),(1335,725165861937872960),(1336,1139543209829220512),(1337,725163654659670032),(1339,3449209),(1340,35063018169885750225788957),(1341,3383655),(1342,1720444883154198590),(1343,206715971493961),(1345,9445746394416664543325),(1346,38387564200847578690469936),(1348,9445818439363231744157),(1349,8560158544446727987336),(1350,9445818439365110866080),(1352,711649014467035166),(1353,972894627433619589),(1354,8892235973167320187016),(1355,84122774044798),(1356,9445872482559699689625),(1357,10603995231),(1359,118761551634580),(1360,7969898751338826875025),(1361,127557376254148),(1362,120960776315085),(1364,12986944727638283100177),(1365,7969714102104837128325),(1366,123160269275291),(1367,127557644656804),(1368,5213094309532466471032427897823368),(1370,720663361822556296),(1371,1724930340168548422),(1372,117110136447129),(1373,257520848017045989606123896840),(1374,4280113052794485342240),(1375,99136086640987943144570948),(1376,262470492258846274375257702404),(1378,76171182140357687318487176),(1380,117111142907997),(1381,711654512695975969),(1382,309521886338924840862301519904),(1383,309521886338924839761984585760),(1384,12618144956902162448454),(1385,8560081976655388745861),(1386,63477898215838766420811390550945636414),(1387,12617949357),(1388,38387896215219308503482400),(1389,12986944728738130296861),(1393,12544222866021097578525),(1395,14020097521899197399100),(1396,309520072655047512638869700640),(1397,1080973868241920017),(1398,115465033918161135172050969),(1399,38386973855493775927328800),(1400,114852565098911132782436397),(1401,3514697),(1403,12987016787982039646225),(1405,3121493),(1406,1139534415280119956),(1407,8892402627796626964589),(1408,114852565098911131373248581),(1409,14020097521899197530172),(1410,277331515939624790701357154348),(1413,7969898756286629200020),(1414,864776896871931929),(1416,1135013221788254238),(1417,869298093987987615),(1418,102762974748764479068282900),(1420,7121298999746992791697),(1421,12618144956902162473030),(1422,127557644353669),(1423,66497856775239681491239059),(1424,29319919505397767626555414),(1425,120960574455941),(1426,981897982155816976),(1427,120960776315081),(1428,92365487071272),(1429,716158662482231443),(1430,959354142341644435),(1431,4686035998005518393373),(1433,72845455238512379174199438),(1435,2535603292888472296343974051045405),(1436,37783433305411991298629661),(1437,7084252354570109820981),(1438,972865491113812104),(1439,869283249037230108),(1443,14093884496542821785631),(1444,12581242475301330190396),(1445,4280153585191131619360),(1447,927845987111796879),(1448,13208364209916567248966),(1451,117110606307481),(1453,38388006841633956014825492),(1454,12617949317),(1455,8301940144115842990225),(1456,14093884496544566927454),(1457,14093884498193834369118),(1459,972894630655205529),(1460,12544348967910376710164),(1461,1139540462392541341),(1462,8302007716801951219860),(1463,16913170549),(1464,3137895),(1466,103366240952467),(1467,869298644079460476),(1468,7822131103828367581207),(1469,105565197107264),(1470,572025879132880958),(1471,14093884498193834369086),(1472,314470321470415540720478142508),(1473,6235715653377287422097),(1476,12080840830),(1479,114852565098911130903347229),(1480,77380587521266241387438240),(1484,99136086640987943144554504),(1485,106114013454486),(1486,117110136406169),(1487,972865490711134341),(1489,972865490711117959),(1490,12987070831177568526368),(1492,8781442908838572581009),(1493,886453928013460644046087454743),(1494,572025879132864572),(1495,3088727),(1496,7121294492298605027490),(1497,9445818464106471563440),(1499,995365345026703420),(1501,4280113051144748154902),(1502,25233784917),(1504,16174653609),(1505,855787295844065437),(1506,515044718053547161499015979150),(1507,77380144857964063808102545),(1508,35062686155514022157951014),(1509,972864940955279495),(1510,9298023808193663434908),(1511,14227914835),(1513,1720444885033402430),(1516,1067447680156934276),(1517,72845197015620544095158408),(1518,7822131125819338842196),(1519,999895335282401430),(1520,6641539505101927538740),(1521,12080840745),(1525,7969952794534355206277),(1526,139101174407316),(1527,14093884498192089202719),(1528,113260906021007),(1529,106115020071065),(1530,1013420427815624854),(1531,38388006895683750760792096),(1533,7859218286896569548936),(1535,106115690905630),(1536,2576153251072795879983591515750420),(1537,59545574077252983581696132),(1539,7859218291844841676948),(1540,65289669037080275546341511),(1541,12986944728737324982289),(1542,981897982156210240),(1543,62870636594536924620849285),(1545,21104030009139818081447655068085469228),(1548,1711506404651393084),(1551,14020088509750529450013),(1552,1720444884831576111),(1554,16175145185),(1556,869298644079050780),(1557,139101174407332),(1559,210015244607582),(1560,1720444882952659003),(1561,1157494381789184064),(1562,98966247579700),(1563,72846340826363998915141768),(1564,108312969494662),(1565,4686036001856762134559),(1566,67707668038566549719777425),(1567,12027736547755672788998),(1568,1720444884026400827),(1570,2576128491667288936085707345477676),(1571,277331515939624790701357154365),(1572,119860593524822),(1573,76472860125378542650794137),(1574,1139543210030604452),(1575,972894630990749843),(1577,117110941851805),(1579,1153027620096835647),(1580,1134993975838253151),(1581,314474553190431072933779046432),(1582,314474553190431071832119705631),(1583,12617949347),(1584,959366236432547868),(1585,106115020120092),(1586,972894630655205523),(1588,287231409033736142291944603668),(1590,711638567697113118),(1591,1720444885033402462),(1592,1139527816666587289),(1593,13208337187768711651407),(1595,77380144848956864553558185),(1596,28253782120),(1597,103366241132713),(1598,1585320401457225760),(1600,117111478493332),(1601,309521886338924840860489351197),(1602,1044931881915850887),(1603,14093884496543895789647),(1604,972894630990749849),(1605,1139534415548391605),(1606,139100368904345),(1608,111225344864159680946511889),(1609,1135039063399170237),(1610,14757530380152145592326),(1611,139104395993308),(1612,12986944728738130567197),(1613,262463237744553761983627837444),(1614,103366241001625),(1615,2576153251072795848445747727147028),(1617,12986944727638752886815),(1618,14093884491596093440062),(1620,7969898762884168753285),(1624,1248986025796747394734326425294449235749904430),(1626,972894630990520453),(1627,99517144965267),(1629,981897982155915292),(1630,6494015113553259995281),(1631,1013420428419653785),(1632,117110136447109),(1633,64382531833391551414771816),(1634,64382531684758469925994556),(1635,99135939067026007887781958),(1636,139101174407337),(1638,9298059812248247607377),(1639,15532653963203970875430),(1640,9445746381771072995481),(1641,14093884498193632993367),(1643,102763306875732796166021140),(1645,106115422920873),(1647,32038674249289998237229062),(1649,67707668079102794858152084),(1650,120960574890132),(1652,12986944727638752878617),(1654,1044931881915711621),(1656,23690281043),(1660,1044931881915957381),(1661,12080971928),(1665,119687567288493311217205314),(1667,77380144848953015792959657),(1668,990909029500002437),(1669,129757943079113),(1671,8276094665860639745236720700375072),(1673,6678405983748827086872),(1675,105565196288025),(1676,123155503644725),(1679,8264848494286016135264),(1681,972865490711109768),(1682,104464746012825),(1683,12987079838376689066064),(1684,1085469776657326242),(1685,6235715655576511996049),(1686,14094060139677538213911),(1687,106390158108042179981795401),(1689,91270136668223),(1690,314473646385412919117069566022),(1691,111225344855152481960271920),(1693,14020088509751603191861),(1696,12148088853),(1697,1013398437112578076),(1698,933444573054567718107344601165),(1699,14905541226988472623148),(1701,106115020169373),(1703,105014904504479),(1706,12885934133),(1707,77380144857960215047700649),(1713,12080627737),(1714,12544348967910376710169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611506 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c27483ab08c9 0x6060c0834482a7 0xeae43b80fb120d 0xdfa232c4cd08cd) (w 0x136456889b907fe 0x1794368437f8af6 0x119e3d88aef13ba 0x261a2c8c9d9063d)) (q (w 0x216a2dcc8f30bfa 0x23ea2e2c8490bfa 0x266a2f3c5f50bfa 0x17222f4c8ff0bfa) (w 0xfa307c54b0b26 0xcb401f461190d2 0x140230dc9190c33 0x179437c46298bca))) (q (q (w 0x96c361852502a6 0x1a5426c817710de 0x24342bd8657089e 0x18bc19a884b0116) (w 0x17ec483803f0c36 0x184430c8001121e 0x1ec44e2837e82a7 0x21bc2db80f901de)) (q (w 0x3be42581b303fe 0x3e62bd84670b49 0x14d4361825b10dd 0x22441c680f90a4a) (w 0x3ac67181d701de 0x212c4a2808b02a6 0x113c26c84e1066a 0x243401f861b0cae)))) (q (q (q (w 0x243c2fd8907061e 0x184431786190002 0x3e60a087ae81df 0xb6c24788bd1869) (w 0x241c2658675192e 0x1b4c30c890f0bf6 0x42f9862f01de 0x1842077c611007e)) (q (w 0x30d2077c0ef059e 0xcb40664153865a 0x5de01f80ef0002 0x178209ac1390269) (w 0x22c4b1425b847a 0x22c42d42db90c2 0xcd416d85f512ba 0x18442f9803f04c2))) (q (q (w 0x3bc0008a3302ee 0x258c2fa895c807f 0x3fe07f85a881df 0x21020bbc57b10c9) (w 0xf1c40d837703e2 0x75c423839b041a 0x206c1bb894c841b 0x210c0ee81e71082)) (q (w 0x83642381d7041a 0x6c216dc38b092d 0x3621bfc0990236 0x119e05981d3090e) (w 0x146a247c2c30529 0x125e2c184dd0d4e 0x146e5a3858d0ee5 0x197a02ec07100b9))))) (q (q (q (q (w 0x4243f640718aa6 0x2c7a308cce50b6f 0x1d544a546198212 0x65430782290b9e) (w 0x183e2a9859b1086 0x113400b801b07ad 0x276a30dc3f107de 0x54c480462d824e)) (q (w 0x5d63d881748c6b 0x18de2c184dd0a05 0x4c637481311209 0x312c498858d1125) (w 0x4543f446398ae2 0x2b40694651820a 0x11341eb88168cd7 0x131c00b80110036))) (q (q (w 0x154c2e782290efe 0x1f6233ac6d30a16 0x4143df467b89da 0x1a9619888608d23) (w 0x2a5228cc519115d 0xc4467d46a98116 0x1ae61048a708d6b 0x119c0e58aad03a5)) (q (w 0x158451c44678162 0x19d610f86748dc7 0x8ba372c4e31219 0x8be1b289a714ba) (w 0x2162373cc7110b1 0xdc43f146e9866e 0x1c061188c2a8def 0x1e8a381c3311a2d)))) (q (q (q (w 0x274a383cd4f1396 0x87c114470b8aa6 0x28cc077470f8a16 0x1c5e071812081df) (w 0x19d642d8675124d 0x29c22e9c5d304fd 0x87c1e0471b843e 0x1c8610d8a708783)) (q (w 0x1cb614282f31789 0x28c4397c50d09e9 0x1cde37b89308e63 0xdc4459822f00c5) (w 0x23ac0348aba845f 0x75c41385fd120e 0x29c4390890f096e 0x126467d88b300c6))) (q (q (w 0x138c317822f06e2 0x153429287e3015e 0x2a7a117c9d30aba 0x28723a2c91f1432) (w 0x12fa3a3c5a519e2 0x20a444980b305e6 0x1d1c0eb81f103ba 0x28c493874507f2)) (q (w 0x15ec3f182a713b2 0x303439b8a3d022e 0x1bec480884d0c3a 0x15342ae822f116e) (w 0xcdc4e985250ac2 0xfc35584e3015e 0x1bdc372422f90d2 0x21a449244bf845e)))))) (q (q (q (q (q (w 0x206a117c22f097e 0x140225fc84103e2 0xada1e8c3d107a6 0x290c21a42b7864e) (w 0x10d643283d39262 0xfc35584e3066e 0x20b4548461d815e 0x14340a88d090436)) (q (w 0x1bde44c881f1086 0x1bee177821b0791 0x12b4170891d01fd 0x269c37d82e1904e) (w 0x245445985150b82 0x2bc2bd84e319f6 0x2e6a28ac37106ea 0x1bec41347378276))) (q (q (w 0x22cc2e081f1134e 0x14542718cfb056e 0x8bc30e837506e2 0x1176344845c8a2b) (w 0x28143a2474996c2 0x24044268117124e 0x1d2e01f84e3066e 0xe8e2b186890745)) (q (w 0x203c0b38a19124e 0x24044268a3d022e 0x1d2c0eb84e3066e 0xfc0578515125a) (w 0x145630e857b045e 0x13ca2b1c7b915ed 0x21823a5c3e90a1a 0xb823a8c91518e2)))) (q (q (q (w 0x15ec459819b0436 0x31c419b87510c02 0x17542bb87468337 0x149427784f10932) (w 0x1b0407f88530d7e 0xb5c42d863f0746 0x30ac12185c1078a 0x66c67d884708f2)) (q (w 0x2bc19b87510c02 0x15ec11786ab09c6 0x2b2a07fc5150c3a 0x1b044a6846f0ac2) (w 0x317c459419b83ae 0xcdc106819b045f 0x145407f84e3015e 0x24045ab884c81ff))) (q (q (w 0x3fc47384e3066e 0x13e207fc8690a2a 0x1b9c492419b822e 0x138c1998337121a) (w 0x4c207fc0ff11e6 0x141a097c905025e 0xfe412489bd095e 0x27744e287c9135e)) (q (w 0x83661981318af6 0xb8636582bf0c99 0x249a278c11109f5 0x44439745158daa) (w 0x1a345d585068aef 0x26ba30ec9af07f2 0xb2c37a464d937a 0x1a0c2f782f301aa))))) (q (q (q (q (w 0x126402f825d1052 0x104420981710d3e 0xf6c15687710fde 0x249c27c83f9041a) (w 0x3234619803f0e8a 0xc7c4ec86bb054e 0x195c19b884d022e 0x240445b86ab015e)) (q (w 0x21a42cd80ff0daa 0x17f428a40d589c6 0x21a42cd80ff01aa 0x31c448740d5815e) (w 0x86c04381be82e3 0x2bdc29288271a12 0x15ec21a420d8b4a 0x5c212ec03f0d56))) (q (q (w 0x245419b825d0746 0x21a448083d301aa 0x1aac01f80af09c6 0x1a045b0817085e7) (w 0x1ed44ee8a770d3e 0x2045f541718f62 0x8340eb882d0fda 0x241c4f7815102e2)) (q (w 0x240448a83d305e6 0x97406a803f0d56 0x138c43480af066e 0x5c463886e082e3) (w 0x3fe2cd80ff01aa 0x13c1d781750859 0x111a0b8c24900b6 0x13402c842d0932)))) (q (q (q (w 0x187c2ea81710656 0x11743d841718c7e 0x1b0c29285a51406 0x1f920b8c63f02e2) (w 0x14842cb843b0972 0x2b40a081d3068a 0xf0c03988431402 0x5c40eb84bf03ba)) (q (w 0x216c1d1885307d2 0x21043ea82430b82 0xdc408f810b1856 0x219423c886106fa) (w 0x3fc67d884d108e 0xcdc12e80d50d56 0x166c2718869015e 0x18043a8892c80e7))) (q (q (w 0x2bc19b80d500e6 0x109a039c4e310d2 0x4e400e40d5822a 0x4e64d383c281ff) (w 0x25420b8c3910da1 0x454348417583ae 0x2142338138841b 0x4ec1cd813985fe)) (q (w 0x7c4453883b0487 0x166c44288db03ba 0x4143d7425d83ae 0x1ffc1248d2c85e7) (w 0x271449387c9135e 0x321c3bd43d393ba 0x187434484dd0e4e 0x30bc53d89c5135e))))))) (q (q (q (q (q (q (w 0x4543d1442793ba 0x22c603882d1a46 0x219a21ac91f1432 0x2e0a223c8990aee) (w 0x117641788770222 0x4ec22e850d1281 0x21dc042826888bb 0x4ec5c14269905e)) (q (w 0x11e6417889908cf 0x2cb43d145158e5e 0x4440dd813b030e 0x219a0ddc89310e2) (w 0x31da290c81d08ce 0x2cc32a45778daa 0x81c0428b33044e 0x30cc37140b38cf2))) (q (q (w 0x89e3558885125a 0x46430c81870f7d 0x158408883770392 0x7262278885114e) (w 0x24b20bac6d502e9 0xf4c498459784ba 0x109c24f88ca87a7 0x4444cb87ef07f2)) (q (w 0x21fa113c2270ac2 0x170230ec8890746 0xbfc04d83c311a2 0x1a460eb81e7106e) (w 0x119a079c0f31141 0x94c00e46bb8222 0x14842008115020a 0x10064358867103a)))) (q (q (q (w 0x247c50c83e90901 0x1206304862f0aee 0x1434045860b0865 0x3fc4f546bf87d2) (w 0x14340a8808b1a12 0x27c3c340ff90ee 0x6b430c88c10ab2 0xddc39781190362)) (q (w 0x27e22380ff0222 0x168c43b84990d7d 0x32ea07fc5250ac2 0x1afc262827f0972) (w 0x21dc40e83e90a1a 0x58c59183d4888f 0x9cc11c85c08ab3 0x4143c3825314a2))) (q (q (w 0x86c17f8559022a 0x247c575882f010a 0x1afc460803f0902 0x4e43fe44818932) (w 0x294c08a810502ae 0x1bdc28a839b0276 0x145601f8435028a 0x230444c8243105d)) (q (w 0x14942d184990d7e 0x166c0ee81f10a2a 0x90e01f81d7086a 0x6c4417809907a9) (w 0x4441bb872f04d2 0x3fc04f81e7088e 0x75c01f84350486 0x245436a841e813f))))) (q (q (q (q (w 0x3fe55c88911166 0x8c41198cbd0ff9 0xc0400c800f002a 0xe8c450424382ea) (w 0x1f2441b42699156 0x34940ab82490272 0x4e62cd839b0276 0xe1c1fa87391261)) (q (w 0x1e8c1298a5100ba 0x4ec5c18115020a 0x209a02ec8931052 0x55e1be889108ce) (w 0x195c16780ff1201 0x237434b8062883f 0x274c292854d0aba 0x15dc33b84990912))) (q (q (w 0x18bc30486d50602 0x1a7c1e987ee886b 0xb3c21a89010d2e 0x109c4cb444780e6) (w 0x1fe43dc8c7d1356 0x245434b869f0fde 0x119e0a2800504b2 0x1a5c2d483830f61)) (q (w 0x119c5a584a70d0a 0x111c20480731572 0x27144ee864c8707 0x1a1455b86ce888f) (w 0x111c3f7869f0d02 0x23ac4878919071a 0x119e1968409059e 0x145648a8a4510e9)))) (q (q (q (w 0x140455c832d11d5 0x1a142d487b1138a 0x156628a8b4b094e 0xfc1c1832d08ce) (w 0x34ca233c40900e6 0x18663e484470492 0x209c059c3030165 0x1ec42d484990952)) (q (w 0x224448789190c32 0xcb4304862f059e 0x119c1c1832d0ab2 0xb3e2048073007e) (w 0x62c02984450139 0xf0c07383430fda 0x21417f86d502c6 0x158451c81ad06fe))) (q (q (w 0x27cc480886f104e 0x7740f38a31056e 0x2760eb859b0366 0x243a07fc0ff1259) (w 0x107c07f89190746 0x3fe01f8409013a 0x1fbc0f3824307a5 0x7a404e86970d3e)) (q (w 0xfc0398409059e 0x9641138596835b 0x1a7c0ee8145000a 0xb3c0f4809d0d2e) (w 0x6b401f80730812 0xddc34881b0835b 0x44446583f9124e 0x6b4253861d0ac2)))))) (q (q (q (q (q (w 0x77404e86970d3e 0x1024039803f03d2 0x17204ec2cf03ae 0x27140eb81bb03e2) (w 0x6340e4405d93ba 0x75c227817504ba 0x7c409c826882eb 0xfe4079413983ae)) (q (w 0x187408883771196 0x129c2d185250272 0x1fe43dc805d02ea 0x1cc34b869f0fde) (w 0x3fa02ec09d059e 0xb3c039805d1572 0x28c40ab840080bb 0x1740f981fb065a))) (q (q (w 0x1cc01f82cf013a 0x27655c890680bb 0x98424283e500c5 0xfa4305827f085e) (w 0x3ce286808b0d7e 0x3fe02e8073013a 0x16a42d285250901 0x1a5c34f87f90f72)) (q (w 0x3fe02e807301fe 0x21d209cc50d1615 0xcb407989071476 0x174039803f01fe) (w 0x740ee8a9081e7 0x454088813b105a 0x22c603816b1a46 0x226207fc1d70a1a)))) (q (q (q (w 0x7a40f981fb08ba 0x1ee404f415783ae 0x27434b869f0ff2 0x17407980ff02ae) (w 0x2ae448c405d80e6 0x184c30a8430813b 0x104401183e2813f 0x1d8c68140f3882a)) (q (w 0x104422c80ff81e6 0x1a7c3fc8af311ba 0x12a4059883e82af 0x266c1fc81570932) (w 0x1401f86090c5e 0x2a6c2bd89a5028a 0x55c25389aa8167 0x514002803f0166))) (q (q (w 0x2ce2bd8a27134a 0x1a5c48c8a4310e9 0x15ec039803f0166 0xf6c13540b380ba) (w 0x2e6c4d384110786 0x15f44988a2717fe 0x1a7c3fc8af30b42 0x4ec5ef88e30d2e)) (q (w 0x1742bd8a9b0ae2 0x55e05981d700e6 0x7ec44486bb107d 0x1cc54d815703e6) (w 0x274059805d0af6 0x27602e857b00e6 0x27ac69180d5180d 0x2ce045850d0412))))) (q (q (q (q (w 0x24c40b4832d1485 0x143404580b30276 0x15ec04e8a9b12ce 0x176039803f00ba) (w 0x10d404ec74910c1 0x15b43f7885b13ba 0x219442681770622 0x212a059c05d00e6)) (q (w 0x174039884d1992 0x2774538809c81ab 0x2cc3f781d710b6 0x5dc43280d50ada) (w 0x27602e8847109a 0x2ce30583e90859 0xcb404e40d587ea 0x5d6305826082af))) (q (q (w 0xfe421385390e8d 0x164408587d4835b 0x211c1958a6304a6 0x272c13741b19982) (w 0x6c4093851b1086 0x6c64ee89c51982 0x32c45c083510759 0x1d843dc85a918fa)) (q (w 0x192c34f87fb0ff2 0x26f436886811362 0x6c41c386cf14fa 0x27144ee8c31035a) (w 0x27442e800504b2 0x2194039837d1082 0x6b602e81571096 0xfa402f80c310a5)))) (q (q (q (w 0x1824626826107b6 0x1fbc34f8685047a 0x1cc0ab884b035a 0x17442d805d10c2) (w 0x6b604481748187 0x18fc429842b1036 0x2194061885b0746 0x17403981571096)) (q (w 0x13f42f540c3813a 0x54c04e41578d1a 0x5dc06141b180ba 0xdf40d840c380ba) (w 0x27406181f31082 0x276198805d80ba 0x1d22061c43500e5 0x35469a417793ba))) (q (q (w 0x209c34086850112 0x16a457b869f0932 0x241c0bb87b10fde 0x24040618915140a) (w 0x11c4039809d1232 0x20c3df409d80ba 0x22405940c380f2 0x17419a809c8167)) (q (w 0x15ec6b1805c813b 0x2ac060409d813a 0x8f412b40ab86e2 0xda44ec8d29049e) (w 0x27421086ab058e 0x332449640c180e6 0x30604e80730182 0x6c60398cc90139)))))))) (q (q (q (q (q (q (q (w 0x6c448f81ad1051 0x3042d484a7095a 0x24c20d6c09d00e6 0x6b43d881771992) (w 0xcd404e80730182 0x42c3d740c180ba 0x24c4660855714a6 0x182c55741ad9536)) (q (w 0x15ec19a81ac8363 0x174039809d0182 0x3e609f80f88183 0x249a0d6cd4f1395) (w 0x1cc04e80c11992 0x1fba04ec05d066a 0xcc415b40c182ee 0x224417b88268377))) (q (q (w 0x1cc38181bb0662 0x78c0f681f903ae 0x6ee02e809d03ee 0x2c344338a5318c1) (w 0x6ec193837d063e 0x2740fc81ed03c6 0x2a5202ec07300ba 0x17d4430408f811e)) (q (w 0xf9400b409d90b6 0x9fc2178485080e 0xfa4286808b0d7e 0x17cc077809d0377) (w 0x274c2ae84d28393 0x15dc39086770912 0x113c31783010daa 0x17ec48f42278cae)))) (q (q (q (w 0x186c2ed4243924e 0x19dc3bf848904af 0x18bc18086d50aee 0x28d212ec5f30486) (w 0x972130c4dd0c52 0x17cc039862f1a16 0x17ec4b3425d80ba 0x17ec48342699336)) (q (w 0x17ec429426b921e 0xcb4135426f90b6 0x54a15bc25d00ba 0x1742f982b70376) (w 0x9d212ec07304ba 0x276469482b7849e 0x97411e842106d2 0x1742f98073089e))) (q (q (w 0x1e74112425d8cae 0xfa412d8154844b 0x17cc03980ef0392 0x13c202ec25d00ba) (w 0x17437240738a1a 0xdc45ab86e882ab 0x174479892502aa 0xf6c40b415590d2)) (q (w 0x142c2e784990822 0x96e1fc8553043e 0x173c3aa818509a9 0x154c10f870f0a16) (w 0x15c0aa425d91a2 0x10cc028842882ab 0xb1e521886480a3 0x1f52167c7011165))))) (q (q (q (q (w 0x41414542f7823e 0x42145cb9f02d6 0x141a193c4b70986 0x234a1a8c12d07fe) (w 0xffc1df436989be 0x176435e412d825a 0x269c2e9827f0592 0x1c3c62588f90b32)) (q (w 0x238c0a3850b043e 0x26442a9893110ca 0x6ea164c05d0e12 0xcb4164437d8c16) (w 0x182411342c982aa 0x9245cd889e844f 0xefc2f8858d024e 0x89c4c6863f0746))) (q (q (w 0x29ec02e895b07f2 0x21641be869f0fde 0x1a5c0aa805d124a 0x1bc438542278592) (w 0x230402a88988707 0x1b5c12d4055923e 0x17c451f863884b7 0x96c496863f02ee)) (q (w 0x29ec285855307f2 0x1542c68176875b 0x1fe457983ad12c6 0xe0c1be869f0fde) (w 0x1a7a0bbc05d02aa 0x210c2c680c18182 0x211c4268861028e 0xb2434b838702ee)))) (q (q (q (w 0x1740aa82270706 0x24b412d896282ef 0x1a1c463805484b7 0x18fc65286cd0b1a) (w 0x29ec4ee8af304b6 0xdf434f87ef0ff2 0x1740aa83830d2e 0x231c284885280ab)) (q (w 0x1b342c686870c1e 0x1b5c53d89dd194a 0x1fbc34f425b8c7e 0x154426886104b6) (w 0x174113838302ee 0x1c2a02ac2c90d2e 0x189417c41778da6 0x337c39282df0e66))) (q (q (w 0xefc2f88045049a 0x28d453d83f906ba 0xe2c1c489dd0c7e 0x1561968054844f) (w 0x5dc4ad81bb10b1 0x7262f981c90bf6 0x216448681171455 0x1740aa81c900aa)) (q (w 0xfc16387de84b7 0x2454128892c8593 0x2dc446342df91b6 0x2304128891e85f3) (w 0x145c4804251920e 0x15c431c8c4b0416 0xb2416f82510746 0x154c02e81c900aa)))))) (q (q (q (q (q (w 0xdf412d850b02ee 0xb1c57e425182aa 0x1bf448342c98a16 0x1a7c3ee822685bf) (w 0x29ec46386830c2e 0xea42e142278c7e 0x89c3ed8c910f26 0xe8c2c685710c7e)) (q (w 0x29ec4ee8ad4844f 0xbe44e843838c7e 0x1fbc34f86810d06 0x145431f82270706) (w 0xdf412882c905be 0x1412c803f0a16 0x154c02e81c900aa 0x89e0aa825b02ee))) (q (q (w 0xe8c2c681ad1085 0x42c1bd87d510ca 0x214c43a8cc10842 0x211c430884b0cbe) (w 0x96c2a98177044e 0x55402e81c900aa 0x243411e871080ab 0xcd402e86ab0662)) (q (w 0x154c6458918835b 0x15419881ad1262 0x51c5f041c982aa 0xb3c64589150746) (w 0xdec3838892828f 0x3304210858d0216 0x24b448083a310ea 0x5dc2a98147116e)))) (q (q (q (w 0x247a0a3c331035a 0x1c448341778cbe 0x7240a381771916 0x1540d685530662) (w 0x15602a833502aa 0x19d436b837d04b9 0x1744c38155124e 0x1c6196805510b6)) (q (w 0x216c03886fd121d 0x17402a89870aa6 0x154c645847080e3 0x17402a898700e2) (w 0x17419a892680bb 0x2c6202ac05500e2 0x1ba4479405d85fe 0x51e376873c80e3))) (q (q (w 0x27a0aaca3102d9 0x2b3204fc99d094e 0x283c2e3417786b2 0x39460141ad8b2a) (w 0x73c0e984f509aa 0x6b430d85930b8e 0x3961f883ef07d2 0x31cc23a868d0a01)) (q (w 0x23840d58d4e835b 0x60a0e4ca5104a6 0x71c07383410342 0x60e148818281cf) (w 0x248a0d0c3311215 0x207a0e3c92100aa 0x20a20e9c1f503c2 0x74e0e9889303be))))) (q (q (q (q (w 0xec44d380e714c5 0x60e00c818281cf 0x1b5c0c180e70d81 0x39e02b820f0a96) (w 0x60e484803f1215 0x148a0efc33110ad 0x39e073854b0b62 0x78613d85d504e5)) (q (w 0x298c0a186bd0626 0xec41dd89a7049e 0x83c36b854b01ce 0x39e02b821f0442) (w 0x194a0a1c4a3108d 0x1e405c82d5192e 0xeec4d3824f03c2 0x111436086bd0762))) (q (q (w 0x88410786d70a96 0x293c02b814301ce 0x2e610f86d70a96 0x39e02a803f0f41) (w 0x23240a1c95100ad 0x25b20f0c0b90dae 0xfc02a89770182 0x154462814283eb)) (q (w 0x1b5c05c81e1007e 0x2e636b854b1472 0x333a0f0c0551211 0x782113c8130492) (w 0x15442a8cc90662 0x33240d041e180ae 0x15c0f081a190ae 0xec453189a683c3)))) (q (q (q (w 0x78401f81a084a3 0xfc46241a180ae 0x18044b941e19192 0x68446288ef0e36) (w 0x348c007812484b7 0x22c3f589510ade 0x1b5c2a9855b00ae 0x4960d0850f043e)) (q (w 0x7060e0803f1891 0x6c00883d7102e 0x2e440928229089a 0x2e436b850f01da) (w 0x1662092c1a1043e 0x13541af89a7014a 0x1b5c2e482290b9e 0x1c6c092821f0172))) (q (q (w 0x283205cc1a1030a 0x1a744c088331292 0x16340fa4125807e 0x96c44d89730d2e) (w 0x7d60c1897712d2 0x7d4092861f0d79 0xf241b882d70306 0xc0528399078e)) (q (w 0x1c6c4a881850172 0x68410f86d70b36 0x154464400383c2 0x684001850b0172) (w 0x154c0f081428007 0x68410f86d70006 0x1acc34086b68007 0x28f446c87868173))))))) (q (q (q (q (q (q (w 0x4962f98cb7047a 0x50e48580011461 0x6164138087120d 0x248a0d0c2451639) (w 0x15ec1d141e18002 0x13742c189ae83eb 0x38610780e08453 0x91601f805512d5)) (q (w 0xed406781110449 0x321441681690472 0x16c02c8a5111b2 0xfa435f842f061a) (w 0x60a112c08b0c16 0x2c820c1c90b00aa 0x2212dc3f9094e 0x2e74459400988b2))) (q (q (w 0x43d08231065a 0x182c289886884bb 0x543d1840910d2 0x972148c00f0032) (w 0x234414887870bf6 0x5400780190f46 0x2abc460425d908e 0xa4611885f30bf6)) (q (w 0x1f02164c6951629 0x54007801904ba 0x8c43038aae84bb 0x17ec2fe851885ab) (w 0xf8216fc0010be6 0x6c427142f98c12 0x232416f87a10462 0xc4e00a8019001e)))) (q (q (q (w 0x18fc5bf84af077d 0x2fbc548435f93ba 0x3c00c83870736 0x1634548437b802a) (w 0xcac093813b0ffe 0x1a7c3f789dd06f6 0x1e8414883130f0e 0x1a5c07382df11be)) (q (w 0x3c00c88e31192 0x9744238233002a 0x231416f87c08523 0x211c4598231173a) (w 0xb7e00c8015001e 0xb7a189c82309d1 0x293463742918522 0x18ec118846885bf))) (q (q (w 0x3184190437b8bba 0xdea1bec231002a 0xb92143c231050e 0x31841914147828e) (w 0x18844dd437b9166 0x1a0463c43a987ba 0xeb62d28a030f6a 0xcc4167c2cf116d)) (q (w 0xa4446843b5866a 0xf4e2aa84fa8777 0xd1c1a7835506f5 0x9721bdc231002a) (w 0x1f521dac3a5076a 0xed416743dd866e 0x17cc14342cf8622 0x238c1fc835e850f))))) (q (q (q (q (w 0x178c1f487870f86 0x8cc11886af0c3e 0x1fc44e487ef068e 0x237c34988c90d3e) (w 0x3c1678657050e 0x238a1dac0150032 0xb3c46f83b50d42 0xc4400087a1045e)) (q (w 0x6400782cf050e 0x3c3e08657002a 0xc4a117c0150032 0xcc41dd42878d2a) (w 0x64007822f0fda 0x14f41d4422f802a 0xc4e058892a859f 0x195c30580e71029))) (q (q (w 0x11242288c4907ae 0xea6117843d0886 0x13e21dac32f0f06 0xf8e292853b18c2) (w 0x1e0c1eb8b6707b9 0xf721f2c0010f42 0x110c22484510a1a 0xea43c1822f087a)) (q (w 0xea41da87ed07ca 0x110c62480010f42 0x18041178449087a 0x2dfa1d4c3a90f06) (w 0x55c3d685f10c5a 0x17fc1fc863f16c2 0x1fbc4ee8a7b138a 0x1e9435083a906d6)))) (q (q (q (w 0x10f42218c4901ce 0x1ebc3e1822f0892 0x129c2b985a281cf 0xdae28583d282af) (w 0x2d62ca820b0169 0x9ca1d4c6890a09 0x2a8c40a43b584a6 0x21d448543d38852)) (q (w 0x21ea1eec869065a 0xc7c64e80eb193e 0x1834288816887cb 0x34a41da8c850632) (w 0x22740f483e5067e 0xe1c0d58d4f1536 0x4f4129807514a2 0x26144b489791192))) (q (q (w 0x40c08987c08633 0xcd442b83dd07cb 0x32921eec32d1216 0x1a7c54d87ef13ba) (w 0x25ec0d585f51a9e 0x294418c83871302 0x23241ee825300ea 0xcd442b832d1216)) (q (w 0x25a434a897910d2 0xc6665b87c08357 0x1f020d5c1ab1309 0x6aa1eec137027a) (w 0x215c196890b1572 0x1a0d5c869066a 0xbac1854007821e 0xa2419f8d290586)))))) (q (q (q (q (q (w 0x1f0452883b50392 0xc745ce88c90206 0x1e1ee80070642 0x28f400380750631) (w 0xcb448583a5047a 0x6ac434833510ae 0x1ec03787c0800f 0x1d403f87c08357)) (q (w 0x1a2c34782408393 0x90634c86eb062e 0x138c09c8a2712cd 0x1a242de8a1d024e) (w 0x14ec4558a9b1672 0xa241048d548513 0x14cc4d6428983ae 0xc2e11e891885d7))) (q (q (w 0x127c18bc5370b55 0xfbe177892a8633 0x23fa12dc57d04b5 0xcc419b8919047a) (w 0x21cc395876c87e3 0xa2e145816687ff 0x253a200ca9b109d 0xab220fc6930a76)) (q (w 0xcb418542a98552 0x9245e442ad90d2 0xcac4cd82690617 0x238c54b82390b82) (w 0x1a4c11f89670afa 0x264402a89ad0a1a 0x1a2c2d987bc884f 0xa2459c85a501d6)))) (q (q (q (w 0x22240eb83590a76 0x26b4349828f0516 0x2cfa215c57d00aa 0x2a5c01c822b0512) (w 0x26b411a84270856 0x2ae448c899100aa 0x58c01c82f28513 0x82409d8d2504ca)) (q (w 0xa244558bff14a6 0xbce01c822a8513 0x87c1798a970515 0x26144bb82890a16) (w 0xfc443282ad1262 0x14ec0ee84008513 0x138c48c85e90c06 0x22ac4c28055135a))) (q (q (w 0xa2415689310517 0x7c420f42f392ee 0x259c2b8830a883f 0x10342f4899b0656) (w 0x6cc0b38bff0a1a 0xfc4432869305e6 0x26b414482ad1262 0x26144c8897700aa)) (q (w 0xfc419782c685e7 0x2a5a163c28911fe 0xbcc2718919147a 0xb1c14483f110ca) (w 0xbcc104828a85e7 0x21944bb8991058e 0xa24156893107e2 0x9d2144c28900ae))))) (q (q (q (q (w 0x4441b5428b8602 0x10cc2608ac4855b 0x13d2163c3ed061e 0xdc464942f38216) (w 0xc3e03a80568617 0xdae31886090cfd 0x15aa1f8c0770fd9 0x316a213c43b088a)) (q (w 0x118c031442b8af6 0x13d2218c51d090e 0x12f403144359462 0x4340b2444d8992) (w 0x8b610e822c82cb 0x482168c2d10529 0x131c03141218016 0xb8c39f444f8976))) (q (q (w 0x142c033884a85c7 0x15c457985c9082a 0x152434f8b7d0ff2 0x113c48388eb104e) (w 0x1a4c24c84cb099e 0xb42033c183122e 0xcfc33f867d055e 0x4033890885a3)) (q (w 0xe1c16884cb04d6 0x22cc18083c90796 0x29345bf406780ae 0x245c349890f08a3) (w 0x122c05d445d8306 0x22440e881cf00a6 0xd044fa85710b1a 0xb5c17482ff0c86)))) (q (q (q (w 0x126445983c9078e 0x2ee5db85ca80a7 0x241c35885091505 0x27d440884ab1392) (w 0x209c05d857118de 0x14c16b82ff068e 0x11741c383c9078e 0x247406680011212)) (q (w 0x1a4c3508067122a 0x14e02b8183122e 0x243c48a80cd0181 0x16340c189170d26) (w 0xd1c62b80c680cf 0x1c7c4e486af0d5a 0x18f463788191022 0xc046838d570c3e))) (q (q (w 0x4ac3ff890700ce 0x212c43788910b1a 0x14c10f8219041e 0x1a4c350890f00ae) (w 0x241a029c183122e 0x209c24c84ab0d7e 0x19e16b82ff0cca 0x187c09d80e50bb5)) (q (w 0xd1c5d686af0a4a 0x22cc28580670786 0xe1c48a86930d42 0xfa41e94067841e) (w 0x9342f883f511d6 0x171c24c86651842 0x2d8c2b8891d0d42 0x2ee48a8917121e))))))))) (q (q (q (q (q (q (q (q (w 0x31e2f8824906bd 0x149405d850911d6 0x29ec0008909175a 0x1dec39387f71006) (w 0x28d44888b630b12 0x351448187ef13ba 0x247448a890f0d3e 0x245c3508693019a)) (q (w 0x342c48340bb8306 0x209c331873f0c3e 0xd1c1e1805d05ae 0x19c425812d0176) (w 0xe1c2c68891041e 0x277440186cd16c6 0x1fc43f787f71392 0x1a8448782590d3e))) (q (q (w 0x24540c189170d26 0x3340008909123a 0x14e02b80530db2 0x224202ec2ff15a5) (w 0x28c408a81dd026a 0x1a642c240679212 0xfbc4a640bb8a66 0x130c06440e592fe)) (q (w 0x269c3f140c98c0e 0x19bc13e412d85e2 0x9ac26580cc841f 0x241c2ff891484b3) (w 0x242c000890887a7 0x242a22ec50b07df 0x284434984e909b2 0x126429285ab0f66)))) (q (q (q (w 0x60c48b890d1212 0x11a62bd891888cf 0x119c0a4890b1372 0x12642d587b1138a) (w 0x212c484890d0a4a 0xf0c18981d08293 0x22cc67d82ff0736 0x7e448081e31122)) (q (w 0x75c42581f7104e 0x118c2b2851f0292 0x24340c184310ad2 0xa402383808293) (w 0x13a427285011372 0x1ecc3d88a11138a 0x242c26c857b0b46 0x1a4c29284991232))) (q (q (w 0x6344868183122e 0x60c2b48149028a 0xb1c49a40299212 0x964014414997ea) (w 0x113c25a83d28053 0xa4231854900c6 0xb0430f85da83a3 0x1ecc4e485f31232)) (q (w 0x7c448683e90b56 0x21bc06684cd104e 0x245c29284990a9e 0xa40e8890d0306) (w 0x12dc066402984d6 0x118c135802900c6 0x18e000890a8053 0x31120e8c549089d))))) (q (q (q (q (w 0x2d84310866505b2 0x245448e8c1f104e 0x15240e8886f089a 0xa6c693890d0aaa) (w 0x27743dc88030582 0x1fbc3fc87f71392 0x1a845d6869f0fe2 0x242c00089091232)) (q (w 0x245c3498029121e 0x126448889030306 0x1d2c31a40298a4a 0x1114014859b09a2) (w 0x6fa0e8c657087e 0x142c10e8085053e 0x197c26a805702a6 0xa41d281d1121a))) (q (q (w 0x10fc32b84451212 0x876014865e83a3 0x21a2143c821050d 0x1b54096429f8d7e) (w 0x16040ee83ac825b 0x13343068bc685b3 0xb8617086ce8627 0x31ba1c0c06f0cd5)) (q (w 0x27244ee86ad02ba 0x2eb43f887ef0676 0x576350869f16fa 0x2a121d6c07d181d) (w 0x24544138581095a 0xc0417f8891070e 0x151c1e3891905ae 0xf4e459892b07be)))) (q (q (q (w 0xe1c4488c3b122d 0xf243d48a990be6 0x246414682e909d6 0x94c03a88b307a6) (w 0x1aac36d428d8426 0x60c48b43d38b36 0xba421b83d307bf 0x243c146825300ea)) (q (w 0x50c08c43d390de 0x246208cc86f0426 0x10c634a8b4b0b02 0x58c093825b1215) (w 0x22440f384311462 0xbfc48a88270232 0x84c03a83c30602 0x22cc1e9892b121e))) (q (q (w 0x466135890710de 0x242436889f11779 0x22445b5891d0b02 0x8e41cb89190db6) (w 0x9ec13986090baa 0x1d408c8387076e 0x243c146859b04a6 0x21bc45983d31256)) (q (w 0x28c4603411984d6 0x2a5406680631212 0x84c12980750232 0x50c0b6411990de) (w 0xc04066414388ba 0x50c12dc5f304f6 0x21bc1098119121a 0x96a08cc25300ea)))))) (q (q (q (q (q (w 0x245a0a1c25300ea 0x246212dc183083e 0x9ec30489151a5e 0x1d412d882705fe) (w 0x1ee408c853b04a6 0x50c349869f0ff2 0xa364858183122e 0x4d40338ca31121)) (q (w 0x241c4f78c0702d6 0x1a7c3fc87b9051a 0x245c48486930a76 0x2c48581830002) (w 0x19e0a1811900ea 0x4d62e680290b91 0x19c486845d037d 0x19e03a800b0286))) (q (q (w 0x2a5446e84ad1229 0x245c48386930a76 0x24520a1c18304b6 0xc044e68a030cb2) (w 0x9ec349853b0d42 0x50c0c185f3122e 0x246410488910b02 0xe94534821b104e)) (q (w 0x94c08c806703ae 0x424672406780ea 0xfec00f86108233 0x44848253121e) (w 0x241c29285071222 0x33e403c86108287 0x241c3068143152a 0x169463e8c0b0a4a)))) (q (q (q (w 0x242426f89c50f72 0x45dd87ef0ff2 0x9448683010d3e 0x199a0a1c12b1166) (w 0x4643f681bf8106 0x18d212dc26b0be6 0x1e41f48a9500e6 0x1ce12d826b019a)) (q (w 0x243c2f28aed1231 0x1c0c10188911382 0x212c35f826a84b7 0x1cc014890b04b6) (w 0x24243d889c513ba 0xa614e8ce909b2 0x149429981191211 0x6fc3f6890b0052))) (q (q (w 0xa60c189170be6 0xa403c8a950199 0x80c4488219121a 0x14cc26c829c8053) (w 0xa540bd834480e7 0x8fc11c87ed0b82 0x22cc127892b04a6 0x2424039890a8233)) (q (w 0x245c01481190362 0x243410188910306 0x158c48a40298432 0x64c34f81430ff2) (w 0x15f409589170d26 0x2a4a08cc90b0306 0xc1406d4143822a 0x28c452d417b8436))))) (q (q (q (q (w 0x160453c419390de 0x6fe08d85b68363 0x16940fc81ed02b9 0x1a4c34f87f90f72) (w 0x29241a9839284b7 0x1b3c63782bf12e2 0xa363a0875b0d42 0xf0a009c0130241)) (q (w 0x1a4c58141219256 0x14ec34d8176853b 0x82467141778d42 0xdc23583f2868b) (w 0xb402687a0806f 0x11cc0d6435381c6 0x4f409b87a0835b 0xcfc150848e876f))) (q (q (w 0xf4e0f98c828543 0x141c280868d1755 0x1efa1f9ca7b138a 0x8bc46d443181ce) (w 0x113e19b8860886f 0x119e2e088e915ad 0x215a235c8691099 0x227a238c855007e)) (q (w 0x1de2239c83503ca 0xbda240c4db0a56 0xcec0ad42f78216 0x8bc16a88da82b7) (w 0x18bc30385dc85ab 0x8be11788db0462 0x121612e8335116d 0x241608455198d)))) (q (q (q (w 0x1fe457987f11392 0x13fa243c6930d3e 0xf8421b44898bce 0x6fe08e81be87c3) (w 0x31ea17bc11705ed 0x1b641e0448b86da 0x2ae38080aa8783 0x34ea247c3990df5)) (q (w 0xe6423344a38d36 0x12ae1048b3c88cf 0xb42257c6d50fc5 0x184c0ad42d18542) (w 0x12ee30a867a82b7 0x4ba1c1c5f70705 0x1434112412f87a2 0xb1e04182c6844b))) (q (q (w 0xa3204ac1d90129 0xb1405e41d9985e 0x241a05ec0db01a6 0x17ec4cc4125824a) (w 0x23643e1428d92ca 0x243c65b8a3d047a 0xb162f981250bf6 0x21bc093821517e9)) (q (w 0x245c26c85bf060e 0xc1e4488919007e 0x344c1b3807903d5 0xb1419a826e83d7) (w 0x23641ec42c5865a 0xd9e51e8cb7047a 0xd9c46c88bd0861 0xc1c51e8cb7047a))))))) (q (q (q (q (q (q (w 0x97419685f3197e 0x15c1628335074a 0x7ac42043078002 0x2741a388650b5a) (w 0x17cc43a842101d6 0xcd41d2825d00ae 0xb14183886302a6 0x136434a803f066a)) (q (w 0x214a0f5c0570002 0x2742fd86d91766 0x190c47482cd10b6 0x9d418e884719b6) (w 0x213466d823d0c86 0x15c00085f3108e 0x2ec418e42c583d6 0x17cc66d864304ea))) (q (q (w 0x3592166c057047a 0xc1e34a85411692 0xc1c1bc82ed056d 0x1a84210817d068e) (w 0x42f9803f125e 0xf8416642b7847a 0x42f982b7059b 0xade16281eb00ae)) (q (w 0x17cc15b82cd1261 0xade0f580570002 0x187c03042c59712 0x9442988411a0e) (w 0x1a842fd86d90602 0xcc4431885b013a 0xadc26c803f00a6 0x15c00085f307c2)))) (q (q (q (w 0x7ac15b8b7b058a 0x281c2c6893080c3 0xfd44fe816901d6 0xf6c1f68419126a) (w 0x37c48f8a2501ea 0x5f449386570bf6 0x15c00085f30b36 0x37e0f588b700c2)) (q (w 0x3d611c839d0e45 0xf2c16884c70b82 0x87c36c83010792 0x3bc02b85f307c2) (w 0x22c287814882fb 0x87c1f0817d0782 0x138402b806101be 0x18600085f3007e))) (q (q (w 0x37e47e86011351 0x26620a4c08b03a9 0x20c0ea417d8bea 0x218c07b891683d7) (w 0x5f60be89a8856f 0x982162c62918dd 0x21d415b42618b06 0x17ec43f42b781d6)) (q (w 0x4421842cd90ee 0x259430288fc8023 0x25b42fe88ee85a3 0xa161428bcc85db) (w 0xcec0c884810549 0x2b6421587b302b6 0x2ec5d286450c8e 0x1a8441588950a66))))) (q (q (q (q (w 0xa7416d82a48323 0x272435085890b06 0xb6e3f789dd0fe2 0x248a183c13b1879) (w 0x12ea1b3c92100c2 0x2e0415f865b08ee 0xde65be8c6f0b46 0xe7601f805512d9)) (q (w 0xf4623b847518dd 0xa521f6c23f1639 0x2fea20cca631782 0x2af223ac087022e) (w 0x11de25681e70afa 0xd1c25ec53b166d 0x131e6298b5710fe 0x11ec14d833b0975))) (q (q (w 0x273462e8ad9057e 0x1a842bd8191112a 0x43c61e41918a66 0x7740f3887f106e) (w 0x287225dc98703ae 0x14cc25d8191179e 0x1a8434984c712da 0xc444a1839d1332)) (q (w 0x261c4cd857b074a 0x25d403089828323 0x2040b244bb8a16 0x131e2a4865e82cb) (w 0x8f466d864304e9 0x1a5c11e89168993 0x78c58883c2899f 0x19a467c44d383ae)))) (q (q (q (w 0x20f445483491752 0x75c0fb81e30792 0xe6412789ed0602 0x135630484c88693) (w 0x51419b82b7015d 0x221c6a58916856f 0x14d419b8331015e 0xadc19a8c69125e)) (q (w 0x1844c784d90af6 0x24aa15bc9ad0d2a 0xcdc05784d30692 0x7dc41e88df060a) (w 0x7b444381f9125e 0xd26030898f056e 0xd2436d802101bd 0x7e40f6892f110e))) (q (q (w 0x263c46f82b703ae 0x2010c00100c2 0x23643d240df82fa 0x245c51e8cb7047a) (w 0x26642fe88fd065a 0x8443180010be6 0x245c6a08c6883f3 0xade29a879b03ba)) (q (w 0x221c15b83cf1151 0xd2646f8301004e 0xf3e47e85fd1331 0x37c0fc892f0692) (w 0x218c000869509b2 0x263c4d6857b0042 0xf3c00040df80c2 0x136415b88a883f3)))))) (q (q (q (q (q (w 0x263c4d6857b0d2a 0x10b215bc1f900c2 0x5ec13e89650552 0x349c0428499081e) (w 0x28440f887b3107a 0xd1407582c918d2 0x26e41fa8127056e 0x1a5426c84e11636)) (q (w 0x26b42bd80010be6 0x1b7c0fc86db0602 0x14d4010886301be 0xade030898f110e) (w 0x20f416e823b00b9 0x7740f88ce31152 0x2b6c48b80eb03ae 0x28443d88ae30592))) (q (q (w 0x221c15b8797138a 0x42f984d909c2 0x7e44c789ad0af6 0x218c03080df0dbe) (w 0xa4c676405d8042 0x17cc20581370f4a 0xc0400084e119c6 0x17410981f90db6)) (q (w 0x8443180df0dbe 0x246c3d242b780c2 0xadc08681010526 0x1b6c18080010be6) (w 0x18406f86df03f2 0x8602e802110c6 0x16ba02ec869125d 0xa1414a40818102)))) (q (q (q (w 0x3a452582a70682 0x7e625d8b6c81bf 0x242142c04f0655 0xec414287a502a2) (w 0x844ba831f0e1a 0x2460b3821b02d2 0xb44142c5b51331 0x20f40348ccd03ae)) (q (w 0x14344b288fd0436 0x15f401089750122 0x7e44c782091152 0x15ec142429590ea) (w 0x20f466681f1135a 0xa1602f82d112ca 0x66c396846d01ad 0x104c20a83db0932))) (q (q (w 0x92416587c90ee2 0x1b6c4cc832b07f2 0x26b424784670af6 0x17c168896511be) (w 0x1e945258b7705de 0x58c142806f00f6 0x25d4048850d052a 0x21d40fc898f0042)) (q (w 0x1c344ba4091910e 0x35e04886c70042 0x7e6497887510d1 0x1e9202ec71300b9) (w 0x218a142c07b00de 0x339214ac8fd066e 0x2ddc18e42b78a9e 0x45c43a80568593))))) (q (q (q (q (w 0x50c36342cb931e 0x50e08b816702da 0x45c0b48c4f0101 0x292c0d280de8103) (w 0x2444c140df85e6 0x24608b81430426 0x45c45a829302d1 0x260c3fa85b4834b)) (q (w 0xa1462c8999199a 0x5a4048805f01be 0x237c0408965034a 0x50c0eb82cb022e) (w 0x20451e86c68103 0x5a2048c13b0103 0x204104811700ba 0x21a202ec0910286))) (q (q (w 0x4c43f7869f099e 0x25944d68999051a 0x24bc5ce89830a1a 0x1765f9805d0596) (w 0x260c02e80d703f1 0x844c1405d822e 0x17602e808192ea 0x27b43d2804d0769)) (q (w 0x35e2fe897a8123 0x15cc21c849d062d 0x5b206fcd0f0af2 0x63c0ae41438222) (w 0x14a424b85a5175a 0x15ec3fc87b914ee 0x696066869e831f 0x168c465853b1461)))) (q (q (q (w 0x193a0fcc7f90f72 0x127c3a087d705f6 0xaf40fc81ad094e 0x1f2434684dd118e) (w 0x24244818911135e 0x1fbc53d89c507f2 0xfca0fcc69314fe 0x127c3bd8727066e)) (q (w 0x141c26e814b035a 0x2bcc3dc8469135e 0x1fbc3fc89c514f6 0x17ec481891114fe) (w 0x245c34983f91096 0x1cec64a414b8306 0x17ec2438649168e 0x137c26e868907f2))) (q (q (w 0xa4e10d8aa0850b 0xe340f4858115b1 0xe9c2f28894857b 0x1a5453f42cb8af6) (w 0x7a4165891885a3 0xfbc0308021121a 0x1384487890b0306 0x243c2fa83ee85bb)) (q (w 0x34ac61c42ef89c2 0x36c13e82810552 0x13345998303015a 0x242a103c08b040e) (w 0x209c0fd89190596 0x245c65f890d040e 0x9ac2fe818311ca 0xbbc48a80630be6)))))))) (q (q (q (q (q (q (w 0x18e16e8891121e 0x54a103c6330611 0xb8c413406380c6 0x1174483844d1096) (w 0x172c09a821d03a2 0x24244858555040a 0xb6c1c4838283a3 0x1a4c53f83a30fde)) (q (w 0x4d41058152840b 0x24f410289070a12 0x245c485890303a2 0x2d8209ac9090306) (w 0x243c09a8571149a 0x245448b86a10d26 0xe940c186dd019a 0x334c4f881a4826b))) (q (q (w 0x2df20e8c91d0d26 0x4d4448838d0b1a 0x242c06681d1121a 0x242209ac183122e) (w 0x54c2658063053e 0x245c349869f04d6 0x5941f841d18306 0x7fc484850d0326)) (q (w 0x114142416590de 0x1fbc4e287c915a2 0x9ac4758a7f0ffe 0x22442598165120e) (w 0xcd4425890f0f8a 0xf4c43789111206 0x1a84349890b0af6 0x18c4848183122e)))) (q (q (q (w 0x21a409c826a8327 0x60c48b86930d3e 0x27740c98c6e8273 0xf4c51881390fde) (w 0x242c19a857b1096 0x60c48b86a10d26 0x10d209cc0631212 0x21bc2aa81530a16)) (q (w 0x18c4848139121a 0x8161d287028327 0x814425850b1549 0x64c1aa8ae70a4a) (w 0x7443f889c90d26 0x245c09a8139121a 0x87603189090306 0x132c12c81fd120d))) (q (q (w 0x8744eb85c70932 0x142c10584f307b6 0x2b9c29282051096 0x1f14448819306aa) (w 0x1fe44e489dd15e6 0x24340e887f10fde 0x1a4c48581350272 0x18c4848183122e)) (q (w 0x1ffc54f8906826b 0x251444881150b1a 0x242c487813b0a16 0x24240c189170d26) (w 0x54c09a812700c6 0x209429282bc8273 0x21bc48389ef1122 0xf4c3ff813b128a))))) (q (q (q (q (w 0x243419a857b1096 0x1a8409a81270272 0x242c0c189170d26 0x18e0318909121e) (w 0x242443784b302c9 0x11426f8132826b 0x10e43e489af0e2a 0x1164e2849f0b42)) (q (w 0x1eb2031c0631231 0x1ab2099ca7f175e 0x4e629b85a308aa 0x7744f7818502a9) (w 0x169442581d703ce 0xa3a0aac57d19d2 0x24042868d09128a 0x9ac0fc416580c6))) (q (q (w 0x24244378165120e 0x243c29285330a76 0x24620b2c183122e 0x60c48b890f05f6) (w 0x251452a87ec8327 0x23941808067075a 0x61400085fd019a 0x209c437819302aa)) (q (w 0x12640eb81e703ba 0x243c0b285a30b4a 0x19e2be80631202 0x2a5402681bf19c9) (w 0xd8c4958419049e 0xfa439185c10786 0x18c48088b30602 0x212c09587ff120e)))) (q (q (q (w 0x60c48b8693121e 0xfcc04480d482ab 0x11dc3f7872b104e 0x245406681a501be) (w 0x2f8c481891102aa 0x1494039890919f6 0x241c0f185a90932 0x15f4487812b0ffe)) (q (w 0x33a429d886f0d26 0x60c48b80671096 0x209c014811880e7 0x241c4378073042e) (w 0x4ac67487ff0a76 0x19c4258cfb03c6 0x15f40318901121e 0xa60c189170d26))) (q (q (w 0x242426c82c51231 0x245c2cd88b3044a 0x243c2fe88e50306 0x1ce26680b280cf) (w 0x27042f28cd31231 0x1a7c48380671096 0x27144ee8a7714fe 0x1a4c01487b10f6a)) (q (w 0x243c2be8183122e 0x11a448540299216 0x1d8c07940b38b4a 0x24442ce80fe81ab) (w 0x23ac00480011206 0x17ec3fc8af30812 0x5940a54009921e 0x243c485800901bf)))))) (q (q (q (w 0x263fc87b90166 0x137402281450295 0x168c4d787ff035a 0x271401489031222) (w 0x1fe43dc87ef14f6 0x242c004890f0bf6 0x11a40c189170d26 0x37c48540459216)) (q (w 0x243c00480450b3e 0x11609d81348013 0x2ce18284cd112d 0x7c3f68a5319f5) (w 0x21bc25980631202 0x14ec29980451212 0x37e4838183122e 0x14043448c871231))) (q (q (w 0x37c37983fb0872 0x240c488835106d2 0x1fbc4ee89c5121e 0x11442585290a6e) (w 0x14ec01488910a66 0x244838183122e 0x9840c7400988d2 0x1a8409c86b103b2)) (q (w 0x243c481891107a2 0x1fc44e4802900c6 0x1a4c3f789dd138a 0x1ee42d18183122e) (w 0x2423489190ff2 0x99216 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,16980385985),(2,548888),(3,704577),(4,207270022225972),(8,8855419053362740609158),(9,810733705035423879),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,138546787311701),(18,1085491218207752349),(19,9445602253386978402457),(20,98962556485663),(21,67),(25,12148088893),(27,116561655931021),(30,1062977067489263784),(31,16979255381),(33,109964048269365),(37,58337607564905675761115289),(40,8560262142083443753095),(41,70125999441775354083729460),(42,16980287575),(43,1843368),(46,138550613057660),(48,15100207189),(49,12080128052),(51,63477573880520484902223923759255576628),(53,10884056434532395089986),(54,1013428674085724308),(56,123156577845344),(57,8892290020762841325713),(64,16913170556),(71,5192893616968946733665959965696136),(72,5111645118174578288288807194230908),(73,99140477236297311950782472),(74,386578382959305066761281567924922548912145),(75,56630687998025),(78,131951596740632),(79,13577884560991651110985),(82,1153027619224281241),(85,1139543209829376169),(87,1376296),(89,72845197092181738700021895),(90,8301967165713808564359),(91,1843241),(92,1711436585126035516),(93,37782510954693660795731988),(94,515045321926098099812703469702),(95,684627416702812213),(96,38387674926353516323389527),(97,8855342471824217809008),(98,623994323909180582197724250245),(99,68628656699508942316479973387907293254),(100,1153054009516957872),(101,5903665252851260727429),(102,131953475788852),(106,983023526947101451548082380870),(107,7047135273),(110,1085498915863208110),(112,1085491218207809695),(114,9445602249538553487505),(115,80273342496881),(118,1013420427815624839),(119,16107765865),(122,4888635182738876600592954618618009),(124,87421308928126),(144,58337681351883070110957725),(145,954848893044170887),(146,7379458821940532805684),(148,105563317248024),(150,1139543209829343394),(151,119998505593084561550729220),(152,124826276816636177120157769),(153,4280108543696494469142),(156,940940819941250617650820399181),(161,7969952794534623781000),(163,262462633281657466569179332624),(164,7416460411876467294361),(168,117111478493331),(169,12080840769),(171,106389641527147773230243913),(173,32945590051500394952376348),(174,21104030021520125426925098216477589532),(176,851250156950847580),(184,14093884489946221633567),(186,1139521218791415944),(187,38388006895683748143300637),(189,72845455346594921403482248),(190,138554572243049),(192,986392784616775839),(193,16980017204),(195,6235720159176139391109),(196,7969952794534355320979),(199,513166913346796723028195846615573610364980),(200,554655474949057256908550496287),(202,869283245211238424),(203,13490266245),(204,869294245563089044),(205,990909029164687513),(208,127557644492933),(209,38388006850642804537008153),(210,1693485413367185460),(211,66800826099900788803485832),(213,689131017068421206),(215,7084410011350776119444),(216,38387674926349666018910237),(221,9335097453522061697177),(222,1085478022457639057),(224,1139530566720929996),(226,389300641935232441916208542080267184160785),(227,139101106503744),(228,761192459464155222),(230,12986944727637813633041),(233,864777999537676313),(234,7416460411876467294344),(239,10201251893),(240,105560096284736),(245,7416460411876467294341),(250,4685981958111478079561),(259,8892402614600339923113),(262,8855396506223854534768),(263,72846525433422369961312392),(274,8265100722254770356377),(275,14130958122079407104098),(276,12618144960200965808201),(277,7969754636150751002757),(278,77380144799410672119259281),(279,16980189347),(283,108203546882508916916019270),(288,37782326446705681499455508),(289,109964048539712),(290,139103254085719),(291,810742502202318980),(293,139104395534500),(294,1324083581899038726),(296,76471679385110996365615254),(299,1062977070039736526),(301,2576175536713955068365877486714905),(302,12886237208),(303,115465033918169381509677135),(308,13422805097),(311,109961364185112),(312,7121298999746992775313),(319,1139531116745236676),(320,4706034071859284608583636526178440),(321,1769972931565568044),(323,4612154443371874058260),(324,11073994836),(325,8892375584755768672420),(326,138551887888489),(328,10939588632),(329,7969898769480768733329),(330,138549740634236),(334,1711437685778645052),(336,105016045478050),(337,7121298999746992791705),(338,309519165997544756919495245870),(339,12148121748),(342,1013427027301343385),(347,986405429872664724),(348,2271892347914856037619194541916176),(349,9445746381769663594653),(352,1711437685778645084),(354,7748727257969816233773376708730962),(355,623994323909311215177777356933),(356,869294245563105404),(358,109961632620572),(359,940937193163764750515459170377),(360,206715098931273),(362,14295834787),(364,38387453524888386133024797),(367,4686036008454704660574),(368,945896811412547764048678862926),(371,68629144009654251201440942259461283910),(373,1134976381840236629),(374,116559507693652),(379,959366236432547864),(380,132504104542371),(381,4686036001307006525513),(387,67707668038569848455987345),(389,8855504620655411175605),(390,8560262138234817020038),(391,123705326903431),(393,9445818464104860688529),(396,12987070831176427577376),(402,108202919607636519171989542),(403,1085487370991116421),(414,12986944727638753157151),(425,954846144130785364),(430,15237582624165011775561),(431,8377046200789189599088324385628230),(432,869291495843684413),(435,123709286776896),(437,9445818447612454764713),(441,477901681024119832446497931414),(444,285878490688016075621146067464590368729159322118340652),(445,959356339216719933),(446,117110136397852),(447,66498779238544706290983045),(448,62870046294220767264604295),(459,869299742987010207),(462,16979378263),(463,314474553190503132176749076500),(465,4685981958111276752969),(468,1540298698364862486),(469,7379508363184359145493),(471,124826276857169123925016614),(475,954847243776589908),(476,7969754636151019479173),(477,1335320),(479,124825649627337670324174870),(480,8892344063958034227353),(486,815235655193903188),(488,1720444885033164879),(490,900804048248143944),(491,887298196832829572),(492,896305396087570564),(494,84122774044758),(495,12080611380),(496,127556302217379),(497,64382531833381105919860829),(498,815235655193903190),(502,127557644394629),(505,1022627332334852472087108960296),(509,262474421489161483201370275844),(511,3991981770931012347563009191532153602413232134),(512,5829734134426754580512),(514,13826064583),(515,13826056326),(517,9482671395114474217607),(518,999905231423922329),(524,8892186429723128381590),(527,4612154446119847567377),(528,12617949353),(531,1135030266232430748),(533,314474553190431071833931874336),(536,131951194325124),(539,1966243),(540,15053020595190753755202),(542,923326993851793540),(544,702630816807034901),(545,932334193106534532),(547,124826276812127629019258942),(548,986377388634980484),(549,1376281),(551,131951596797993),(552,38388006981262589846937662),(553,77378373745318368619258013),(559,12147990661),(562,72845197011121893276901521),(563,106115691356322),(565,105564391800856),(567,1153027620096696473),(568,139102449238040),(569,8264852992934283845665),(570,7859218298441911443601),(571,35063018201412597824348177),(572,60452526669360484243980304),(574,127556839186565),(576,15385147559110341468186),(577,58337681405932862709162129),(578,1573027),(579,4686036001855420047430),(580,16107503721),(581,106115020202153),(582,14966907014),(587,15495837029652341907482),(589,633898146602654643769671286958),(590,123314603042287727034376258),(593,1711436585125765173),(597,972883633055670408),(599,139104395731132),(601,117108659953811),(606,309521886338924840860153798685),(607,5756068777312087449624),(611,123709756711113),(612,8560158544446459527330),(618,8892199937773231456418),(625,1376309),(627,1531274456545656852),(629,8560158547195238596744),(630,1842030525603495980),(656,51082871952001188873076752),(659,11275321369),(662,14020088513050473570349),(664,14020088513050138124341),(671,15385147560759206117436),(691,8892235973167319941255),(709,77380144830928721678827695),(723,14056855885013754445856),(732,123156577460320),(733,12987016787982039638033),(734,29319845718422569682706454),(736,106115691282594),(738,92369178140696),(744,104464746012807),(747,9482707447554684715196),(756,11275321449),(785,869283249036443676),(789,1639371844329504812),(790,4228177943),(795,1540300897656692758),(801,869296994543542434),(807,13503584177088541343790),(808,8265100695865148883040),(810,16040706222),(825,8301994206003068993669),(850,131951596798005),(852,8892235973167320187033),(858,11275534389),(860,9335137974920974426265),(863,959381083329470617),(866,8301994210403799998597),(868,7969808679346279424133),(886,1751958533056086060),(887,5192893613643810465444967877189801),(892,314471832406338143370275766292),(894,1013430876733087897),(895,8892344059559182352544),(898,8818588621107931717828),(902,14295670917),(907,6641530511650326749316),(908,3547417),(910,3547421),(911,3547423),(912,9335137974920974377105),(913,132504305901737),(917,3350823),(920,66498779297087648256393244),(921,14499618272979467206722),(922,1783483730447679532),(923,106114013454489),(928,14942340130748496445506),(929,1085491219550249096),(933,120960574890137),(934,990909029500231833),(935,3252537),(957,14610298737421724516418),(958,2990417),(960,14020097521897922011165),(962,2271892346101135253292025345753104),(963,900800198816596040),(968,314474552673922235021151223861),(970,29319919527919614859411478),(976,954843394345042004),(977,864771401797632064),(978,1134987379439861884),(988,3514721),(989,103366240968837),(992,80273342496854),(993,80273342496870),(1001,3006791),(1002,684627416702812184),(1012,1008886589873487968),(1014,810728206269186100),(1017,12544348966810663952413),(1022,657604719426961424),(1023,4280108547545120710678),(1025,3481969),(1034,1135039063063625924),(1041,563007134200651836),(1046,972888031169290375),(1058,1720444882952609823),(1076,1376321),(1082,12148088980),(1093,38388006895683748747452445),(1098,38388006954232195318456352),(1112,13423149161),(1116,309520072249205632218578780192),(1117,711647912471830561),(1121,8892344063958369992857),(1125,933473288400235097203642277958),(1134,4280113052794351124512),(1140,869298644079460514),(1141,900818887359651892),(1166,1080962875139153972),(1173,869298643609600157),(1178,574469467638996422422275620996),(1189,981897982155882520),(1192,9445872482559229968544),(1208,1720444882952626235),(1215,9445602257235269124253),(1221,9445818439364506828960),(1231,9445818439364976591008),(1235,1139516821281816738),(1241,1153027619224289430),(1242,99517413433477),(1243,1720444885033271358),(1244,1540282755446382614),(1250,3383639),(1252,3416445),(1254,309521886338974382107604516896),(1255,58337681405923517195878537),(1258,544759509646406076895413289100),(1260,1139514621721690274),(1262,3383679),(1263,3137917),(1264,314474553190408551085338230815),(1265,689133764974657566),(1270,106114617516182),(1275,1013429776953188487),(1276,2271904730338006202848682145497134),(1277,869283249036984350),(1279,37782510954692559136620573),(1281,38387896273767753061204000),(1284,977365238222061640),(1288,3416405),(1291,139104396050628),(1293,129755862565033),(1296,4686036001856762118173),(1297,9445818439365111021737),(1303,57429843203460139597349006),(1304,689132662241525788),(1309,7379386762146062336052),(1310,12147957893),(1314,8855126288044705611828),(1316,262470492037476332793191841836),(1317,117110606307475),(1320,104464947290247),(1321,106114214781063),(1323,7305671843998910709895),(1324,9445602259984048185489),(1326,1085473625552068770),(1330,3514709),(1331,9297843613625530097688),(1333,725163659089330240),(1334,8892375584755768656008),(1335,725165861937872960),(1336,1139543209829220512),(1337,725163654659670032),(1339,3449209),(1341,3383655),(1343,206715971493961),(1348,9445818439363231744157),(1349,8560158544446727987336),(1350,9445818439365110866080),(1352,711649014467035166),(1354,8892235973167320187016),(1357,10603995231),(1359,118761551634580),(1364,12986944727638283100177),(1365,7969714102104837128325),(1367,127557644656804),(1368,5213094309532466471032427897823368),(1370,720663361822556296),(1372,117110136447129),(1375,99136086640987943144570948),(1376,262470492258846274375257702404),(1380,117111142907997),(1381,711654512695975969),(1382,309521886338924840862301519904),(1383,309521886338924839761984585760),(1388,38387896215219308503482400),(1393,12544222866021097578525),(1395,14020097521899197399100),(1396,309520072655047512638869700640),(1399,38386973855493775927328800),(1400,114852565098911132782436397),(1401,3514697),(1405,3121493),(1407,8892402627796626964589),(1408,114852565098911131373248581),(1410,277331515939624790701357154348),(1414,864776896871931929),(1417,869298093987987615),(1426,981897982155816976),(1427,120960776315081),(1428,92365487071272),(1429,716158662482231443),(1431,4686035998005518393373),(1437,7084252354570109820981),(1445,4280153585191131619360),(1447,927845987111796879),(1448,13208364209916567248966),(1451,117110606307481),(1453,38388006841633956014825492),(1454,12617949317),(1455,8301940144115842990225),(1456,14093884496544566927454),(1457,14093884498193834369118),(1459,972894630655205529),(1460,12544348967910376710164),(1463,16913170549),(1466,103366240952467),(1468,7822131103828367581207),(1470,572025879132880958),(1471,14093884498193834369086),(1473,6235715653377287422097),(1479,114852565098911130903347229),(1484,99136086640987943144554504),(1486,117110136406169),(1487,972865490711134341),(1489,972865490711117959),(1494,572025879132864572),(1496,7121294492298605027490),(1504,16174653609),(1505,855787295844065437),(1509,972864940955279495),(1511,14227914835),(1513,1720444885033402430),(1516,1067447680156934276),(1517,72845197015620544095158408),(1518,7822131125819338842196),(1525,7969952794534355206277),(1526,139101174407316),(1527,14093884498192089202719),(1528,113260906021007),(1529,106115020071065),(1530,1013420427815624854),(1531,38388006895683750760792096),(1536,2576153251072795879983591515750420),(1540,65289669037080275546341511),(1541,12986944728737324982289),(1545,21104030009139818081447655068085469228),(1548,1711506404651393084),(1551,14020088509750529450013),(1554,16175145185),(1556,869298644079050780),(1557,139101174407332),(1563,72846340826363998915141768),(1564,108312969494662),(1565,4686036001856762134559),(1566,67707668038566549719777425),(1567,12027736547755672788998),(1568,1720444884026400827),(1570,2576128491667288936085707345477676),(1571,277331515939624790701357154365),(1572,119860593524822),(1577,117110941851805),(1582,314474553190431071832119705631),(1585,106115020120092),(1586,972894630655205523),(1590,711638567697113118),(1592,1139527816666587289),(1600,117111478493332),(1603,14093884496543895789647),(1604,972894630990749849),(1606,139100368904345),(1612,12986944728738130567197),(1613,262463237744553761983627837444),(1620,7969898762884168753285),(1626,972894630990520453),(1627,99517144965267),(1632,117110136447109),(1633,64382531833391551414771816),(1634,64382531684758469925994556),(1640,9445746381771072995481),(1641,14093884498193632993367),(1643,102763306875732796166021140),(1645,106115422920873),(1649,67707668079102794858152084),(1650,120960574890132),(1654,1044931881915711621),(1660,1044931881915957381),(1667,77380144848953015792959657),(1676,123155503644725),(1679,8264848494286016135264),(1681,972865490711109768),(1683,12987079838376689066064),(1691,111225344855152481960271920),(1697,1013398437112578076),(1698,933444573054567718107344601165),(1699,14905541226988472623148),(1701,106115020169373),(1703,105014904504479),(1706,12885934133),(1707,77380144857960215047700649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611506 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c0d2869307bd 0x37e0418cec808b 0x27144ee80671095 0x1ac4566880103da) (w 0xd1c495886f0a76 0x10645e0817f06e6 0x37c3f6813f13da 0x1a84180890b0af6)) (q (w 0xe6c4598045122a 0x294c2f98a7f120e 0x1a4c34f85fd11ca 0x243c0048183122e) (w 0x18c48080291122 0x309402940099232 0x242c03189011232 0x31a014c009121a))) (q (q (w 0x1fbc53d8919123a 0x243c48588eb0d3e 0x243400189170d26 0x245403189010012) (w 0x14a014c029019a 0x2448689190c16 0x242c01480631202 0x26004890d00ae)) (q (w 0x118415983b306d5 0x8e439180f5006e 0x2f62014c3010c66 0xa640a340378562) (w 0x1f02022c6610cca 0x175a029cc3d0206 0x23a401b81a70166 0x9541c080ad0a22)))) (q (q (q (w 0x44c0d587c102d6 0x4ec183832b0206 0x18e4648a590736 0x14a033cab111d1) (w 0x22743648bcb13c6 0x20cc031889c80a7 0x7c40ee849910ae 0x168c49181d703da)) (q (w 0x13843dc8c990b4a 0x2ce4bc887b0a6a 0x82423a818d00c5 0x3360c0848280c7) (w 0x34405180350bbd 0xdb41de830b0162 0x232452c820911d2 0x108c624839b019a))) (q (q (w 0x133425c841d098a 0x21c464818d00c6 0x82423a81b300a6 0x6a40bc8482806b) (w 0x278c4da8099072e 0x21ec1b7810f187a 0x11d40d988c9006a 0x32a44f140358412)) (q (w 0x8240d98b5f0a1e 0x17d44bd4035806a 0x18e1b884ae80a7 0x8f430481c904f9) (w 0x15a058c301196e 0x23a400440cd951a 0x37e26586ee81a3 0x2c02079c3710011))))) (q (q (q (q (w 0x42c04840ff88b2 0x190c43a8cc10592 0x15411e88df19b6 0x46602e82948123) (w 0x4ae43c85331851 0x4ac29d853512e9 0x4d602a89588257 0x2b3a0a3c23716c1)) (q (w 0x1a641ac8ae30d12 0x14cc2d587b31422 0xdc409683ca8297 0x22143c089aa82ab) (w 0x5fe24d867e82cb 0x19da0c0c57b0175 0x23a06ec67f01ba 0xc0433f80dd084a))) (q (q (w 0xafc0238c9a811f 0x3f456c83570696 0x10ac44a879501e2 0x15ec0c08aef0d42) (w 0x37629984d90d3a 0x4ac21586850f29 0x15ec040834706de 0x15401f897281e3)) (q (w 0x4ae201842881fb 0x30e061843703a9 0x44b98a451901 0x10dc0a489810912) (w 0x113c47d41838012 0x64e5d884c8830b 0x10dc0c284210c16 0x258c0048183034b)))) (q (q (q (w 0x820d3c4e30307 0x260407e857d0176 0x22140eb898d01f6 0x10dc11240bb8426) (w 0x69c35280bb12e6 0x138a05dc9630306 0x1b6c5978885004e 0x3f44d4898d086e)) (q (w 0xcc443089ab1302 0x23a423383c6804f 0x260407e86db1366 0x6944b14183886e) (w 0x4dc51e8430834b 0x240c181a5027a 0x59a013c0bb004e 0x2ee286882d041a))) (q (q (w 0x10c20b2c10102c9 0x29944048165032e 0x338c52980eb19ae 0x1a5c07e89a9131a) (w 0x2ec4b981830012 0x138c09d82091302 0x82409d81830012 0x596244800081fb)) (q (w 0x10820c1c0fd0309 0xcc421b800911d2 0x65e1988008830b 0x21840c189ed0309) (w 0x25ca0c1c8a701fa 0x65c061870d02ca 0x4fc4c0843110c2 0x229c07e81830282)))))) (q (q (q (q (q (w 0x73c24981ca81fb 0x258c01380fc8283 0x3f60718a9e804f 0x10c20c1c60b058d) (w 0x25cc05d86c5026e 0x87c076898100c2 0x30e07e80c28177 0x664129810b0861)) (q (w 0x170406189ed0656 0x1844b985090916 0x240f58981086e 0x2ec43080570662) (w 0x2ee21b8963004e 0x215a061c06116f1 0x25da07ec85500c2 0x21e20c2c98500c2))) (q (q (w 0xcaa0ccc87b00c2 0x1c12027c04f009a 0x1834265850907d2 0x1b6402b83011aae) (w 0x30c2a08968834b 0x1c644e4814d0582 0x1a8436688191022 0x17c0758185070e)) (q (w 0xabc545831b1446 0x20430f80e10556 0x1b6415d81990006 0x30e1f086ff03ae) (w 0x336c26483290831 0xcc400480c30b82 0x341c31e81a501fa 0x18341e083e11aae)))) (q (q (q (w 0x2ec36c80570602 0x38630683e08187 0x5364bd806112d9 0x240d2c33110a5) (w 0x23a42e08a22834f 0x27b419880090916 0xca426a41ab9182 0x15c0d581971182)) (q (w 0x65e10f88530db2 0x1b640cb898b034d 0x69e06188c10176 0x59c082830f0f0d) (w 0x7140938b9f02d6 0x150c38f822d105e 0x26dc4f088190a4a 0xa5c44c89670b1a))) (q (q (w 0x24cc1c385c10736 0xc4b2869312be 0x21dc2cd84e11412 0x23044cf8347004a) (w 0x65c0d380cd0db2 0x30c05d86d912b2 0x255c0308958804b 0x172012c0c3004a)) (q (w 0x3ac1d586a117da 0x259c2c08c0115b2 0xf1444c81d7070e 0x14d434a846f0796) (w 0x118407a40c390ee 0xa1c2f9867f0e46 0x259400483ab09c6 0xd1c1ba836d055e))))) (q (q (q (q (w 0x14d427082fd0186 0x16044b340c390ee 0x75c10489ff1132 0x21dc00484e3151a) (w 0x33646080c30b82 0x82444c8c5d12cd 0x2304066898b03ae 0xd1c43b85350d2a)) (q (w 0x259401f8958819b 0x44ac40cd819a 0x17040668a231162 0x16f2061c8c10186) (w 0xd6414340cd89b2 0x2b8c57d878081eb 0x426c88b1024a 0x1b544b2896712b2))) (q (q (w 0x338a061c8770186 0xee41ea87870202 0x42f988b10816 0x84c27089590a22) (w 0xde40da8480824b 0x2df44b885a50272 0x1fbc4ee86a10b02 0xb0414d87f90f72)) (q (w 0x1a5434f87f11392 0x49454441978a66 0x23044ad80c30426 0x2592061c0250176) (w 0x82444c8135165e 0x256c4b3821310ee 0x259429d8400824b 0x2455c8c711162)))) (q (q (q (w 0x8241098877024a 0x4964ab895b03ae 0x259c43b83471441 0x2ae46298b571162) (w 0x25944ab895b0012 0xfea09ac8c114e2 0x2a6c283850309be 0xf5409d801f12b2)) (q (w 0x4d20d3c95f024e 0x94061812509c6 0x27b449541358176 0x14a44e28877034e) (w 0x2eb43f785370a76 0x259c34988c10d3e 0xf5420c41a7868e 0x14ec43b836307da))) (q (q (w 0x45405141ab9182 0x2d3c23c808502f6 0x21dc0a081cb03e2 0x106444c892b0682) (w 0x49c0db863113da 0x12642838679040e 0x26dc693863d0bca 0x27144ee87b919a6)) (q (w 0x1ac421588011012 0x15ec0d385f30356 0x25741e1834712b2 0x259c35083010d26) (w 0x69e4608a7112ca 0x29c58284a31491 0x69c5e085c0814f 0x30c4ab8125026a))))))) (q (q (q (q (q (q (w 0x944ad88c10176 0x49662980088187 0xcc447680ab0011 0x692055c853066e) (w 0xcdc47641358186 0xcc21541a59a96 0x23b44ac80090d26 0x7b429d8967066e)) (q (w 0x4d400481a510ee 0x30c42980ab12ca 0xce01280bb12b6 0xf0c33c84cd0445) (w 0xe4c05781b30602 0xa0c2f98757066e 0x187c1c382bf04b6 0x18541a3835b069a))) (q (q (w 0x2b344e68ad90c7a 0x1a4c0a283a51406 0x2ae0f6818d0d42 0x384061c1930841) (w 0x1df431540e18c1a 0x2ca209ac4550962 0x2ac0708193866e 0x2401980250176)) (q (w 0x2c4c1b7887a8157 0x694101887a834b 0x15ec0c983011536 0x80c58941938176) (w 0xafc0ad41a586de 0x317450189cd15b2 0x220adc6a103c6 0x17f445040e181c2)))) (q (q (q (w 0x69e44788a304b6 0xdbc0d28bc314b9 0x22040ae41a58736 0x69443f886d0bfa) (w 0x1a4c00483a518c6 0x56c07081a702bb 0x2ec1d280ab0326 0x2ae34980090066)) (q (w 0x386210833711dd 0x56e1c783911491 0x386629836f01c1 0x159a0c9c3e907c5) (w 0xcdc43681a580f2 0x14ec07088790326 0xcc05d80ab0a66 0x24408c40ab8012))) (q (q (w 0x30a048c9830102 0x2ac04840e18c1a 0x17443140ab8012 0x215400088568233) (w 0x64e004884118a6 0xdbc0c984210b89 0x215a0c9c0091082 0x4e41bc41a78af6)) (q (w 0x27244ee87b90582 0x1fc43f787f9031e 0x2eb434f835b069a 0x63e29d86a10d26) (w 0x181c06185c510ae 0x21744238005074a 0x64e00481a70326 0x75c565810f02cd))))) (q (q (q (q (w 0x35c2fe8190834f 0x1d3c3ab83390726 0x29dc39a82830d3e 0x1ed430a82bf0536) (w 0x280c4e68acd0676 0x241d28ad90b4a 0x64c06bc6a10d26 0x84c3a688788323)) (q (w 0x14cc29d8a3102ce 0xa4c0d381910a4a 0x64600481931536 0x14cc29d8bf310f1) (w 0x2fcc56541a78012 0x2eb20d5c1d7187a 0x19520d6cb7d06c2 0x17cc33c82d3092a))) (q (q (w 0x5ec06c8037035a 0x57c5658305099a 0x75c0d58113021e 0x64428681a701ae) (w 0x36600481931536 0x133404380670545 0x20da033c209060a 0x2bc2fe815d03e2)) (q (w 0x8cc47489ed010f 0x57e004839b0656 0x57c1e18301010d 0x7c409a40878736) (w 0x168c0ae829b07a2 0x27244ee87b90582 0x1fc43f787f90602 0x21c34f8bad035a)))) (q (q (q (w 0x69a043c6930176 0x1494299853b0e62 0x19c04380d6826b 0x8cc09a82091316) (w 0x64c06c839b0656 0x9401980090176 0x15ec058840c80cf 0x64c06c80670ae2)) (q (w 0x2ec01280330012 0x7429980cc80cf 0x49c1ee83b71522 0x21e09b813d0276) (w 0x2c6299853b10f1 0x10ac07885250e99 0x1f02066c3470d26 0x53c18f80cd147a))) (q (q (w 0x4dc09e812703ae 0x227425e887a81af 0x21a06cc36f068e 0x3345658475147a) (w 0x1a84349836f01b2 0x33609d8a9b024e 0x2fcc5ab87bb010d 0x64c03380d7019a)) (q (w 0xcc05d80ab0232 0x282464440678012 0x5242dc800112d6 0x23ca043c979119a) (w 0x13454a80ab866e 0x2d745ba87e9019b 0x149467240d78652 0x38c07085b9175a)))))) (q (q (q (q (q (w 0x25ac46680cd0fd2 0x241b7887d0346 0x3312066c859068e 0x33041f5811f0b72) (w 0x21f40d1896b019a 0x25e406b834706de 0x33642c80090652 0x233447489ed0155)) (q (w 0x1fa40d280aa81af 0x30c2dc40ab9496 0x2ac4b580010be6 0x2d7406b88cd12f2) (w 0x21c42c80cd01ae 0x9405d8067131e 0xa0a033c0090066 0x193c3e887330c4e))) (q (q (w 0x1a8c2f685ef08f6 0x2e43588c1f0d0e 0x1fc43f789c914f6 0x266c349869f0a76) (w 0x254c2f489ad1112 0x23a415a824f134a 0xd1c4c882490466 0x8ec145408786de)) (q (w 0x3e443285270c1a 0x77445c40ab8276 0x2ac54d88ab0b7a 0x14ec1958127130a) (w 0x26b444485c10d26 0xdbc1b6808711c6 0xc72043c991068e 0x30c2f440ab8512)))) (q (q (q (w 0x2612066c5f311c6 0x21c05580cd0002 0x19c05d80250066 0x2ec00480630012) (w 0x21e1ce897a80cf 0x2ea055c24512f1 0x18bc01e40cd895e 0x19c18880330c0e)) (q (w 0xf605d80cd06ea 0x2a7c09f84490381 0x32404782230e2e 0x6f467c80790c5e) (w 0x93c275858b0d52 0xf4306895104a2 0xddc4d3836505e2 0xc440198025019a))) (q (q (w 0x8bc05d86d500ce 0x14dc60940338066 0x23e01f8978807b 0x32643c803f10f5) (w 0x2102066c39b0ba1 0x15f429d88430406 0x35e0eb85a90b56 0xe7a06cc1f102ed)) (q (w 0x1a6466b40e18d32 0x25aa078c03f0042 0x5c008408f811e 0xfc49140118036) (w 0x1304008401b9242 0x27144ee82c481f3 0xc4c2328654823f 0x4d60eb81f71052))))) (q (q (q (q (w 0x32e100813b0195 0x2209fc3eb0619 0x444640414f86de 0x14cc0cb8bac82bb) (w 0x5ee31e8afe82bf 0x2208ec11d0011 0x277c3c0410f821e 0x128420b419196c6)) (q (w 0xc8400440ff81fe 0x65e18f80088327 0x2208bc1170011 0x41c00441a38646) (w 0x40e0818008820f 0x22085c10b0011 0xc441c241138226 0x69e11e8008834b))) (q (q (w 0x220d5c311048d 0xa9c00441b596ce 0x6fe4ec8008837b 0x220e0c8750011) (w 0x1d3400441c59856 0x73e37e80088397 0x220e8c45f0011 0x330c00441d9879a)) (q (w 0x78e55c800883bb 0x220f5ca3d0011 0x2fcc00441ed991a 0x7560ea800883ef) (w 0x220d7c1af0011 0x1bfc00441f98842 0x80623e800883fb 0x220a9c31102a5)))) (q (q (q (w 0x684004417582ea 0x80e1be80088343 0x220cdc19b0011 0x119c004420598ca) (w 0x83617b8008840f 0x22009c3110025 0x174004421d8e1a 0x88e5ce800880bb)) (q (w 0x22059c0b30011 0x46400440c38186 0x5560aa80088233 0x22031c0630011) (w 0xd4004422d87ca 0x2460488008806b 0x58a004c1490011 0x17cc0b0414987ba))) (q (q (w 0x6140b0c0c303f2 0x6642a0805703be 0x25a4464821f0432 0x58210cc0030102) (w 0x53c0fc41619192 0x6140b085410332 0x15c001808112d2 0x2a3401485c082c3)) (q (w 0xa602b86d90782 0x17cc01480531301 0x5840ef82191192 0x143c0c183dc80a7) (w 0x5220c1c05717ea 0x6644958101139e 0x9242f6868d0fe6 0xe1c528832b0f82)))))))) (q (q (q (q (q (q (q (w 0x27b44bd863f16fe 0xc04088c907ba 0x6140ef80570432 0x277453d87f11422) (w 0x584029869f0fde 0x3d20a4c9690d2a 0x66407580f58a82 0x15c03f818702c6)) (q (w 0x163c2c3815a830f 0x2dfc0c3813b113a 0xb3c0a4897b16c6 0x195c296818312b2) (w 0x77c10c893b12fa 0xc04081850d42 0x27743f889c91422 0x584029869f0fde))) (q (q (w 0xa2029c9690d2a 0x232402989810c12 0x5840ef80570432 0x45411580568053) (w 0xe9453580290a16 0x72402b405392f2 0xf740b3816b020a 0x25e4014850b00a6)) (q (w 0x215c029c3a514d6 0x15401f889a8293 0x3e625a80f882b7 0x58629d85a70f01) (w 0x218a0c1c0bb1259 0xfc01041878662 0x1a641ac8b8e8043 0x18c430385da8393)))) (q (q (q (w 0xa44bc421987ce 0x65a115c4e10a66 0x73c4bc422f822e 0x2eb20e7c5250a76) (w 0x25644c288f10c0a 0x21ec1a381e3039e 0x8bc0798983029e 0x73e08b8c811246)) (q (w 0x5260a281491245 0x8be30383270865 0x111421f84d10179 0x434065809913aa) (w 0x36108800d0016 0x73a05ec1eb07b9 0x18fc16c40cb800e 0x19c4c2897b0c02))) (q (q (w 0xa44bc89690a6a 0x227406580071246 0x1024004803511e2 0x21ec037816b0a22) (w 0x232461e810f045a 0x248c10d80cb0052 0x1ac201ac0bd000e 0x260c35082c1188e)) (q (w 0x12b4252898100c6 0x7c42bf85750b56 0x25f443d80b30a6a 0x27244bc86951276) (w 0x2ce3fc87b90fe2 0x1a7c16885f500cd 0x7dc4bd89850166 0x248c01489690d2a))))) (q (q (q (q (w 0xd441980cb000e 0x215c19b88f0806b 0x27dc60480108167 0x1d2c1f484c70aa2) (w 0x32d40a8843100ee 0x33c13d40118a1a 0x16402d84d702d6 0x1afc217842708c6)) (q (w 0x6d4271860b0376 0x544218801100ee 0x5743a5850d196a 0x1dc1ec401187d2) (w 0x89202cc4330852 0x54465a80590996 0x1434008860705aa 0x14340da84e307d2))) (q (q (w 0x18bc12b401187d2 0x12fc57440598ad6 0x16e34b833106b2 0x61a03bc3311081) (w 0x187c68c807700b6 0x132c24c80111436 0xb404683e9099a 0x12dc02c854d153e)) (q (w 0x10a423184cb099a 0x181c00883e9085e 0x109c203405b8a4a 0x1de2cd805b00aa) (w 0x1de03b801103bd 0x1dc05ec0111a31 0x32e36c80de80ef 0x88454f802d0119)))) (q (q (q (w 0xfa424680cb0b9a 0x1b643a184cb0022 0xb60168a9e811b 0x1dc198808d0251) (w 0x2a7a02dc05b0022 0x13cc008805b0026 0x12dc095401387d2 0x42405f4017802e)) (q (w 0x153c00b8011153e 0x181c0098b270abe 0xb4117405b87d2 0x4c593854f00b6) (w 0x47454f401387d2 0x132c02c402d8026 0x10f4221842909e6 0x81430382d507b2))) (q (q (w 0x16601683e90026 0x16400b84c300a1 0x181c009820107d2 0x16634988dc802f) (w 0x216443185c5097e 0x133455781a70896 0x13cc29280510932 0x5c263827f0892)) (q (w 0x4c102802d0402 0x181c00883e905aa 0x218c2e280588027 0xada00bc0af066e) (w 0x444a584bf023a 0x4400b86b50896 0xb600886b4802f 0x46202cc44b1081)))))) (q (q (q (q (q (w 0x47402c853b0896 0x5c292802d09f2 0x133424c801107d2 0x2ca00bc4b70986) (w 0x5e008801700aa 0x2a6c43d84531245 0xf442d402d8af6 0x1ec44ee86cb0662)) (q (w 0x4d40e9403d8d42 0x16a40eb83cb109a 0x133424c802d007a 0x128c336866f096e) (w 0x1e0435085310582 0x187c14e8357068e 0x69c015801105aa 0x35c1e4402b802e))) (q (q (w 0xcb442b884d0b82 0xac40487b90662 0x4416a866f0cda 0x69c1f487230932) (w 0xfa430385db002e 0x177a015c4e10512 0x1094303802b041e 0xae00983e9002e)) (q (w 0xcc419a81d5125d 0x5c21282d510c6 0xae00880130056 0xac02a81df02e9) (w 0x4c00b84250022 0xcd40ea8924802f 0x216421282d50662 0x4c28480170022)))) (q (q (q (w 0x5c00880708057 0x5e01580130a12 0xae00985090179 0xfa401581a70bc1) (w 0x4442c844b0c0e 0x54a015c0130a12 0x5ec4e6402d8022 0x12fa01ec6a11406)) (q (w 0xd8c2f082650502 0x6dc20c832b1086 0x216c2f28507024e 0x27144ee89b719a6) (w 0x6b41a386b11002 0x1a8401e81d70786 0xc042e088650af6 0x154431802d109a))) (q (q (w 0x181c00882d510ae 0x1a5c292802b002e 0x1ad419883e90e46 0x112c235402d8022) (w 0x102403381c1007b 0x4c27786570022 0x5dc420402d805a 0x34c25f405990c6)) (q (w 0x1244198805903ae 0x77c2bd841b080e 0x2b2c198805880b7 0x1cc132832b1a9e) (w 0xdc2bd805b085a 0x44071810903be 0xa243178013002e 0x18cc0d5802b09c2))))) (q (q (q (q (w 0x2abc01c83e90bb6 0x4405f82d50c0e 0x4e3038aaf0072 0x440a98a951099) (w 0x4c12980790662 0x176c01c86330356 0x339430383e9155e 0x69c01e4013805a)) (q (w 0x195c00980670022 0x181c1f485e10812 0x5e08581928027 0x1402015c2070655) (w 0xff44e28a7b16a2 0x63a016c5790c82 0x4c45840378af6 0x1662c088448073))) (q (q (w 0x219202dc0eb0345 0x335c532880915ce 0x8403088590a66 0xa8419540718d2a) (w 0x2154106825304ea 0x18241a380eb00e2 0x211c0fc81c1034e 0x213401e8857065a)) (q (w 0x94c026827880e3 0x1f5401d85e0809b 0x69c30480e3009a 0xcb401e80710382) (w 0x4003403b909a 0x213401d809d10aa 0x2bc46a38b7e807b 0x16244e489dd0e82)))) (q (q (q (w 0x1fc43f78d450b06 0x1a84349869f0182 0x218c42d88650c7e 0x27401e885700aa) (w 0x2174002803b10c2 0xe2c622403b909a 0x2dfc5b18d451882 0x2bc43f789dd0c7e)) (q (w 0xf635087f11392 0xf44324858905cd 0x215a026c9dd138a 0x5fa038c47100aa) (w 0x297431980570c12 0x1142039c8470db2 0x1a6c0398861013a 0x1c4431820710b6))) (q (q (w 0xe641ca88470b82 0x30ea039c865070e 0x21944318859013a 0x214c2fd8c3a80ef) (w 0x1cc42c80770026 0x210c432838710b6 0x1ce03888630736 0x24ac159809b1035)) (q (w 0x2b64420823903ce 0x2974319888b09c6 0x14cc2c086a1108e 0x2740af407790aa) (w 0x81c03b8855000a 0x210c038886300e6 0x211c2e088650736 0x1c61c38399072a))))))) (q (q (q (q (q (q (w 0x1cc03880fd10b1 0x2ba039c03b00e3 0xfc4c2407783f2 0x7c4574408d92ee) (w 0x2ce0f8814a8137 0x28ba05ec4ad1551 0x32e0ff814117e2 0xfe418803f1065)) (q (w 0x70a067c1a7015d 0x2ba054c58f0152 0x17ec3e140d384fa 0x20fc20f888881af) (w 0x40c0c940df92ce 0x426302806681c7 0x2df2085c6d502a9 0x1804000410d8af6))) (q (q (w 0x27741e888ca8233 0x30c2dc411d8fde 0x25ac46680010be6 0x2eb44bb40c3806a) (w 0x2c40e0834705da 0x65c0a780f300ba 0x408c81088163 0x30c0e080af0162)) (q (w 0xe424440b1806a 0x30e5d682888073 0x129c1fc80d50ef5 0x21fc4428877005a) (w 0x14ec29b85290396 0x2bcc60c80c30a4a 0x1fc43f787f91392 0xd1c0a280050d3e)))) (q (q (q (w 0xd411184e1029e 0xe4079805d0d26 0x3560cb80b103c6 0x2c40f180391195) (w 0x264431f80c68213 0x29ec008895b07f2 0x1a4c01a869f0fde 0x2c44c381e30072)) (q (w 0x3cc02e80d5131a 0x7744c840d5832e 0x78c01c80f300ba 0x104c1ed81970162) (w 0x42457982b900d2 0x149429787f9023a 0x26445d684870d3e 0x262443e898707f2))) (q (q (w 0x53c1a38145000a 0x3cc02e8693015e 0x65c05881e30072 0xd406a865700ce) (w 0x21fc098828880d3 0x30c34f853b0fde 0x35432b806700d2 0xd1c01a86930072)) (q (w 0x1384079805d029e 0x65c058822303c6 0xe40e080568073 0x1fbc53d80c68073) (w 0x1a631f869f07f2 0x25dc51d80ef0d26 0x7f4076805d12e6 0x51414881170006))))) (q (q (q (q (w 0xd403081d9043e 0x5944bb40b18072 0x2d84113802a8187 0x48c06086810d06) (w 0x18fc000896b0af6 0x195c07385f90186 0x40c08b810f0226 0xd40a282910072)) (q (w 0x2061c0af0162 0x30c03340c78bfa 0x17d400040c38812 0xa4400480c281ab) (w 0x111c3d840c3828a 0x226c41883871816 0x4b4104821b078a 0x17407986d50216))) (q (q (w 0x7d42bd8a45031e 0x141d285fb12ee 0x25bc51881450522 0x45c4b580c31476) (w 0x2c601a80b10072 0x29b2073c2690001 0x22c4079c075034e 0x1e1c00085f301de)) (q (w 0xe40818113006a 0x2c404b80b10186 0x3cc0774097806a 0x102430280d7015e) (w 0x17cc01c81030226 0x2bc00480ee8163 0x18421b80270232 0x2ba004c0b1006a)))) (q (q (q (w 0x195c033402780ea 0xd400080b10012 0x25c01c811712da 0xd6429d80b88013) (w 0x1d6605881c8073 0x207a04bc279015d 0x226a058c1ef03b6 0x2a42061c89d00c2)) (q (w 0x44c081801d03b6 0x6640ed80c281af 0x1ec40f40c38a16 0x3ce4338a9103de) (w 0x79400e807b1039 0x5b409b80f303b6 0x1ee0eb81671746 0x5ac03780b10331))) (q (q (w 0x1ec08b80d70246 0x20c203dc1d70186 0x7bc058c83300c2 0xe840d781170332) (w 0x1ec1d2806f009e 0x30e1aa8b5a80df 0x295c02b40d789b2 0x6640f780b1015a)) (q (w 0x10140378163022e 0x4ec0eb80b501da 0x184116406f80f6 0x2e0c02b40ad83b2) (w 0x142c0cc81ef0162 0x4ec03780ad00da 0x6f46a7406f80f6 0x43c0e0407b809e)))))) (q (q (q (q (q (w 0x2a42037c05700de 0x11ca056c7e903d2 0x7ac05640b19176 0x1bc09d813d026e) (w 0x58c0178192815b 0xbe05681d70226 0x58c03d8b2b0fd1 0x2d60a2825d021e)) (q (w 0x7bc41a8b8310d1 0x2b401780b510fa 0x3b603783a503ae 0x23c4bc80d700b9) (w 0x3b4075811712d6 0x227c4c880b510fa 0x2b403783a503ae 0x47c3c5408f805e))) (q (q (w 0x426c857b01e2 0x21fc51880eb10f6 0x2224064805d021e 0x2d60f9810f022e) (w 0x7ec0f9852110d1 0x21a2064c08f016a 0xbec41940d7810a 0x7ec06b8837105e)) (q (w 0x14340f6805d02c6 0x138414481d702ce 0x2d405680c90446 0x2cac3fe40ed811e) (w 0x3b461e80b100f6 0x7ec05a81630192 0x51412e81d7011e 0xbc056806f074a)))) (q (q (q (w 0x43c06b8162805f 0x76c0f480b110fa 0x1bc056802f0366 0xcd401d402f83ae) (w 0xbe01783a500df 0x1e8a03dc609142d 0x23e225833507c2 0x10c41eb82f900ad)) (q (w 0x2bc19b83ba80af 0x15c24283d6815b 0xf5c04783ba80af 0xd1c02d408f8be6) (w 0x14cc508853f09ce 0x139c07b83ba80b7 0x1a7c3f88a1100b6 0x2b202dc6950a66))) (q (q (w 0x10c4056c8df0496 0x1e8402d83d71872 0x15c3f48c3907b6 0x80a02dc3d7011e) (w 0xdec05c40b18a76 0xa2c2ee88b70c3e 0x2c422582330c12 0x16c61c84310662)) (q (w 0x272402b87e907ae 0x23c34f87f10776 0x30e421880ad07ae 0x1a4c056405787ae) (w 0x10c461c83d700ae 0x16e30680ae80af 0x15c218807b09c5 0xcb43d1407b8f4a))))) (q (q (q (q (w 0x2b626580f8811f 0x82058cb690041 0x1e4401040b58302 0x35e10b80e48193) (w 0x27e2072c69305bd 0x37401040ed8c2a 0x1361fe804c81bb 0x2ba060c5f50181)) (q (w 0xba405740f385ea 0x3e617f80ae81ef 0x2ba081c301015d 0x182c05741098c12) (w 0x44e13180ae8217 0x2ba042c085015d 0x22c05740898112 0x1fe03f80ae8117))) (q (q (w 0x2ba03ec07d015d 0x9b4057407980f2 0x48e12780ae8233 0x2ba094c239015d) (w 0x20c057412b847e 0x4b613280ae8107 0x2ba09ac267015d 0x9d4057414184a6)) (q (w 0x53e13980ae8297 0x2ba0a8c27b015d 0x18c3d240af84ee 0x1e8a031c43100f6) (w 0x176c08480630666 0x1e9421880570c5e 0x1ee06785e080c7 0x1e8a0a9c10302a1)))) (q (q (q (w 0xcbc0aac3330012 0x16c0448c3682bb 0x2a4455a87d482cb 0x247c008892082db) (w 0x5ee08485e082eb 0x4820bfc1450775 0x23c090c2130b82 0x4a4059801d0246)) (q (w 0x54424c87e90ffa 0x10b4461816501a6 0x17ec3c3807b0116 0xf6402b80630be6) (w 0x23e3d0843102fe 0xa22059c50d085d 0x1a7c3f889c9053a 0x1e8c090801d06b2))) (q (q (w 0x95c03d861f065a 0x4a409187c30bf6 0x110c22480630d26 0x2cc3c3811309c2) (w 0x8c41ec812d026a 0xcfc0d240b380ae 0x87c36c83cb0792 0x14ec04d4113855a)) (q (w 0xe5c195409b86b2 0x1a4c57481e71522 0xd0c0c5413580c6 0xd1c02583c30352) (w 0x13e40ac8525026a 0x74088821309ee 0x44c3f484a90136 0x54404287fd0142))))))))) (q (q (q (q (q (q (q (q (w 0x112419687a30206 0x2cc094861f0c62 0x5ec3c385db0462 0x15c21880130212) (w 0xcbc03186930d56 0x1ea025c155003b 0x1a4c02b869f0be6 0x2140b6409b80c6)) (q (w 0x73419e8b2514e6 0x12c04d87f90f72 0x15ac3c387e9031a 0x66c286850b0a4a) (w 0x10f4224844309ee 0x45c3d1825d0f82 0x1aac02b801d0012 0x1ea00ec14500c6))) (q (q (w 0x15c218804b8212 0x18e00487a30666 0x1e8c081808f0f85 0x1e843e08001065a) (w 0x10c40ae8063003a 0x18e091892a803b 0x2fa03dc1030791 0xcdc025408f803a)) (q (w 0x15c047801d0faa 0x244497404b8862 0xfca02bc331066a 0xb0c195409187f2) (w 0x143409f409b8246 0x188469b400b8016 0x1eac39e854505ca 0x19ca050c4ed0dda)))) (q (q (q (w 0x4f402540b380fe 0x62205fcd2302d6 0x13c0254113826e 0x4bc43b4117817e) (w 0x7c3398031055a 0x21141c38735022e 0x142c089858d17de 0x31b4453401f843e)) (q (w 0x2152018cbef17a6 0x216a08bc86300aa 0x210c429858d0746 0x19405041358662) (w 0x1ab409c80ff06b2 0x1a5c1528a49053a 0x14b42ff832f065a 0x9c02540658d42))) (q (q (w 0x7c4c340a1817e 0x6dc24b8b4b0a5e 0x4bc03286370372 0xe3c29689270e6a) (w 0x1ee4401838d0722 0x27144ee835d15e6 0x25b43508b7d1392 0x1fbc3fc87f714ee)) (q (w 0x44cc858d0fe2 0x22844ae89930d3e 0x195c34b80ef010e 0x7e09a8145000a) (w 0xe8c4b2805512ad 0x3542fa863f01ca 0x17c4316803080cb 0x1fbc53d89dd077e))))) (q (q (q (q (w 0x22a444c83f90d3e 0x1a5c032858d02b6 0x7c2fa863f0cae 0xc61968148803f) (w 0x5a2032c12b015d 0x54c49a81410ca2 0x2be4c6805b0016 0x88a05fcbeb017d)) (q (w 0x25ac19680ff819e 0x24a097c0010666 0x58c02f8119025a 0x4ec19581410ca2) (w 0x163444f89fb0736 0x121c21c872b0122 0x262449f83f90452 0x1344e2800112d6))) (q (q (w 0x1a7c3fc8af30fde 0x2494055898f0d26 0x2d8c0574093825e 0x22c255889f0b1a) (w 0x2334049895b1412 0x1fbc4ee800112d6 0x2ac4c786930d3e 0x24197812f124a)) (q (w 0x22049c12f124a 0x299449288090392 0x263c35080b10186 0x64a055c4d90156) (w 0x3ac07d80af819e 0x256c008896b0156 0x2ae04985fd0bf6 0xcb40a081531249)))) (q (q (q (w 0x12a058c10f1a3e 0x50409b80c38256 0x40c0a9816301a6 0x2bc196892514de) (w 0x22c055887d0162 0x17f42fa895b131a 0x261c04985f30bf6 0x2ae04281628127)) (q (w 0x54a049c0931321 0x1e603c805b0282 0x2482058c0130519 0x2cc050410f8006) (w 0x286285821f0226 0x23e013807f011d 0x257a059c3310075 0x784490409f813e))) (q (q (w 0x46604989788227 0x12a096c2490649 0x3e00c800f002a 0x3c200ac0fb01e9) (w 0x42c2ed4019862a 0x3d607c827081e3 0x22407a806302a1 0x184014406381f2)) (q (w 0x3d608c88588113 0x214a097c32d06cd 0x34a09ac8610bfe 0x4fe041810b0256) (w 0x720a4c32d0485 0x4c429401d822a 0x5461a78b3a822b 0x34a0aac00f0d71)))))) (q (q (q (q (q (w 0x5e406541298252 0x56e10983c28197 0x57643f811110b5 0x5964928533125d) (w 0x5b64d4853312e5 0x5e64cc853312d9 0x25da0bdca6710a9 0x19c40a9417f85d6)) (q (w 0x1f449580db0246 0x85c06b837f0132 0x170203ec00f0206 0x266007897f01e6) (w 0x5cc22b80950f09 0xe440ce819f190e 0x584445871d13ba 0x1a842c0880b1002))) (q (q (w 0x31204ac3590f02 0x3c06840c58256 0x35e007892a81a3 0x6fa06dc00f134d) (w 0x3c49a40f3801e 0x5ce0078a5c82c3 0x1c820c0c00f0b81 0x3c1034187801e)) (q (w 0x62e00782a08313 0x18a015c00f0055 0x3c0904063801e 0x486082808e801f) (w 0x23a094c10b0251 0x4060b581670202 0x18fc53d812d06bd 0x14340a1412d87f2)))) (q (q (q (w 0x11bc05280d68287 0x6360478162814b 0x26636d8099078d 0xf0c18280cb02e5) (w 0x84c1cd813b0656 0x76082801c8197 0x4ec0ff84b30319 0x42403241058222)) (q (w 0x1b409080be80cb 0x23a036c50b0416 0x5040664173826e 0x2152066c4b30096) (w 0x1442034115822a 0xcc442d40518852 0x21e0438998831b 0x2b020abc52902ad))) (q (q (w 0x248a011c4150046 0x43c4ba40038006 0xe0018982821f 0x102409a869700d1) (w 0x63443080d5022e 0xcc443281df0662 0x65436c807a80d3 0x1c4098858d10b2)) (q (w 0x8a439987250122 0x14034804d090e 0x408b83f910ba 0x77c34f87ef138a) (w 0x21340c685fb0d2e 0x1a619888650662 0x14dc208845b0171 0xcb4034407b893e))))) (q (q (q (q (w 0x16040b84069865e 0x4d600189788173 0x248a087c10f12d5 0x2c40be41718066) (w 0xa601489228163 0x312038c0710785 0x210c06680830236 0x18e031881b08ee)) (q (w 0x2052041c021022d 0x131c05680510876 0x9432b810b07d2 0x214c42c80fd0a12) (w 0x20c05986ab00d2 0x2002028c33103be 0xd1c358885b023e 0x15ec35081d700e2))) (q (q (w 0x5ec43280dd09b2 0x1434b801310aa 0x214c02886ab10ba 0x20c059810300d2) (w 0x452009c33103be 0xcc403480130002 0xcc404e401383be 0x187c07840718026)) (q (w 0x1fc44e488410072 0x20c034885307d2 0x215402886970d3e 0xcc40ef80710002) (w 0x2cc3558062813b 0x20c1f4810b00e6 0x4c43080510d2e 0x77c038800110aa)))) (q (q (q (w 0x274034833110a6 0xc60188013865e 0x4041ee807f1555 0x1b444940518026) (w 0x5aa031c0130142 0x1a600981670242 0x53419680a1124d 0xc600980310126)) (q (w 0x1b604280f901a5 0x84c10d857d00e9 0x50a038c0130c46 0x2b2405e40758426) (w 0x2145cc883307b6 0x17e2ff801300be 0x1fe040832d0035 0x1e2c00cc0190d61))) (q (q (w 0x272400c40839002 0x6629986971422 0x146009821300a1 0x4c05f817300d1) (w 0x24e00e816880d3 0x302c09380ab107d 0x4144558a9b0ffe 0x28408c86970222)) (q (w 0x2764cd80131aaa 0x4c06f810900d9 0x1b4109809c80db 0x464270828912ce) (w 0x1a5c34f87f90f72 0x1b60098d550142 0xe41a380991111 0xc64310807b03ae))))))) (q (q (q (q (q (q (w 0x129c0168abf0046 0x259c4d583f902ae 0x200c036809f1336 0x1fdc4e48af30f72) (w 0x1a7c3f887ef0ff2 0x13840a280050d2e 0x3554050811900aa 0x1544d682690026)) (q (w 0xf72011c0130022 0x15841088163001a 0x8c4c2400d8222 0xb619689268047) (w 0x24201cc2fb0085 0x1fbc297804d00d6 0x1a7c2c68487175a 0x247c0318d4307f2))) (q (q (w 0x51400286971252 0x142c034821502a2 0x4640a4832d0026 0x4c011802d0072) (w 0x47201cc0130022 0x149429480ed07ee 0x7c4cb8103035a 0x1c40ae887f020a)) (q (w 0x27243dc87810272 0x3943f887f9057e 0x1434b810d0d3e 0x15ec3508013028a) (w 0x2ac41b401f92ba 0x21fc0a080d9003a 0x4ec08287370412 0x48c06b40438026)))) (q (q (q (w 0xe1c031c15b0656 0x302c3d889dd17de 0x4c0428159106e 0x4f4061406b8af6) (w 0x1ac0b180d3026e 0xb340ae821300d2 0x40c02188a1165e 0x257400f85f301de)) (q (w 0x7e2bd8013028a 0xcac0ac806507a9 0x56c03480d70246 0x27243c088770426) (w 0x43434f83870fe2 0x1a5c06080bb0206 0x4c00f82fb0af6 0x74055882e8087))) (q (q (w 0x82443b814101b2 0x4c09d81050e6e 0x70c05480a680cb 0x14dc294871f1392) (w 0x2fdc14b88191022 0x18c1c3818117de 0x3a4417816f03ce 0x14047808502b2)) (q (w 0x2ec081895f028a 0x1a408886970182 0x226459788770426 0x7c17d857b00ca) (w 0x4ac1ea406b8026 0x84c035816301a6 0x226459788770222 0x40c02185f300ca))))) (q (q (q (q (w 0x7c17d80c10176 0x7e2bd80130d2e 0x1e400581610125 0x30405d804380b6) (w 0x1a40eb817710fe 0x1024286808b00ea 0x28408c857b003e 0x4c01186970072)) (q (w 0x7c196892e803f 0x22c021403980aa 0x26a409889650a1a 0x15ec34f80c10fde) (w 0x2c401c80a10232 0x4c02a801f010e 0x1f200fc0230d2e 0x18c0d683dd0a4a))) (q (q (w 0x20cc1c3898101f2 0x2a6c6058c3b16c6 0x21ec1098105113a 0x27244ee87b90f02) (w 0x1a7c3f887ef0ff2 0x8c34b89590bf6 0xcb4491805312f6 0x5a201cc01f0026)) (q (w 0x16c075800b02c2 0x64429d8981012a 0x21ec0eb889d1536 0x22c03a80690956) (w 0x14c01c84090a1a 0x514002832d1246 0x25ec4be80230026 0x17c0b1400b803e)))) (q (q (q (w 0x21ec0a08981003a 0x41439b81550412 0x248c00989830276 0x1fe43dc8af3026a) (w 0x1a5c005832d0d3e 0x7c4bd89590bf6 0x26040d8887a803b 0x20cc0c38085001a)) (q (w 0x7444e8a9b1816 0x4d434f87f90f72 0x17ec19689230006 0x25ec011869712b2) (w 0x4c005801f1306 0x25da001c0130022 0x47c041400b81ce 0x902008c4d9001b))) (q (q (w 0x1104444801d86b2 0x4a4069800f046a 0x24c40a981030246 0x17cc4d5817f065a) (w 0x8406a81190116 0x6144cd800b0002 0x4c0018977011a 0x44c0b280108017)) (q (w 0x1a8435586971242 0xb4196857b0b36 0x462008c00b0006 0x4c0018011025e) (w 0x7e2fd81308023 0x46001801100fd 0x30fc32e87d305c1 0x334c12f8047081e)))))) (q (q (q (q (q (w 0x1ecc40889b91a4e 0x15ec00080190f2e 0x25b45e781790192 0x1a8435580030062) (w 0x2f6c41840198016 0x5dc06c80a303ae 0x4a400788790432 0x16c0a98123027e)) (q (w 0x40c00189570116 0x1a5c2bd80c10176 0x64005801305f6 0x14cc00640238022) (w 0x15ec01184d90002 0x6400586a10d2e 0x2441cd8bdc801b 0x1b64081872919a2))) (q (q (w 0x4b411489730e82 0x121c3f789c5009a 0x1a5c2fd83f90d3e 0x440058145000a) (w 0x464030896f0032 0x8e0018013001a 0x22c2c684ab1135 0x282401289570182)) (q (w 0x2c00186970046 0x46403080190022 0x1fba006c013001a 0xcc2fd869f003e) (w 0x84087857b0182 0xe940068081010e 0xc34b800b0022 0x14400a887a8017)))) (q (q (q (w 0x25a44ac85110bf6 0xcb4014892312f6 0x1b6a006c0030016 0x21ec1a380a50196) (w 0x57c00a8bad113a 0x1aac4c28145000a 0x4611580130232 0x3c43d80fb0039)) (q (w 0x34c0948123046a 0x17d44c0810302a6 0x3404580110be6 0xcb401489230456) (w 0x25ec00189690026 0x12b401f400d8016 0xf0c16b80f90cca 0x48c4c080db0c7e))) (q (q (w 0x1cdc0aa839b0412 0x6c09a897b130a 0x200c00680130102 0xcb434b869f0fee) (w 0xfa007c0030016 0x26040b881871816 0x1272008c01b0026 0x1a9c024824d0e56)) (q (w 0x51c1d780b9008a 0x4431f85bb16c2 0x3c44e8a9b00b2 0x29ec4ee87b91006) (w 0x1a7c3f787f90fee 0x4c0a280050d2e 0x2044bd897d130a 0xc005832d026a))))) (q (q (q (q (w 0x17d4019400f801a 0xcb400d800f0bf6 0x2c4bd800d0102 0xd2001c32f0006) (w 0x2e001805d00aa 0x218a006c00301fd 0x1782007c00b00ae 0xc06783e90216)) (q (w 0x71c06781c48023 0x15442b8007066e 0xc00584e1001e 0xc01a8856800f) (w 0x3e00180168017 0x33c111801110a5 0x50410640138006 0xc05780730656))) (q (q (w 0x11fc1ff86ae802b 0xefc1d4868d1046 0x1ffc1fc81330082 0x216c1378347041a) (w 0x5403b80af024e 0x27244e28a7b001a 0x1c34987f10fde 0x2c0098409000a)) (q (w 0x3413740158006 0x4c20480150d3e 0xa22006c0070d26 0x88c0ba892705f6) (w 0xc00384e10012 0x210401b88648027 0xec42d81250bfa 0x2dc07a801310ba)))) (q (q (q (w 0x14006800b0666 0x13a002c003000e 0x5040a580970316 0x13c07b814e801b) (w 0x1dc067818901a2 0x24c2009c0030282 0x247c493892d025a 0x1a7c3f780131246)) (q (w 0x12c00680110212 0x1c3498077043a 0xcdc067800f066a 0x1da003c003000a) (w 0x17cc0d0804b001a 0xcdc067800f000e 0x342002c003000a 0xc07940078006))) (q (q (w 0x4600181c4801f 0x7aa009c00303a1 0xc03340158006 0x660018106802f) (w 0xaa00ec00303b1 0xc067401f8006 0x2600180088047 0x38a012c003005d)) (q (w 0xc03b40298006 0xe00180ae8057 0x215400e81090019 0xac011800512e6) (w 0xa4025401d8006 0x2194014c023002a 0x3d42f980b5001a 0xac01180610002)))))))) (q (q (q (q (w 0x6005800301d6 0x7619a8025003a 0xc00980190095 0x1c091814a8027) (w 0x248408480198206 0xac011800512e6 0x44491402d803a 0x8c00280210102)) (q (w 0x5a010c02d003a 0x3d442d886505f6 0x24c200bc00b109a 0x3ac00b8b0d016a) (w 0xa4010802d0006 0x2494491800d0026 0x8c01581090032 0x1be44d5400d803a))) (q (q (w 0x26040b6818307f2 0x14006898d132e 0x1aac00e800301d6 0x3601680210d32) (w 0x14084801906cd 0x3400e802b0046 0x4c03089808027 0x53a006c02d001a)) (q (w 0xa41db80270136 0x48c0118005002a 0xe94015800f00de 0x2dbc01e869e801f) (w 0x24dc4b789770bea 0x3c4ba896d12d2 0x2007c005001a 0x60078025066a)))) (q (q (q (w 0x8c00280110035 0xd4c00f400f8002 0x1c07b8123029e 0xac01180051242) (w 0x2eb2003c0010006 0x248c4c2822b0bea 0x3844cd401192f6 0xd1c00880d5130e)) (q (w 0x3400180eb0056 0x1400780810002 0x2241b34003800e 0x1c00080050006) (w 0x216a001c3330003 0x2152003c001018e 0xc00289210012 0x249c2fe8112801b))) (q (w 0x400280070012 0xe005800d0006 0x183370001 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h60 h64 h91 h114 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611506 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,Z805,Z1788,(R u60 Z2665 60)⟩,⟨⟨Z182,Z3955,Z182,Z182⟩,(R u21 Z1053 21),(R u37 Z1974 37),(R u57 Z2915 57)⟩,⟨⟨Z486,Z4035,Z486,Z486⟩,Z1226,(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨⟨Z660,(R Z4129 u107 107),Z660,Z660⟩,Z1547,Z2392,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,Z823,Z1859,Z2767⟩,⟨⟨(R Z296 u69 69),(R Z3974 u115 115),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),Z2023,(R u57 Z3106 57)⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2317 101),Z3471⟩,⟨⟨Z700,Z4158,Z700,Z700⟩,(R u91 Z1596 91),Z2444,Z3733⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z926,(R u101 Z1892 101),Z2812⟩,⟨⟨Z366,Z3994,Z366,Z366⟩,(R u85 Z1156 85),Z2048,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u91 Z555 91),Z4086,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u85 Z1481 85),Z2348,Z3560⟩,⟨Z747,Z1652,Z2478,Z3773⟩⟩,⟨⟨⟨Z148,Z3936,Z148,Z148⟩,Z1012,(R u101 Z1932 101),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4015 u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1201,Z2117,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z609,Z4109,Z609,Z609⟩,Z1527,Z2374,Z3619⟩,⟨Z783,(R Z1735 u50 50),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z809,Z1818,(R u114 Z2686 114)⟩,⟨⟨Z186,(R Z3960 u127 127),Z186,Z186⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z492,Z4039,Z492,Z492⟩,Z1231,Z2260,Z3399⟩,⟨⟨(R Z669 u69 69),Z4135,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1557,Z2399,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3903,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z836 1) 21),Z1865,(R Z2774 u50 50)⟩,⟨⟨Z309,Z3979,Z309,Z309⟩,(R u85 Z1108 85),Z2029,(R u57 Z3118 57)⟩,⟨⟨Z516,Z4073,Z516,Z516⟩,(R u123 (R u91 Z1387 91) 123),Z2332,Z3505⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,(R u28 Z1611 28),(R (R Z2460 u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,(R u101 Z1898 101),Z2823⟩,⟨⟨Z385,(R Z3998 u107 107),Z385,Z385⟩,(R u85 Z1166 85),Z2052,Z3226⟩,⟨⟨(R u28 Z568 28),Z4094,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1504,Z2356,Z3569⟩,⟨Z762,(R Z1657 u92 92),Z2484,Z3789⟩⟩,⟨⟨⟨Z160,Z3941,Z160,Z160⟩,Z1021,(R u101 Z1937 101),Z2890⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4020,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1213,(R Z2140 u44 44),Z3321⟩,⟨⟨(R Z615 u92 92),(R Z4114 u107 107),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1533,Z2378,Z3637⟩,⟨Z787,(R u114 Z1752 114),Z2613,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z814,(R Z1839 u44 44),Z2700⟩,⟨⟨Z190,Z3964,Z190,Z190⟩,(R u85 Z1069 85),(R u101 Z1997 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z498,Z4044,Z498,Z498⟩,Z1288,(R (R Z2270 u107 107) u124 124),Z3427⟩,⟨⟨Z677,(R Z4140 u127 127),Z677,Z677⟩,Z1573,Z2406,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z862 65) 85),Z1869,(R u114 Z2791 114)⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,(R u85 Z1112 85),Z2034,(R Z3181 u64 64)⟩,⟨⟨Z530,(R Z4078 u127 127),Z530,Z530⟩,(R u60 (R u28 Z1410 28) 60),Z2340,Z3517⟩,⟨Z723,Z1635,Z2465,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3927,(R u65 Z118 65),(R u65 Z118 65)⟩,Z968,(R u37 Z1906 37),Z2842⟩,⟨⟨Z400,(R Z4004 u115 115),Z400,Z400⟩,(R u85 Z1170 85),Z2058,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z593,Z4100,Z593,Z593⟩,Z1514,Z2366,Z3586⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),(R Z2511 u50 50),Z3820⟩⟩,⟨⟨⟨Z173,Z3946,Z173,Z173⟩,Z1028,Z1958,Z2902⟩,⟨⟨Z469,(R Z4024 u107 107),Z469,Z469⟩,Z1217,Z2161,Z3326⟩,⟨⟨Z621,Z4119,Z621,Z621⟩,Z1539,Z2382,Z3652⟩,⟨Z792,(R u114 Z1758 114),(R Z2619 u59 59),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,Z819,Z1848,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,Z3969,Z284,Z284⟩,(R u21 Z1080 21),Z2011,(R u57 Z2952 57)⟩,⟨⟨Z502,(R Z4049 u127 127),Z502,Z502⟩,Z1331,(R u37 Z2290 37),Z3439⟩,⟨⟨Z692,(R Z4152 u115 115),Z692,Z692⟩,(R u91 Z1584 91),(R (R Z2434 u107 107) u127 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3913,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z922 114),(R u37 (R Z1888 u5 5) 37),(R u114 Z2797 114)⟩,⟨⟨(R Z348 u69 69),Z3990,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1133 21),Z2044,Z3198⟩,⟨⟨Z543,Z4082,Z543,Z543⟩,(R u28 (R Z1415 u27 27) 28),Z2344,Z3525⟩,⟨Z736,Z1642,Z2473,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R u37 Z1910 37),Z2860⟩,⟨⟨Z404,Z4009,Z404,Z404⟩,Z1192,(R u57 Z2067 57),Z3310⟩,⟨⟨Z600,(R Z4104 u107 107),Z600,Z600⟩,Z1519,Z2370,Z3609⟩,⟨Z779,(R u101 (R u65 Z1698 65) 101),(R u114 Z2586 114),Z3825⟩⟩,⟨⟨⟨Z177,Z3950,Z177,Z177⟩,(R Z1039 u92 92),(R u37 Z1969 37),Z2908⟩,⟨⟨Z477,Z4029,Z477,Z477⟩,Z1221,(R (R Z2168 u105 105) u122 122),Z3333⟩,⟨⟨Z647,(R Z4124 u107 107),Z647,Z647⟩,Z1543,Z2387,Z3663⟩,⟨Z796,Z1773,Z2654,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,Z806,Z1798,Z2666⟩,⟨⟨Z183,Z3956,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),Z1983,(R u57 Z2916 57)⟩,⟨⟨Z488,Z4036,Z488,Z488⟩,Z1227,(R (R Z2193 u44 44) u59 59),Z3352⟩,⟨⟨(R Z665 u69 69),(R Z4131 u107 107),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1550,Z2394,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,Z825,Z1861,Z2768⟩,⟨⟨(R Z298 u69 69),Z3975,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1105 85),Z2025,(R u57 Z3111 57)⟩,⟨⟨Z507,(R Z4069 u107 107),Z507,Z507⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3475⟩,⟨⟨Z702,Z4159,Z702,Z702⟩,(R Z1603 u127 127),(R (R Z2456 u44 44) u64 64),Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3919,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u114 Z927 114),(R u101 Z1894 101),Z2813⟩,⟨⟨Z374,Z3995,Z374,Z374⟩,(R u85 Z1157 85),Z2049,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z560 u107 107),(R Z4089 u115 115),(R Z560 u107 107),(R Z560 u107 107)⟩,(R u85 Z1487 85),Z2349,Z3563⟩,⟨Z748,(R Z1653 u92 92),Z2480,Z3774⟩⟩,⟨⟨⟨Z151,Z3938,Z151,Z151⟩,Z1016,(R u101 Z1933 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4016 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,Z2135,Z3317⟩,⟨⟨(R Z612 u92 92),Z4110,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1529,Z2375,Z3620⟩,⟨Z784,(R Z1737 u50 50),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z810,Z1819,(R u114 Z2689 114)⟩,⟨⟨Z187,Z3961,Z187,Z187⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨Z495,(R Z4040 u107 107),Z495,Z495⟩,Z1232,Z2262,Z3412⟩,⟨⟨(R Z670 u69 69),Z4136,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1562,Z2400,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3904,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z842 1) 21),Z1866,(R Z2776 u50 50)⟩,⟨⟨(R Z323 u5 5),(R Z3980 u127 127),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),Z2030,Z3158⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2335,Z3506⟩,⟨⟨Z719,(R Z4164 u127 127),Z719,Z719⟩,(R u28 Z1612 28),(R (R Z2461 u44 44) u64 64),Z3749⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3923,(R u65 Z115 65),(R u65 Z115 65)⟩,Z955,(R u101 Z1901 101),Z2824⟩,⟨⟨Z391,Z3999,Z391,Z391⟩,(R u85 Z1167 85),Z2054,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z570,Z4095,Z570,Z570⟩,Z1507,Z2358,Z3570⟩,⟨Z771,(R Z1658 u92 92),Z2485,Z3791⟩⟩,⟨⟨⟨Z161,Z3942,Z161,Z161⟩,Z1022,(R u101 Z1938 101),Z2896⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,Z1214,(R Z2141 u44 44),Z3322⟩,⟨⟨(R Z616 u92 92),Z4115,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1536,Z2379,Z3644⟩,⟨Z788,Z1753,(R Z2615 u59 59),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z815,(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z191,Z3966,Z191,Z191⟩,(R u85 Z1073 85),(R u101 Z1999 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,Z1294,(R (R Z2272 u107 107) u124 124),Z3428⟩,⟨⟨Z681,(R Z4148 u115 115),Z681,Z681⟩,(R Z1574 u27 27),Z2412,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3908 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R u65 Z868 65) 85),Z1870,(R u114 Z2792 114)⟩,⟨⟨Z335,Z3984,Z335,Z335⟩,Z1128,Z2035,(R Z3182 u64 64)⟩,⟨⟨(R Z533 u27 27),Z4079,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u60 (R u28 Z1412 28) 60),Z2341,Z3519⟩,⟨Z724,Z1636,Z2467,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3928,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z970 91),(R u37 Z1907 37),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z401,Z4006,Z401,Z401⟩,(R u85 Z1171 85),Z2059,Z3304⟩,⟨⟨Z595,(R Z4101 u127 127),Z595,Z595⟩,Z1515,Z2367,Z3598⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R u114 Z2579 114),Z3821⟩⟩,⟨⟨⟨Z174,Z3947,Z174,Z174⟩,(R Z1036 u92 92),(R u37 Z1959 37),Z2903⟩,⟨⟨Z472,Z4025,Z472,Z472⟩,Z1218,(R (R Z2164 u105 105) u122 122),Z3327⟩,⟨⟨Z622,Z4120,Z622,Z622⟩,Z1540,Z2383,Z3654⟩,⟨Z793,Z1760,Z2647,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z820,Z1853,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z3970,Z287,Z287⟩,(R u21 Z1085 21),Z2017,(R u57 Z2953 57)⟩,⟨⟨Z503,Z4065,Z503,Z503⟩,(R (R Z1335 u89 89) u92 92),Z2299,Z3449⟩,⟨⟨Z693,(R (R Z4153 u115 115) u127 127),Z693,Z693⟩,(R u91 Z1585 91),Z2435,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,(R u65 Z70 65),(R u65 Z70 65)⟩,Z923,(R u101 Z1889 101),Z2803⟩,⟨⟨(R Z349 u69 69),Z3991,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1140 21),Z2045,Z3200⟩,⟨⟨(R u91 Z544 91),(R Z4083 u107 107),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u21 Z1449 21),Z2345,Z3534⟩,⟨Z738,Z1646,Z2474,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3933 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z994 28),(R u37 Z1911 37),Z2862⟩,⟨⟨Z405,Z4010,Z405,Z405⟩,Z1194,(R u57 Z2070 57),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z602,Z4105,Z602,Z602⟩,Z1520,Z2371,Z3611⟩,⟨Z780,Z1712,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3826⟩⟩,⟨⟨⟨Z178,(R Z3951 u107 107),Z178,Z178⟩,(R Z1040 u92 92),(R u37 Z1970 37),Z2909⟩,⟨⟨Z478,Z4030,Z478,Z478⟩,Z1222,(R Z2169 u122 122),Z3335⟩,⟨⟨Z650,(R (R Z4126 u107 107) u115 115),Z650,Z650⟩,Z1544,Z2388,Z3665⟩,⟨Z797,Z1774,(R u60 Z2655 60),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,Z807,(R (R Z1812 u107 107) u115 115),(R u60 Z2667 60)⟩,⟨⟨Z184,Z3957,Z184,Z184⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u57 Z2917 57)⟩,⟨⟨Z489,Z4037,Z489,Z489⟩,Z1228,(R (R Z2194 u44 44) u59 59),Z3357⟩,⟨⟨(R Z666 u69 69),(R (R Z4132 u107 107) u127 127),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1551,Z2395,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3900,(R u1 Z40 1),(R u1 Z40 1)⟩,Z827,Z1862,Z2769⟩,⟨⟨Z305,Z3976,Z305,Z305⟩,(R u85 Z1106 85),Z2026,(R u57 Z3112 57)⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,(R u123 (R u91 Z1385 91) 123),Z2329,Z3500⟩,⟨⟨Z713,(R Z4160 u127 127),Z713,Z713⟩,Z1606,(R (R Z2458 u44 44) u64 64),Z3737⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3920,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u114 Z929 114),(R u101 Z1895 101),Z2814⟩,⟨⟨Z376,Z3996,Z376,Z376⟩,(R u85 Z1158 85),Z2050,(R Z3210 u122 122)⟩,⟨⟨Z565,(R Z4090 u115 115),Z565,Z565⟩,(R (R Z1496 u89 89) u125 125),Z2351,Z3564⟩,⟨Z749,(R Z1654 u92 92),Z2482,Z3784⟩⟩,⟨⟨⟨Z154,(R Z3939 u127 127),Z154,Z154⟩,Z1018,(R u101 Z1934 101),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1203,(R Z2138 u44 44),Z3318⟩,⟨⟨Z613,Z4112,Z613,Z613⟩,Z1530,Z2376,Z3632⟩,⟨Z785,Z1749,Z2600,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1821,Z2692⟩,⟨⟨Z188,Z3962,Z188,Z188⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,(R u57 Z1245 57),Z2264,Z3424⟩,⟨⟨Z671,Z4137,Z671,Z671⟩,Z1563,Z2401,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z847 1) 21),Z1867,(R Z2778 u50 50)⟩,⟨⟨Z331,Z3981,Z331,Z331⟩,(R u85 Z1110 85),Z2031,(R Z3179 u64 64)⟩,⟨⟨Z521,Z4075,Z521,Z521⟩,(R u60 (R u28 Z1407 28) 60),Z2336,Z3512⟩,⟨⟨Z720,(R Z4167 u127 127),Z720,Z720⟩,(R Z1630 u64 64),Z2462,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z957 u27 27),(R u101 (R Z1904 u69 69) 101),Z2829⟩,⟨⟨Z397,Z4000,Z397,Z397⟩,(R u85 Z1168 85),Z2056,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4096,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1510,Z2361,Z3582⟩,⟨Z772,Z1659,Z2486,Z3810⟩⟩,⟨⟨⟨Z162,Z3943,Z162,Z162⟩,Z1025,(R u101 Z1940 101),Z2899⟩,⟨⟨Z463,Z4022,Z463,Z463⟩,Z1215,(R Z2143 u44 44),Z3323⟩,⟨⟨(R Z617 u92 92),(R Z4117 u115 115),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1537,Z2380,Z3645⟩,⟨Z790,(R u114 Z1754 114),(R Z2616 u59 59),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z816,(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z261,Z3967,Z261,Z261⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z500,Z4046,Z500,Z500⟩,(R u28 Z1300 28),(R (R Z2273 u107 107) u124 124),Z3430⟩,⟨⟨Z683,(R Z4149 u115 115),Z683,Z683⟩,(R u91 Z1580 91),Z2417,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R u37 Z1873 37),Z2793⟩,⟨⟨Z344,Z3987,Z344,Z344⟩,Z1129,Z2042,Z3183⟩,⟨⟨Z539,Z4080,Z539,Z539⟩,(R u60 (R u28 Z1413 28) 60),Z2342,Z3521⟩,⟨Z727,Z1640,Z2471,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z979 91),(R u37 Z1908 37),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z402,Z4007,Z402,Z402⟩,Z1180,Z2060,Z3305⟩,⟨⟨Z596,(R Z4102 u127 127),Z596,Z596⟩,Z1516,Z2368,Z3602⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),(R u114 Z2580 114),Z3823⟩⟩,⟨⟨⟨Z175,Z3948,Z175,Z175⟩,(R Z1037 u92 92),(R u37 Z1960 37),Z2906⟩,⟨⟨Z474,(R Z4027 u115 115),Z474,Z474⟩,Z1219,(R (R Z2166 u105 105) u122 122),Z3328⟩,⟨⟨(R Z643 u5 5),Z4122,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1541,Z2385,Z3658⟩,⟨Z794,Z1765,(R u60 Z2652 60),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z821,Z1855,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,(R Z3971 u107 107),Z288,Z288⟩,Z1102,Z2019,(R u57 Z2956 57)⟩,⟨⟨Z504,Z4066,Z504,Z504⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2304 101),Z3458⟩,⟨⟨Z694,Z4154,Z694,Z694⟩,Z1587,Z2437,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z924 114),(R u101 Z1890 101),Z2806⟩,⟨⟨(R Z352 u69 69),Z3992,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1142 21),Z2046,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u91 Z546 91),(R Z4084 u107 107),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u21 Z1458 21),Z2346,Z3545⟩,⟨Z741,Z1647,Z2476,Z3764⟩⟩,⟨⟨⟨Z139,Z3934,Z139,Z139⟩,(R u28 Z997 28),(R u37 Z1913 37),Z2865⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,Z1196,(R u57 Z2076 57),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z604,(R Z4107 u115 115),Z604,Z604⟩,Z1521,Z2372,Z3612⟩,⟨Z781,Z1723,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3827⟩⟩,⟨⟨⟨Z179,Z3952,Z179,Z179⟩,(R Z1041 u92 92),(R u37 Z1971 37),Z2910⟩,⟨⟨Z479,Z4032,Z479,Z479⟩,Z1223,Z2181,Z3337⟩,⟨⟨Z654,(R Z4127 u107 107),Z654,Z654⟩,Z1545,Z2389,Z3666⟩,⟨Z798,Z1782,(R u60 Z2656 60),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,Z808,(R (R Z1817 u107 107) u115 115),(R u114 Z2685 114)⟩,⟨⟨Z185,Z3959,Z185,Z185⟩,(R u85 Z1061 85),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z491,Z4038,Z491,Z491⟩,Z1230,(R (R Z2195 u44 44) u59 59),Z3390⟩,⟨⟨(R Z668 u69 69),(R Z4134 u115 115),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1553,Z2398,Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3901,(R u1 Z43 1),(R u1 Z43 1)⟩,Z830,Z1864,Z2773⟩,⟨⟨Z308,Z3977,Z308,Z308⟩,(R u85 Z1107 85),Z2028,(R u57 Z3117 57)⟩,⟨⟨Z512,(R Z4072 u115 115),Z512,Z512⟩,(R u123 (R u91 Z1386 91) 123),Z2330,Z3501⟩,⟨⟨Z715,(R Z4161 u127 127),Z715,Z715⟩,Z1609,(R Z2459 u64 64),Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,Z930,(R u101 Z1896 101),Z2815⟩,⟨⟨Z377,(R Z3997 u107 107),Z377,Z377⟩,(R u85 Z1159 85),Z2051,Z3225⟩,⟨⟨Z566,Z4092,Z566,Z566⟩,Z1500,Z2353,Z3566⟩,⟨Z751,(R Z1655 u92 92),Z2483,Z3787⟩⟩,⟨⟨⟨Z159,Z3940,Z159,Z159⟩,Z1019,(R u101 Z1936 101),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4019,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1204,(R Z2139 u44 44),Z3319⟩,⟨⟨(R Z614 u92 92),(R Z4113 u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1532,Z2377,Z3635⟩,⟨Z786,(R u114 Z1750 114),Z2606,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z813,Z1824,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z189,Z3963,Z189,Z189⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z497,(R Z4043 u115 115),Z497,Z497⟩,(R Z1256 u27 27),Z2267,Z3425⟩,⟨⟨Z674,Z4139,Z674,Z674⟩,Z1569,Z2402,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z849 1) 21),Z1868,(R u114 Z2790 114)⟩,⟨⟨Z332,Z3982,Z332,Z332⟩,(R u85 Z1111 85),Z2033,(R Z3180 u64 64)⟩,⟨⟨Z525,Z4077,Z525,Z525⟩,(R u60 (R u28 Z1409 28) 60),Z2339,Z3515⟩,⟨Z721,Z1634,Z2464,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z967 91),Z1905,Z2830⟩,⟨⟨Z399,(R Z4003 u115 115),Z399,Z399⟩,(R u85 Z1169 85),Z2057,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z592,Z4099,Z592,Z592⟩,Z1513,Z2362,Z3583⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),Z2487,Z3816⟩⟩,⟨⟨⟨Z172,Z3944,Z172,Z172⟩,Z1027,(R u101 Z1941 101),Z2901⟩,⟨⟨Z466,Z4023,Z466,Z466⟩,Z1216,Z2156,Z3325⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,Z1538,Z2381,Z3651⟩,⟨Z791,(R u114 Z1755 114),(R Z2618 u59 59),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,Z817,(R Z1844 u44 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z262,Z3968,Z262,Z262⟩,Z1076,Z2009,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z501,Z4048,Z501,Z501⟩,Z1313,(R u37 Z2278 37),Z3432⟩,⟨⟨Z687,(R Z4150 u115 115),Z687,Z687⟩,Z1582,(R (R Z2429 u107 107) u127 127),Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3911 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,(R u37 Z1879 37),(R u114 Z2796 114)⟩,⟨⟨Z346,Z3988,Z346,Z346⟩,(R u21 Z1131 21),Z2043,(R Z3184 u64 64)⟩,⟨⟨(R u91 Z541 91),Z4081,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u60 (R u28 Z1414 28) 60),Z2343,Z3524⟩,⟨Z730,Z1641,Z2472,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3930 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z985 u115 115),(R u37 Z1909 37),Z2859⟩,⟨⟨Z403,Z4008,Z403,Z403⟩,Z1182,Z2061,Z3306⟩,⟨⟨Z598,Z4103,Z598,Z598⟩,Z1518,Z2369,Z3608⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),(R u114 Z2583 114),Z3824⟩⟩,⟨⟨⟨Z176,Z3949,Z176,Z176⟩,Z1038,(R u37 Z1961 37),Z2907⟩,⟨⟨Z475,Z4028,Z475,Z475⟩,Z1220,(R (R Z2167 u105 105) u122 122),Z3331⟩,⟨⟨Z645,(R Z4123 u127 127),Z645,Z645⟩,Z1542,Z2386,Z3661⟩,⟨Z795,Z1770,Z2653,Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,Z822,Z1857,Z2753⟩,⟨⟨Z290,Z3972,Z290,Z290⟩,(R u85 Z1103 85),Z2022,(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z505,Z4067,Z505,Z505⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u101 Z2311 101),Z3467⟩,⟨⟨Z697,Z4155,Z697,Z697⟩,(R u91 Z1591 91),Z2439,Z3724⟩⟩,⟨⟨⟨Z87,(R Z3917 u127 127),Z87,Z87⟩,(R u114 Z925 114),(R u101 Z1891 101),Z2811⟩,⟨⟨Z363,Z3993,Z363,Z363⟩,(R u21 Z1144 21),Z2047,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u91 Z550 91),Z4085,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u85 Z1475 85),Z2347,Z3546⟩,⟨Z746,Z1648,Z2477,Z3769⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,(R u28 Z1007 28),(R u37 Z1915 37),Z2871⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R u57 Z2080 57),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z606,Z4108,Z606,Z606⟩,Z1524,Z2373,Z3613⟩,⟨Z782,Z1727,(R u114 (R Z2590 u113 113) 114),Z3828⟩⟩,⟨⟨⟨Z181,(R Z3954 u115 115),Z181,Z181⟩,(R u21 Z1045 21),(R u37 Z1972 37),Z2911⟩,⟨⟨Z480,(R Z4033 u127 127),Z480,Z480⟩,Z1225,Z2188,Z3339⟩,⟨⟨Z656,(R Z4128 u107 107),Z656,Z656⟩,Z1546,Z2390,Z3668⟩,⟨Z804,Z1785,(R u60 Z2664 60),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
