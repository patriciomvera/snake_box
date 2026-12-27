import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 57349) (lf 57349)) (node (lf 11342749833) (lf 13087703092) (lf 11342749833) (lf 11342749833)) (lf 1794253) (lf 128108608659657)) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607913) (lf 131954818023496) (lf 132504104607913) (lf 132504104607913)) (lf 114912724066449) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 14967070875) (lf 8389566565)) (node (node (lf 1318945) (lf 10940039198) (lf 1318945) (lf 1318945)) (lf 1441187619047702560) (lf 53332555735073) (lf 9445872513900345131196))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064430754) (lf 117659958689846) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14027432133) (lf 132506789159081)) (node (node (lf 6493974569610265067656) (lf 3490145) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 15772418144) (lf 1482805) (lf 1482805)) (lf 761939) (lf 13577312605488510795824)) (node (node (lf 10404369013426366930962) (lf 109960827043856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139101174472891) (lf 139103322218715) (lf 8523800679)) (node (node (lf 106113677910173) (lf 1376291) (lf 106113677910173) (lf 106113677910173)) (lf 1614019) (lf 6913040483) (lf 140204578824383))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1543626759) (lf 1543626759)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (lf 7449731143) (lf 62129722662957)) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 139653412798566) (lf 12282388647) (lf 12282388647)) (lf 122609976533143) (lf 958515)) (node (node (lf 51129505521685) (lf 12885426200) (lf 51129505521685) (lf 51129505521685)) (lf 35738356244535) (lf 53332689936415) (lf 2039929)) (node (node (lf 55528894341157) (lf 15301640227) (lf 55528894341157) (lf 55528894341157)) (lf 1026932878448541828) (lf 9003074085041039229092) (lf 141304358904001))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452239) (lf 1925187) (lf 16040452239) (lf 16040452239)) (lf 62128917192783) (lf 8855504637150434525356)) (node (node (lf 85771907383428) (lf 3539315) (lf 85771907383428) (lf 85771907383428)) (lf 16711688361) (lf 991305) (lf 2056439)) (node (node (lf 52229017165847) (lf 11275567132) (lf 52229017165847) (lf 52229017165847)) (lf 140200686117039) (lf 140202833862815) (lf 16980598971)) (node (node (lf 56628540137479) (lf 1376323) (lf 56628540137479) (lf 56628540137479)) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 3227907)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1925327) (lf 132506789404841)) (node (node (lf 25840603766799) (lf 3490133) (lf 25840603766799) (lf 25840603766799)) (node (lf 8855301943827497320616) (lf 123159664394326) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123709085524113) (lf 131407143362735)) (node (node (lf 118209782145159) (lf 3441023) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860085) (lf 6510321755) (lf 7852564533)) (node (node (lf 18144022437905) (lf 105563719991326) (lf 18144022437905) (lf 18144022437905)) (lf 12953575601) (lf 141302345490641) (lf 9445872510601273245884))) (node (node (node (lf 11074084997) (lf 3211559) (lf 11074084997) (lf 11074084997)) (node (lf 4094009381) (lf 12214689846) (lf 4094009381) (lf 4094009381)) (lf 14832738501) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 3391845) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716799950764785684) (lf 139653010145376) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 6241804309) (lf 132507192107217)) (node (node (lf 120407194837147) (lf 15771762704) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 123709890863261) (lf 7986798647)) (node (node (lf 123705863938193) (lf 12214255651) (lf 123705863938193) (lf 123705863938193)) (lf 1613893) (lf 59930430971941) (lf 9445881521099733975230))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 4228243471) (lf 136352327729216) (lf 4228243471) (lf 4228243471)) (lf 7449731087) (lf 68726792429613)) (node (node (lf 1677893651) (lf 3342703) (lf 1677893651) (lf 1677893651)) (node (lf 12282290327) (lf 16644923512) (lf 12282290327) (lf 12282290327)) (lf 1108003719927611542) (lf 1007715)) (node (node (lf 88521223397525) (lf 14362001432) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956087) (lf 69825364418639) (lf 17249018101)) (node (node (lf 10773348923200854310916) (lf 1925283) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 98530627489893313900199942) (lf 9003074085041038983332) (lf 141304224751809))) (node (node (node (lf 110512261111943) (lf 3547567) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446959) (lf 16643981379) (lf 62126769446959) (lf 62126769446959)) (lf 62127843418129) (lf 69826572574823)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 8120967193) (lf 2056419)) (node (node (lf 88521357615255) (lf 10469531676) (lf 88521357615255) (lf 88521357615255)) (lf 140200551833775) (lf 140202699579599) (lf 9372081034554964132026)) (node (node (lf 127005875314855) (lf 15033761888) (lf 127005875314855) (lf 127005875314855)) (lf 110514274869385) (lf 1908841) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 1417379) (lf 131953475846196) (lf 1417379) (lf 1417379)) (lf 1679437) (lf 136905372803301)) (node (node (lf 113810124972175) (lf 3539287) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187603) (lf 15772336214) (lf 3557187603) (lf 3557187603)) (lf 1728595) (lf 8855513644349823500462)) (node (node (lf 1677910037) (lf 9663873040) (lf 1677910037) (lf 1677910037)) (lf 68723839311925) (lf 8389402717) (lf 16712114357)) (node (node (lf 18143888220177) (lf 117658348077086) (lf 18143888220177) (lf 18143888220177)) (lf 12953559201) (lf 123709890896033) (lf 14093884496544902398014))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 138550679928886) (lf 15906250925) (lf 15906250925)) (lf 14832738445) (lf 1007723)) (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (node (lf 12148056213) (lf 136354743648356) (lf 12148056213) (lf 12148056213)) (lf 565269) (lf 9445818464107210014928)) (node (node (lf 120409073901723) (lf 139647641436176) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 1135030266232520860) (lf 16712130775)) (node (node (lf 303139) (lf 1335363) (lf 303139) (lf 303139)) (lf 6778560517) (lf 107598678076773038304280612) (lf 141304359002361))) (node (node (node (lf 11208351879) (lf 3473719) (lf 11208351879) (lf 11208351879)) (node (lf 12819243183) (lf 13423370312) (lf 12819243183) (lf 12819243183)) (lf 14966972615) (lf 132507057823949)) (node (node (lf 1946361877) (lf 3457393) (lf 1946361877) (lf 1946361877)) (node (lf 12282405033) (lf 17047576702) (lf 12282405033) (lf 12282405033)) (lf 991319) (lf 811059)) (node (node (lf 6936696433977169445004) (lf 876568) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705591) (lf 123710025195735) (lf 2056315)) (node (node (lf 125906229469349) (lf 16644333688) (lf 125906229469349) (lf 125906229469349)) (lf 127008023060679) (lf 108203214755541699262988326) (lf 141303956250849))) (node (node (node (lf 110512261177481) (lf 3211591) (lf 110512261177481) (lf 110512261177481)) (node (lf 11216124826914795126800) (lf 17046683715) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 101553310987325458780586000) (lf 69826572574767)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 12819341499) (lf 8255135771) (lf 1859763)) (node (node (lf 87421577519247) (lf 123155772080156) (lf 87421577519247) (lf 87421577519247)) (lf 9371810785588751548590) (lf 9371954918371161194702) (lf 14020088513050675216444)) (node (node (lf 127005875298439) (lf 1925288) (lf 127005875298439) (lf 127005875298439)) (lf 936859236700815496) (lf 66528037642343) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3490077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1532079) (lf 105565330604086) (lf 1532079) (lf 1532079)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 1187857) (lf 3211615) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (lf 14698602707) (lf 62129856946225)) (node (node (lf 10330320810210796666888) (lf 98965710602256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570810925) (lf 6241755165) (lf 2023543)) (node (node (lf 35736342700049) (lf 131951999451166) (lf 35736342700049) (lf 35736342700049)) (lf 565315) (lf 1153045214564941984) (lf 141304358985967))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218125) (lf 109964048269376) (lf 15906218125) (lf 15906218125)) (lf 5436465223) (lf 2056427)) (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 15772467302) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6376054807) (lf 9445818464106941382832)) (node (node (lf 981886983818403986) (lf 1335320) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401697964) (lf 69825498701915) (lf 17114783927)) (node (node (lf 1351843) (lf 14362001443) (lf 1351843) (lf 1351843)) (lf 125907571875973) (lf 130307497681093) (lf 141304358969585))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 15033983072) (lf 11745419407) (lf 11745419407)) (lf 16040714383) (lf 132507057627309)) (node (node (lf 3557007381) (lf 3391859) (lf 3557007381) (lf 3557007381)) (node (lf 16711606441) (lf 138555109113976) (lf 16711606441) (lf 16711606441)) (lf 8120885273) (lf 2056437)) (node (node (lf 8117414155484147122316) (lf 16912449560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216607263) (lf 140202833862871) (lf 8523833435)) (node (node (lf 6641602578041397330052) (lf 17046986878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 118211393151111) (lf 128108608413863) (lf 9482770506747171700928))) (node (node (node (lf 42333143965709) (lf 3244363) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030849681) (lf 125357748158536) (lf 132503030849681) (lf 132503030849681)) (lf 132506252353743) (lf 140203907735783)) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (lf 16845889723) (lf 16846135515) (lf 8389599349)) (node (node (lf 8191075032088930599054) (lf 131951865233436) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356260913) (lf 53332690051105) (lf 139105067180221)) (node (node (lf 11342766245) (lf 17047027838) (lf 11342766245) (lf 11342766245)) (lf 1044949476249731208) (lf 66527500738633) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 155653) (lf 155653)) (node (lf 11879653513) (lf 109963242962996) (lf 11879653513) (lf 11879653513)) (lf 1925325) (lf 128108608659625)) (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030800529) (lf 136352864600136) (lf 132503030800529) (lf 132503030800529)) (lf 132506252353741) (lf 132507191861423)) (node (node (lf 100615985488007) (lf 3359103) (lf 100615985488007) (lf 100615985488007)) (lf 35738222026805) (lf 14698569883) (lf 1024117)) (node (node (lf 18144022470681) (lf 11275583518) (lf 18144022470681) (lf 18144022470681)) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 9445872513900345000124))) (node (node (node (lf 78582687194285503361908741) (lf 3227941) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3288703013) (lf 123157516910646) (lf 3288703013) (lf 3288703013)) (lf 14832771277) (lf 136904835670185)) (node (node (lf 7674566190327676371080) (lf 3514795) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538661834789) (lf 131956428636256) (lf 33538661834789) (lf 33538661834789)) (lf 680005) (lf 13577312605488242360368)) (node (node (lf 10404369013426501148690) (lf 117657408552976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399665309) (lf 123709890977949) (lf 8523800663)) (node (node (lf 123705863954589) (lf 1376419) (lf 123705863954589) (lf 123705863954589)) (lf 1630403) (lf 15504023779) (lf 140203773386943))) (node (node (node (lf 2617434119) (lf 3424565) (lf 2617434119) (lf 2617434119)) (node (lf 4228243495) (lf 12885778496) (lf 4228243495) (lf 4228243495)) (lf 5302181903) (lf 68727060930637)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 16107044971) (lf 12282388631) (lf 12282388631)) (lf 1108007568553951430) (lf 1007735)) (node (node (lf 51131384602653) (lf 548888) (lf 51131384602653) (lf 51131384602653)) (lf 69823350956091) (lf 69825498701855) (lf 1693419988264583272)) (node (node (lf 55528894275589) (lf 15302156388) (lf 55528894275589) (lf 55528894275589)) (lf 1630279) (lf 8707908163813707907236) (lf 141304358772929))) (node (node (node (lf 40133852209157) (lf 3473729) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959783715618958) (lf 1597547) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 62127843434513) (lf 9298240007368015970476)) (node (node (lf 98966516703378) (lf 3252619) (lf 98966516703378) (lf 98966516703378)) (lf 105565331554472) (lf 598041) (lf 2023651)) (node (node (lf 86441664369572614550798358) (lf 98966515908636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117023) (lf 140202699612375) (lf 17114816731)) (node (node (lf 10846928735012479320070) (lf 1597608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 385069) (lf 126455917625396) (lf 385069) (lf 385069)) (lf 1794243) (lf 136904835915977)) (node (node (lf 43432789811215) (lf 3539285) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (lf 132506252353681) (lf 140203773255855)) (node (node (lf 819742003734659206) (lf 3473791) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723570860061) (lf 8389369947) (lf 958517)) (node (node (lf 35736342749209) (lf 10603749406) (lf 35736342749209) (lf 35736342749209)) (lf 12953575585) (lf 123710025113761) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3227943) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 15772074038) (lf 7315234853) (lf 7315234853)) (lf 15906480325) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 3424613) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363716796102272647188) (lf 126459138850916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 5570600981) (lf 141303419363537)) (node (node (lf 120407060603027) (lf 131951059927056) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 139103322218653) (lf 7986667575)) (node (node (lf 123708011454621) (lf 12215148598) (lf 123708011454621) (lf 123708011454621)) (lf 6778593349) (lf 57731139018789) (lf 9445881521099197104318))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 138551351017536) (lf 7449468943) (lf 7449468943)) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 29139004465171) (lf 3375473) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 16912449643) (lf 105015642742935) (lf 105015642742935)) (lf 1108007568553853078) (lf 1007699)) (node (node (lf 103914654638235) (lf 15033171992) (lf 103914654638235) (lf 103914654638235)) (lf 35738356146207) (lf 69825364418591) (lf 16712114409)) (node (node (lf 95119098552453) (lf 16107044899) (lf 95119098552453) (lf 95119098552453)) (lf 118211393167559) (lf 1892455) (lf 141304224686305))) (node (node (node (lf 92918464454789) (lf 3178821) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416605713) (lf 16644595832) (lf 35737416605713) (lf 35737416605713)) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 30238247673875) (lf 3449251) (lf 30238247673875) (lf 30238247673875)) (lf 4228341787) (lf 8120770585) (lf 2056403)) (node (node (lf 88521357615247) (lf 13087506460) (lf 88521357615247) (lf 88521357615247)) (lf 140200551833759) (lf 122609976598687) (lf 2072701)) (node (node (lf 127004935774343) (lf 15302197348) (lf 127004935774343) (lf 127004935774343)) (lf 128107132035271) (lf 62129454243941) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3293467) (lf 1597575) (lf 1597575)) (node (lf 1532077) (lf 136351522422836) (lf 1532077) (lf 1532077)) (lf 5436448837) (lf 132506789388489)) (node (node (lf 927828394321764486) (lf 3391835) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (lf 712787) (lf 9372026984762365821102)) (node (node (lf 2214797335) (lf 85771570872336) (lf 2214797335) (lf 2214797335)) (lf 35738221912093) (lf 6510321693) (lf 16980549861)) (node (node (lf 35736342732825) (lf 123155906297886) (lf 35736342732825) (lf 35736342732825)) (lf 12953460897) (lf 141302345474209) (lf 14093884496544365527102))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 12684992677) (lf 139650191573046) (lf 12684992677) (lf 12684992677)) (lf 15906480269) (lf 1941739)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 138553766936676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6241689621) (lf 9445818464107210014896)) (node (node (lf 837756402579759250) (lf 10469212184) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 1135028616763637916) (lf 16712130743)) (node (node (lf 319523) (lf 1597603) (lf 319523) (lf 319523)) (lf 97926681079912863791333380) (lf 107598678058756990325784612) (lf 141304359002353))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (node (lf 11879702671) (lf 14362001475) (lf 11879702671) (lf 11879702671)) (lf 16040714439) (lf 132507057823917)) (node (node (lf 29138736029701) (lf 3482023) (lf 29138736029701) (lf 29138736029701)) (node (lf 16711606453) (lf 136355548954736) (lf 16711606453) (lf 16711606453)) (lf 712729) (lf 679987)) (node (node (lf 8117288054694580748428) (lf 1925144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 140202833862875) (lf 8523849851)) (node (node (lf 125905424130181) (lf 16912449571) (lf 125905424130181) (lf 125905424130181)) (lf 118210990497927) (lf 108203214782563847118569510) (lf 141303956250817))) (node (node (node (lf 756683911430455428) (lf 3227975) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318524493969) (lf 17047249022) (lf 97318524493969) (lf 97318524493969)) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (lf 12685107355) (lf 104576584825608357357961242) (lf 1728691)) (node (node (lf 105014032031895) (lf 125354795368476) (lf 105014032031895) (lf 105014032031895)) (lf 9371810785588751548574) (lf 9371954918371161129118) (lf 14020088513050138345532)) (node (node (lf 6715398561535624495238) (lf 16107503728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560226109437932765320) (lf 62129454243913) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3359007) (lf 1089541) (lf 1089541)) (node (lf 1925295) (lf 12214362166) (lf 1925295) (lf 1925295)) (lf 7315497029) (lf 128108474212521)) (node (node (lf 82209907429036952849072136) (lf 3318163) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12148170899) (lf 125359358771296) (lf 12148170899) (lf 12148170899)) (lf 14430134419) (lf 62129722695729)) (node (node (lf 1269787) (lf 100065222246416) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 8389369885) (lf 8523817079)) (node (node (lf 53330676293657) (lf 136350046027806) (lf 53330676293657) (lf 53330676293657)) (lf 581699) (lf 1153045214564843680) (lf 141304358985951))) (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 6376005711) (lf 1941613)) (node (node (lf 12013723795) (lf 3539303) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 131956831289446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 103367511432038389123694614) (lf 9445818463007429755056)) (node (node (lf 981886983952621714) (lf 1376280) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808194401697948) (lf 69825498701911) (lf 16577781975)) (node (node (lf 1368227) (lf 14362632278) (lf 1368227) (lf 1368227)) (lf 125907840311429) (lf 130307766132933) (lf 141304358969569))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 15301640259) (lf 16040452263) (lf 16040452263)) (lf 8781650092566125265038) (lf 139104127590605)) (node (node (lf 3556941829) (lf 3424627) (lf 3556941829) (lf 3556941829)) (node (lf 12953493673) (lf 139654620758136) (lf 12953493673) (lf 12953493673)) (lf 794697) (lf 2007267)) (node (node (lf 8117414157133615890572) (lf 17046683672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200686117051) (lf 123710025162911) (lf 8523833403)) (node (node (lf 8412526040113556504708) (lf 12080971828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 127007486173319) (lf 131407143297191) (lf 9482770506746634698944))) (node (node (node (lf 9887797121270329483268) (lf 3260747) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390276241) (lf 126457259802696) (lf 97318390276241) (lf 97318390276241)) (lf 123709085573265) (lf 132507192058063)) (node (node (lf 47832446984199) (lf 3441021) (lf 47832446984199) (lf 47832446984199)) (lf 12550824091) (lf 14832853147) (lf 8121131109)) (node (node (lf 8191210140627843104918) (lf 136349911810076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221944865) (lf 6510338129) (lf 141304224522429)) (node (node (lf 11879653543) (lf 100067638165556) (lf 11879653543) (lf 11879653543)) (lf 12175328519692063703106) (lf 13282196226605860044872) (lf 3293449))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15637815465) (lf 117659824472116) (lf 15637815465) (lf 15637815465)) (lf 1695939) (lf 136905372803303)) (node (node (lf 918828892453732493) (lf 3391829) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607889) (lf 138551887888456) (lf 132504104607889) (lf 132504104607889)) (lf 123709085556881) (lf 140203773452495)) (node (node (lf 118208171532423) (lf 3383707) (lf 118208171532423) (lf 118208171532423)) (lf 35738222026781) (lf 9224371956933029675162) (lf 8389566517)) (node (node (lf 18144022470673) (lf 98966650126366) (lf 18144022470673) (lf 18144022470673)) (lf 1441187619047604256) (lf 141302345490653) (lf 9445872513899808129212))) (node (node (node (lf 9463472261) (lf 3260709) (lf 9463472261) (lf 9463472261)) (node (lf 4094042157) (lf 125356540198966) (lf 4094042157) (lf 4094042157)) (lf 15906513101) (lf 9150666052579048063144)) (node (node (lf 7674638247921714299016) (lf 3539297) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11363464594523139899412) (lf 136354475212896) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 679957) (lf 13577312604388730732592)) (node (node (lf 87421711769747) (lf 123154966773776) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 139103053766813) (lf 8523800631)) (node (node (lf 123705863954577) (lf 12080021539) (lf 123705863954577) (lf 123705863954577)) (lf 1728707) (lf 8634112179769926238370) (lf 9445881521099734106334))) (node (node (node (lf 4764917767) (lf 3473717) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 15772155968) (lf 3154436111) (lf 3154436111)) (lf 7449862223) (lf 68727060930605)) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 16108052592) (lf 12819292327) (lf 12819292327)) (lf 999917328870719638) (lf 974931)) (node (node (lf 85837127663781805736280084) (lf 1597464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356211759) (lf 69825364451415) (lf 17249018103)) (node (node (lf 10773132750418740527108) (lf 15436374118) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630687948871) (lf 9003056068993060733092) (lf 141304224751857))) (node (node (node (lf 9740205138888510980100) (lf 3506497) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 16107044931) (lf 1450033) (lf 1450033)) (lf 62127843418185) (lf 9298226494919463764140)) (node (node (lf 98966046916740) (lf 3375481) (lf 98966046916740) (lf 98966046916740)) (lf 136352328237236) (lf 991257) (lf 2023635)) (node (node (lf 86441664369572614550798350) (lf 100066027552796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 140200551866551) (lf 122610245099679) (lf 17114816699)) (node (node (lf 10847144907794593103878) (lf 13423149128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1646665) (lf 9076870068535266164902) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 10994736881380318609442) (lf 12080472116) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1925339) (lf 136904835915945)) (node (node (lf 87420906365063) (lf 3424599) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (lf 8855378520966094717072) (lf 9372026984762366017742)) (node (node (lf 963870385950048390) (lf 3506559) (lf 963870385950048390) (lf 963870385950048390)) (lf 35738221977645) (lf 68725718605853) (lf 16980582645)) (node (node (lf 35736342749201) (lf 13087522846) (lf 35736342749201) (lf 35736342749201)) (lf 17248559295) (lf 141302345490593) (lf 14093884496544902529118))) (node (node (node (lf 10000375941) (lf 3309863) (lf 10000375941) (lf 10000375941)) (node (lf 7315365933) (lf 131953610063926) (lf 7315365933) (lf 7315365933)) (lf 13758931085) (lf 909419)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764670996) (lf 15772450916) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 761925) (lf 132507057856721)) (node (node (lf 120409073885339) (lf 136349106503696) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 139103053652125) (lf 17114800375)) (node (node (lf 123708011454609) (lf 12885426211) (lf 123708011454609) (lf 123708011454609)) (lf 4899512325) (lf 59930162274341) (lf 9445881518900173848766))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 139650862661696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14966989007) (lf 110016824868412175078228012)) (node (node (lf 3556941843) (lf 3408241) (lf 3556941843) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 16913358972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 794711) (lf 1007667)) (node (node (lf 103914654638229) (lf 15301640216) (lf 103914654638229) (lf 103914654638229)) (lf 69823350956079) (lf 69825364353055) (lf 17249018089)) (node (node (lf 125905692598437) (lf 16107462768) (lf 125905692598437) (lf 125905692598437)) (lf 127007486189767) (lf 108203214782563847118798918) (lf 141304224686273))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446957) (lf 16912449603) (lf 62126769446957) (lf 62126769446957)) (lf 62127843385361) (lf 62129856897071)) (node (node (lf 30238650343447) (lf 3473785) (lf 30238650343447) (lf 30238650343447)) (lf 8254873627) (lf 1794139) (lf 2056371)) (node (node (lf 105014166282395) (lf 109961632350236) (lf 105014166282395) (lf 105014166282395)) (lf 140200551768223) (lf 140202699579551) (lf 14020088513050675347548)) (node (node (lf 127005875364007) (lf 15436415078) (lf 127005875364007) (lf 127005875364007)) (lf 114912455614601) (lf 66527500755045) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 1925293) (lf 138550545711156) (lf 1925293) (lf 1925293)) (lf 6241787981) (lf 132506789388457)) (node (node (lf 927837190414786694) (lf 3277149) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3691405331) (lf 136353804124246) (lf 3691405331) (lf 3691405331)) (lf 745555) (lf 9372022478413690945710)) (node (node (lf 1677910025) (lf 10939924496) (lf 1677910025) (lf 1677910025)) (lf 68723839311917) (lf 68725987057693) (lf 16980549813)) (node (node (lf 35736342732817) (lf 126454441230366) (lf 35736342732817) (lf 35736342732817)) (lf 17248559265) (lf 1153045214564942032) (lf 14093884494345342271550))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 12885450816) (lf 15906218149) (lf 15906218149)) (lf 8707854109071898083468) (lf 1958123)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (lf 12544308438262308438036) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 10603446296) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 1135030266232406172) (lf 17114783975)) (node (node (lf 417827) (lf 13422362659) (lf 417827) (lf 417827)) (lf 125907840344261) (lf 107598678076771388835266596) (lf 141304359002337))) (node (node (node (lf 11208417415) (lf 3522871) (lf 11208417415) (lf 11208417415)) (node (lf 16040468655) (lf 14362894422) (lf 16040468655) (lf 16040468655)) (lf 13893165199) (lf 139104396091597)) (node (node (lf 1677893637) (lf 3539313) (lf 1677893637) (lf 1677893637)) (node (lf 12953510057) (lf 138554572243056) (lf 12953510057) (lf 12953510057)) (lf 6510272537) (lf 111830139851395718072385586)) (node (node (lf 8117414157133615939732) (lf 16107044888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 123710025195679) (lf 8389615707)) (node (node (lf 125906229502117) (lf 16912769148) (lf 125906229502117) (lf 125906229502117)) (lf 127007083520135) (lf 108203214782563297027211302) (lf 141303956119745))) (node (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 117661166649416) (lf 132503030849705) (lf 132503030849705)) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 3375485) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 14967087323) (lf 9224480056518695862450)) (node (node (lf 105014031999119) (lf 126454307012636) (lf 105014031999119) (lf 105014031999119)) (lf 9371810785588483047582) (lf 1843297) (lf 114852565098911132447113276)) (node (node (lf 8486322021408760414342) (lf 16644374648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1044945627757707400) (lf 66528037642341) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 1532067) (lf 13087719478) (lf 1532067) (lf 1532067)) (lf 5167947789) (lf 136905372803273)) (node (node (lf 82209907429036952849055752) (lf 3375457) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550856883) (lf 126458870415456) (lf 12550856883) (lf 12550856883)) (lf 14698569875) (lf 13577312605488510992464)) (node (node (lf 32437673631771) (lf 9664225296) (lf 32437673631771) (lf 32437673631771)) (lf 68723570745373) (lf 68725718491165) (lf 8121147495)) (node (node (lf 53330676293649) (lf 138549069316126) (lf 53330676293649) (lf 53330676293649)) (lf 680003) (lf 1153045214430625952) (lf 141304358953199))) (node (node (node (lf 2617319431) (lf 3211569) (lf 2617319431) (lf 2617319431)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (lf 7449747535) (lf 68727060930661)) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 136354877866086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 122609976631495) (lf 974965)) (node (node (lf 1286173) (lf 12080021528) (lf 1286173) (lf 1286173)) (lf 9298023808193998979228) (lf 53332690001951) (lf 16577781943)) (node (node (lf 1859747) (lf 15033172003) (lf 1859747) (lf 1859747)) (lf 918844288368394372) (lf 130307497435301) (lf 141304358969537))) (node (node (node (lf 13745036271623) (lf 3375425) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819226767) (lf 15435874371) (lf 12819226767) (lf 12819226767)) (lf 1712209) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 3473779) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711688373) (lf 139654889193596) (lf 16711688373) (lf 16711688373)) (lf 991329) (lf 2007251)) (node (node (lf 1302559) (lf 86871887822876) (lf 1302559) (lf 1302559)) (lf 106115691372703) (lf 140202833862863) (lf 17114833147)) (node (node (lf 1368103) (lf 12215189558) (lf 1368103) (lf 1368103)) (lf 127008023044231) (lf 9076870068535266394310) (lf 3162371))) (node (node (node (lf 86321394720901) (lf 3293515) (lf 86321394720901) (lf 86321394720901)) (node (lf 132503030833321) (lf 13422649416) (lf 132503030833321) (lf 132503030833321)) (lf 123709085556937) (lf 132507192058031)) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16845856923) (lf 14967070931) (lf 991349)) (node (node (lf 8191210140627843104910) (lf 138548935098396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11806208975238779502624) (lf 6510321745) (lf 139104127525053)) (node (node (lf 11342766217) (lf 105565196386356) (lf 11342766217) (lf 11342766217)) (lf 1695949) (lf 132506789404901) (lf 3293453))))) (node (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 123157382692916) (lf 15637749897) (lf 15637749897)) (lf 1794255) (lf 132506789404873)) (node (node (lf 918828892453707908) (lf 3424597) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7084346957107568115856) (lf 139651399532616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 132506252353737) (lf 140203773452463)) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311931) (lf 1810525) (lf 958565)) (node (node (lf 35736342749213) (lf 100066161770526) (lf 35736342749213) (lf 35736342749213)) (lf 1441187618913386528) (lf 123710025212065) (lf 9335178535360133824700))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 7315267629) (lf 126456051843126) (lf 7315267629) (lf 7315267629)) (lf 14027432077) (lf 8855486620552901755048)) (node (node (lf 7674638256168252850316) (lf 3375461) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716799950764785700) (lf 138553498501216) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 6241804357) (lf 141303419363565)) (node (node (lf 102815008792731) (lf 126453501706256) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 139103322218701) (lf 7986798679)) (node (node (lf 123708011454623) (lf 12080930868) (lf 123708011454623) (lf 123708011454623)) (lf 1859779) (lf 1876069) (lf 9445881521099734106302))) (node (node (node (lf 4765048839) (lf 3506485) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 131954281152576) (lf 7449468967) (lf 7449468967)) (lf 6375989263) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819292311) (lf 16643981419) (lf 12819292311) (lf 12819292311)) (lf 1108007568553951382) (lf 974899)) (node (node (lf 85837127663781805736230924) (lf 13422362648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356211743) (lf 69825364451359) (lf 16712130793)) (node (node (lf 10773348927599370608674) (lf 1335403) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 56630687883271) (lf 9003074083391570215076) (lf 141304224751841))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 110510650499207) (lf 110510650499207)) (node (lf 35737416622097) (lf 16107724912) (lf 35737416622097) (lf 35737416622097)) (lf 62128917192781) (lf 1957999)) (node (node (lf 98966516703364) (lf 3408249) (lf 98966516703364) (lf 98966516703364)) (lf 4228358203) (lf 6510157849) (lf 2023603)) (node (node (lf 86441664369572614550765582) (lf 105563585773596) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 140200551866527) (lf 140202699612319) (lf 16846119099)) (node (node (lf 127005338443943) (lf 14362673238) (lf 127005338443943) (lf 127005338443943)) (lf 114912455614661) (lf 9076870067985174806694) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 1433773) (lf 15772057652) (lf 1433773) (lf 1433773)) (lf 1053962173398220994) (lf 128108608430249)) (node (node (lf 96217938927759) (lf 3490135) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959857203) (lf 14362173526) (lf 3959857203) (lf 3959857203)) (lf 8855446076609906966672) (lf 9372026984762366017710)) (node (node (lf 963870386419851398) (lf 3539327) (lf 963870386419851398) (lf 963870386419851398)) (lf 35738221977629) (lf 6510321741) (lf 16712114405)) (node (node (lf 53330676293663) (lf 109961766567966) (lf 53330676293663) (lf 53330676293663)) (lf 12953559217) (lf 141302345474257) (lf 14093884496544902529086))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 12685025453) (lf 136351656640566) (lf 12685025453) (lf 12685025453)) (lf 15906611405) (lf 876643)) (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (node (lf 12685058213) (lf 131956697071716) (lf 12685058213) (lf 12685058213)) (lf 761877) (lf 132507057660081)) (node (node (lf 120407194820755) (lf 138548129792016) (lf 120407194820755) (lf 120407194820755)) (lf 103915996946589) (lf 1008927827197264028) (lf 16712130791)) (node (node (lf 864779649745649808) (lf 12886237248) (lf 864779649745649808) (lf 864779649745649808)) (lf 6778626117) (lf 107598678076773038304280644) (lf 9408965512754617893054))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 11879702695) (lf 13422362691) (lf 11879702695) (lf 11879702695)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953510069) (lf 17046683755) (lf 12953510069) (lf 12953510069)) (lf 712777) (lf 811091)) (node (node (lf 121506840682645) (lf 15435874328) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956063) (lf 105784551419033653416149022) (lf 1153058410315284712)) (node (node (lf 99517145063557) (lf 16643981347) (lf 99517145063557) (lf 99517145063557)) (lf 113812943986823) (lf 108203214782563847118798886) (lf 141304224555201))) (node (node (node (lf 110512261111941) (lf 3162439) (lf 110512261111941) (lf 110512261111941)) (node (lf 62126769446929) (lf 16913031292) (lf 62126769446929) (lf 62126769446929)) (lf 62128917192721) (lf 69826572574799)) (node (node (lf 30238247673863) (lf 3539321) (lf 30238247673863) (lf 30238247673863)) (lf 94905178124558541550665754) (lf 6376104027) (lf 1859795)) (node (node (lf 105014166282391) (lf 117658213859356) (lf 105014166282391) (lf 105014166282391)) (lf 7084410014100092207262) (lf 140202699514015) (lf 14020088513050675347516)) (node (node (lf 127005338427527) (lf 1376363) (lf 127005338427527) (lf 127005338427527)) (lf 1044949476249747652) (lf 57731273498697) (lf 3375365)))) (node (node (node (node (lf 1597587) (lf 3440925) (lf 1597587) (lf 1597587)) (node (lf 1433763) (lf 139650057355316) (lf 1433763) (lf 1433763)) (lf 7315529805) (lf 136904835899593)) (node (node (lf 927837191354310790) (lf 3293533) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12282405043) (lf 138552827412566) (lf 12282405043) (lf 12282405043)) (lf 679955) (lf 1974385)) (node (node (lf 2214797333) (lf 11275468816) (lf 2214797333) (lf 2214797333)) (lf 68723839311901) (lf 8389369933) (lf 16443547829)) (node (node (lf 53330676293661) (lf 15771877406) (lf 53330676293661) (lf 53330676293661)) (lf 1597507) (lf 1013431976714698912) (lf 115457101795695841518534718))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (node (lf 15906349229) (lf 13087801408) (lf 15906349229) (lf 15906349229)) (lf 1695823) (lf 1925347)) (node (node (lf 14161191059) (lf 3424615) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 15435915366) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 981886983952629915) (lf 286744) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084401006900703232156) (lf 1826911) (lf 17114783959)) (node (node (lf 811043) (lf 13423108168) (lf 811043) (lf 811043)) (lf 112713432342661) (lf 107598678076773038304034852) (lf 141304359002305))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 12819226791) (lf 15033172035) (lf 12819226791) (lf 12819226791)) (lf 16040845519) (lf 139104396091565)) (node (node (lf 3556974613) (lf 3359091) (lf 3556974613) (lf 3556974613)) (node (lf 16711688375) (lf 139654083887216) (lf 16711688375) (lf 16711688375)) (lf 5839069209) (lf 2023669)) (node (node (lf 8117414157133615939724) (lf 16643981336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672799) (lf 123710025162959) (lf 8389615675)) (node (node (lf 125906229436549) (lf 17046683683) (lf 125906229436549) (lf 125906229436549)) (lf 127008023109831) (lf 131407277777095) (lf 141303419248833))) (node (node (node (lf 24740957921293) (lf 3195211) (lf 24740957921293) (lf 24740957921293)) (node (lf 132504104607919) (lf 123158724870216) (lf 132504104607919) (lf 132504104607919)) (lf 114912858284177) (lf 110620845065368920025317422)) (node (node (lf 30238650327047) (lf 3391869) (lf 30238650327047) (lf 30238650327047)) (lf 12819325083) (lf 14832853203) (lf 2007157)) (node (node (lf 7010483411371519295630) (lf 10469859356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1581121) (lf 6510338141) (lf 14020088509751603462204)) (node (node (lf 8486322024707295297670) (lf 16912810108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1044949476249747592) (lf 62129454227529) (lf 3547567)))) (node (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 1925307) (lf 109963377180726) (lf 1925307) (lf 1925307)) (lf 7315628109) (lf 136905372803241)) (node (node (lf 97317584773257) (lf 3408225) (lf 97317584773257) (lf 97317584773257)) (node (lf 12282388627) (lf 15033262176) (lf 12282388627) (lf 12282388627)) (lf 981902380672499858) (lf 13577312605488510992432)) (node (node (lf 50029859676187) (lf 13087408144) (lf 50029859676187) (lf 50029859676187)) (lf 95509714816837451367415836) (lf 105181121531399715726917660) (lf 8121147447)) (node (node (lf 88521357631633) (lf 139648580960286) (lf 88521357631633) (lf 88521357631633)) (lf 811075) (lf 1859683) (lf 141304358887647))) (node (node (node (lf 4764803079) (lf 3375413) (lf 4764803079) (lf 4764803079)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (lf 6375989319) (lf 62129722662989)) (node (node (lf 12013756563) (lf 3309929) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 138553901154406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 118211661586583) (lf 1007733)) (node (node (lf 51131384569883) (lf 12214255640) (lf 51131384569883) (lf 51131384569883)) (lf 1564735) (lf 69825498701903) (lf 16577650871)) (node (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (lf 1026930679425286276) (lf 9003074085041039229124) (lf 141304358904033))) (node (node (node (lf 40133852209159) (lf 3408193) (lf 40133852209159) (lf 40133852209159)) (node (lf 16040583343) (lf 15436636262) (lf 16040583343) (lf 16040583343)) (lf 62127843434569) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 3506547) (lf 99516339626117) (lf 99516339626117)) (lf 16711590057) (lf 794649) (lf 2007219)) (node (node (lf 52229017165851) (lf 10940022812) (lf 52229017165851) (lf 52229017165851)) (lf 140200686117047) (lf 123710025097375) (lf 16980599003)) (node (node (lf 56628540203047) (lf 12886278208) (lf 56628540203047) (lf 56628540203047)) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 3342667) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 15772221512) (lf 132504104607917) (lf 132504104607917)) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 118208171532435) (lf 3506557) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 16846151899) (lf 8121131061)) (node (node (lf 8191210140627843072142) (lf 139648446742556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1441187619047702576) (lf 6510321697) (lf 9445872513900345131228)) (node (node (lf 11879653541) (lf 12080144436) (lf 11879653541) (lf 11879653541)) (lf 1679555) (lf 136904835916005) (lf 3457297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b7e0c383470701 0x2b8626e84d11511 0xd5c571c7530f21 0xd841104ae58e4a) (w 0x23e4454435b86b6 0x1e2436c878486c3 0x1e2606b82a88f0b 0x130a454c28d0e16)) (q (w 0x212a573c7370ad2 0x2bae4028ae9920a 0x562576c8f911ed 0x1722577c42d0852) (w 0x7222e1c5c30db6 0x143ee87df1042 0x2bc6334878e8b93 0x2bce37286eb0f49))) (q (q (w 0x5260a480b50265 0x54c0ad82f30275 0x2bde36682ba95eb 0x24244298af98f22) (w 0x223444787f30fea 0x15742a9840e8fe7 0x2bee14682ba911b 0x1cdc2634afd81f2)) (q (w 0x2c06482890295ff 0x1b942654b0391ea 0x155c1e584c5898a 0x64c0688118960b) (w 0x1db457688cc960f 0x33c1544b098d3a 0x95c16281f69617 0x1f243e38a3c961b)))) (q (q (q (w 0x2a9c3ea8a4a961f 0x1b843bf4b0f961e 0x2c4e2d085cc9623 0x2c56481890511c9) (w 0x2a944cd81a71491 0x2c6647c885e962f 0x165258dc8f310ed 0x1d743c14b1d890e)) (q (w 0x1fe446b86d4963f 0x235e386874e8ff3 0x182c590c7b10e9d 0x29dc5538aa50e5e) (w 0x210a591ca9d1552 0x2ba441f484391d6 0x2c9e47c8884964b 0x251c4a6861712ad))) (q (q (w 0x2cae30d85be9653 0x24fc49d82d51281 0x1cec0f485e2965b 0xf442f14b2f87a2) (w 0x251c597893a9663 0x2cbe49f894f1292 0x2102450c8a31141 0x2cd61be8b339632)) (q (w 0x243648688a10b05 0x48e27882ed0245 0x251c49d860f165d 0xf4426442ed929e) (w 0x2504170895689e3 0x1d4c3c64b2f9276 0x221e4758886966f 0x250259cc55b098d))))) (q (q (q (q (w 0x1e3a59dc93b05b6 0x1d743c04b3d8ea6 0x15b41e984ca967f 0xf4c26244cb8e6e) (w 0x2d0e1a487909683 0x21725a2c5591681 0x1ed458f4b47920a 0x2d26574885c963f)) (q (w 0x91612482450571 0xa92124c28d0555 0x2a62152c2ad0d82 0x232a156c72d0e62) (w 0x1c3450a4b4b920a 0x1fa44014b4d8e22 0x200e5a483848fd3 0x21f23fac7f51031))) (q (q (w 0x8341fd88371136 0x2d3e1e980189033 0x1c545a8c3290f05 0x8343f6883896a7) (w 0x2d5636e84c89073 0x2d5e42088f911cd 0x2d6619987150f05 0x2d6e1fa842107ed)) (q (w 0x625aec8f91081 0x1752535c9d114d6 0x19543c245d58e42 0x211a5b0c52d16bf) (w 0x25325b1c8891146 0x8825b2c9550bea 0x2d1c4814b6786ca 0xe1a5b4c385168f)))) (q (q (q (w 0x228c4444b6b9666 0x2d3e1d18b4e9113 0x23a25b6c6f30991 0x2dc64308b6f91d6) (w 0x2dd61c28b738e86 0x1e42459c9051165 0x1d7c2824b778eb2 0x2dee293859496f3)) (q (w 0x240a41bc8370419 0x2df63c78b4b9696 0xfdc21483cd081d 0x1a525bfc60f07f2) (w 0x10ac3584b8188a6 0x13d4214840e9707 0x2e162cd859d08a2 0x4ae24e812b0a09))) (q (q (w 0x2e1e3908b4715e1 0x21325c4c6d90f51 0xa3442082bb0fe2 0x26044c680189717) (w 0x2e365a48380931b 0x23ea421c84311f5 0x210c3b84b8f91d6 0x27925c9c2a51723)) (q (w 0xaa25caca1f05b2 0x137c4a44b979666 0xe1a5cdc3d11733 0x1da25cec2650302) (w 0x86c10c84ff0f36 0x2e7e57488f48f37 0x23d41c0857f0ee1 0xae4425890510ba)))))) (q (q (q (q (q (w 0x15fe3a983490e4a 0x1c943b88b9f0571 0x251a5cfc7530692 0xd2415c4ba189b6) (w 0x2e9642e83809747 0x1c941a48b8d0571 0x2ea626d89e4974f 0xe045d5cb1911ed)) (q (w 0x137c5cd8ba0975b 0x14042b84b9b899a 0x5de0bf817708a2 0x215425d87f71121) (w 0xc44382857e8ae3 0x2ebe3b386f48aff 0x2ec649f82d91275 0x23125d9c18f1269))) (q (q (w 0xe125dac3fb1636 0x1d743d24bb7869e 0x213e475884e9773 0x238c3f04bbb9212) (w 0x198a5dec0051066 0x2efe2df85c5046a 0x2f0619283310441 0x2f0e3f888f70ee1)) (q (w 0x16c25e2c28d054d 0x14942824bc78d92 0x196c2df4bc98252 0x2f3614682b89797) (w 0xcd41104bcf8e4a 0xbdc1b84335864e 0x1faa0bfc17f02f2 0xa6c06143718fda)))) (q (q (q (w 0x1fb614e86f48fd7 0x1db2447c8a3111d 0xd245e74bd18ea6 0x2f4e3af86f4979f) (w 0x1dc25eac7530ee1 0x1c3c3a74bd791ea 0x2f6e17089dc97b3 0x28b25eec2e113cd)) (q (w 0xe025efca250c7a 0x2f8e1548be19666 0x2f9635c82310d61 0x1e9c5f3c6d90e9d) (w 0x2bf63958afc97d3 0x2f963588be50cc9 0x93e12781fb03e5 0x1dba5f5c7650441))) (q (q (w 0x1c141c38bed9756 0x19143b74bef8622 0x2fce34c876e97e3 0x258a406c7f71019) (w 0x221c47d4bf581a2 0x1f8c3f0800497ef 0x1f8e38785be8fc3 0x1acc35c84250cc9)) (q (w 0x29e431e8a8097f3 0x2ebe24c8bae97f7 0x21525fec41b0ed9 0x2ffe15c88558fee) (w 0x2122124c0d70491 0x2ef410647f78fee 0x2ef617089da9093 0xae2419c8330419))))) (q (q (q (q (w 0x1b242d74c018da2 0x21e643c83fa9807 0xcbe19783230441 0x2342602cbab0eed) (w 0x35c15548d191a6 0x1c945d14c078e16 0xd244018ba29813 0x35c5fa48038e4a)) (q (w 0x302e32e85c097eb 0x303639280ed057d 0x2e8c607c6cd0f21 0x1f7c3ee80049747) (w 0x1f7e1ab8c0c8fbb 0x301a5f5c63917d5 0x2022606c1b1036a 0xd1c15f480991d6))) (q (q (w 0x1d743d34c118e56 0x93e0dd824e9827 0xada442cb191109 0x288215bc2bf0d8e) (w 0x170215fca3b05ae 0x2e345e64b198e1e 0xaa43668770971b 0x1fc442088f7182b)) (q (w 0x23fc4238c148fe3 0xd1c5e648418e0a 0x305e5f082a691ef 0x1bd260cc63d0ed9) (w 0x1dba17dc2fd05f6 0x1bd260dc6450632 0x2c6c44c479b8f36 0x96404a4b1b87f6)))) (q (q (q (w 0xcec109833c983b 0x1e345a5869e8677 0x7cc12b8be8867b 0x281260fc0590376) (w 0xaa2610c93d09a6 0x3e46088c23964a 0x2cbc49a828d0622 0xada608c4d3127e)) (q (w 0x9bc612c3851692 0x2644510892301da 0x30444a48a931476 0x25642698a969823) (w 0x3146108c11184f 0x60400c80a50186 0xfe42ce83b7085a 0x2fe4446847d16fe))) (q (q (w 0x1c3c109821f05ee 0x1b7436f86f70e1a 0x1d3c087836f012e 0x6ec0ee85530ac2) (w 0xf7c3d3833f0e82 0x7f45f387a508a2 0x307c16f81e705c2 0x176c39785d9049e)) (q (w 0x2a22087c0590746 0x22364a582f789a6 0x29da087cb9b021e 0x15644a58b7f89c6) (w 0xf443a786d90f4a 0x176c2ec872f021e 0xb145f4410f9736 0x176c2ec872f021e))))))) (q (q (q (q (q (q (w 0x17662698a98821f 0x138c54345db87a2 0x43c4ad85db17cf 0x176e2ad8596821f) (w 0x212c482883f1151 0x1cac07882bd17d3 0xc440ee83d11532 0x1f1c56e87d5149a)) (q (w 0xa340878b9b1552 0x2f9c4fc81e91466 0x171421585c097f3 0x2fe65fc895a9823) (w 0x2fe450b82df13f1 0x35c61182bc97f3 0x7743828311051a 0x1ef451e87b1154e))) (q (q (w 0x2e6c4f481e91446 0x307e0878bf90f76 0x3c460f82df140d 0x27a40f48a230e56) (w 0x43c5fc87bb1736 0x2fe43dd8b9b1296 0x135c4a54c1f821e 0x1eec60f8a889853)) (q (w 0x307e5cd810f17f2 0x1eec60f83d116fd 0x252c5cd810f17f2 0x43c5fc87bb1736) (w 0x2fe648288a6821f 0x6041c0484b9096 0x2df65be869e983f 0x1e32615c08f0151)))) (q (q (q (w 0x47c40c4c2d8cd2 0x2fe4481411d823a 0x240e5a586a2823f 0x178a5fcc8eb1211) (w 0x30be39785ff0b46 0x1dbc618cb8f1155 0x30d62ab84c29867 0x30de24c85510985)) (q (w 0x40461cc49b0991 0x4045354c3b8e7e 0x30fe2ac87a8987b 0x1a4a620c5330b29) (w 0x19d440c4c4388a6 0x168c2ef4c458ce6 0x312636485cc988f 0x312e293847d0b39))) (q (q (w 0x2fde25a8bf70ee9 0x22da455c8eb1155 0x234c45c4bf997f2 0x31362ad859a9173) (w 0x313e23c85570b35 0x1662628c5290b39 0x472629c5510a46 0x18f43b740898112)) (q (w 0x315e33387a498ab 0x22b25b1cb630969 0x2e3c47448ad91a6 0x7ca5c7c77111d3) (w 0x95e12b82cb00aa 0x178a165c64f0f01 0xac2e24c59809a 0x3176212859c98b7))))) (q (q (q (q (w 0x317e30984870d71 0x4721b8c3710009 0x6140a2814700ee 0x31862ac84c480ef) (w 0x1dc21b4c36916cd 0x16842e74b678a36 0x31961ea83f698c7 0x1a7a633c55915fd)) (q (w 0xbd437a4c698cd2 0x219e434886698d7 0x116a636c46d0d49 0x23ac45b445b8122) (w 0x31be2368910916f 0x31c632883b50b7d 0xc8619583210441 0xe0a639c5a30bb9))) (q (q (w 0x207a1c1c63d180a 0x1a045f5481f90d2 0x1ea263ac7ad0f52 0x1b343a882bb067e) (w 0x1dfc37485c698ef 0x8841b387a898f3 0x1b843d6436797d6 0x14460e47ab8f56)) (q (w 0x95e0dd825680a3 0x1da20fac1bb03e9 0x18d434a47698c72 0x1a3631a868c8d2b) (w 0x1a421f1c3a307c5 0x18d434746918c6a 0xf861d183e08d1f 0xf7a2d2c3a70b49)))) (q (q (q (w 0xe9424f43df8746 0xf061d083c0893f 0xefa1dec3a10779 0x6ec0f943bf8742) (w 0x7de0dd81f683e7 0x1982349c6350d25 0x18cc33146618c66 0x199631986648cc7)) (q (w 0x76a0ecc1b903b1 0x6ec58641db8372 0x2c3631a8b808f5b 0x19325c0c6351885) (w 0x18ac325464d8c56 0x78e0d981e28c97 0xeca0f2c1b303c9 0xe6c1e443b38732))) (q (q (w 0x7160d881c48793 0x72233bc62d0ced 0x6c40e341c98362 0x132e08284ca838f) (w 0x302a124c70b0491 0x1c845784c0b8e26 0x310e38d8790983b 0x31e25a1c7251685)) (q (w 0x1c943f94c798e26 0x2e161d08b848fe7 0x31121c1c7010705 0x1b0c63b4c458c5a) (w 0x17260d885c898ef 0x123f3c7e70009 0x1fbc01140058fca 0x1f96417820c8047)))))) (q (q (q (q (q (w 0x8323f7c8310419 0x20ec126420d906a 0xbbe42b82ee849b 0xfea417c87707f5) (w 0x21f41fd483190f6 0xfee43f83fa906b 0x1b52279c89309e5 0x236c36a483b91b2)) (q (w 0x21de47086d490af 0x1b5243dc8df0da9 0x241440d46d591ba 0x13ce47c84f29037) (w 0x1ffa41dc8f91075 0x234c12647ff91a6 0x215e4758856849b 0x2072405c8a31015))) (q (q (w 0x21a4177481d9146 0x21a6478886e85df 0x1fba3f2c8f10fc9 0x23cc41747ef91e6) (w 0x208e4718822905f 0x21ca415c8e31055 0x231c412486f91c6 0x21ce46388bc904b)) (q (w 0x832002c8c70009 0x231c418420d918e 0x1fee44d87fa9063 0x204a3fec89b0ff9) (w 0x226c43648139136 0x21d644d887490db 0x1f9a43ec89b112d 0x226c41a47e79136)))) (q (q (q (w 0x205642d8814906b 0x62202c4050031 0xe8400c43a5874a 0x216e53180188743) (w 0x621cbc3970031 0xe9c00c43a38746 0xffe1ff8018874f 0x62205c40b0031)) (q (w 0x294400c487f93c6 0x225e51b80189127 0x6244dca6f0031 0x299c00c48a394e6) (w 0x231e52a8018917b 0x62469ca1d0031 0x251400c48d994be 0x237652c801891b7))) (q (q (w 0x6246fca010031 0x25ac00c48e1923e 0x5e00b840e8033 0x103a471c9b3081d) (w 0x4c207400d801a 0x103e4e488e28027 0x216a2d2c1bd0b49 0x26c41cb485b938e)) (q (w 0xe9e0de83a6872f 0x224a43fc9a310fd 0x26bc44b4893936e 0x226e4ea889a912f) (w 0x22f2451c9d91145 0x26ec46348bd939a 0x234e4d588d2918f 0x236a46cc9c511b1))))) (q (q (q (q (w 0x26fc46e48db9272 0x237e4d388de91bb 0x62470c91511c1 0x2dcc1c3401992be) (w 0x23ae1a78b7491c7 0x23c6187831112f9 0xa46148828f1091 0x34009801714d5)) (q (w 0x1fc442f48499592 0x1c2c187851b070e 0x3e415d48f381b2 0x1c0462a48f9868e) (w 0x245639e85e2920b 0x215415d491f83d2 0x198411b8782928b 0x26ce1ab8afc92d7))) (q (q (w 0xa343a18b570551 0x271e5b88380938b 0x1d0a4e4c30f11c5 0x278e1a789c7938e) (w 0x2806137863d18d9 0x2876243862107ed 0x2ee43d4825f06dd 0x19a45054a378eba)) (q (w 0xd1c5194a519422 0x9bc5ba4a55869e 0x297e5b98ade94b3 0x298e2f685f51575) (w 0x299e188831712c5 0x16524b5c96b0efd 0x29ce2ae8a6f88f2 0x22c0b1808902cd)))) (q (q (q (w 0x308c57e408982ce 0x177a5abc347051a 0x199c3c74b7183d2 0x2dd63ae87a896e7) (w 0x2dda62ac0eb0fc1 0x119c1fd4b778a72 0x1bac2644c6d88c2 0xd5c0768af898f7)) (q (w 0x159424c8bc895f3 0x3fc0614bc98ebe 0x374092829b0936 0x20d4460864c98fb) (w 0x320614a82ba98ff 0x1cdc5ba4c8381d6 0x321e2178660990b 0x2162644c7610f05))) (q (q (w 0x21a18fc31f041a 0x10bc3c14859885a 0x32361e58ae69917 0x168433487210b99) (w 0x323e1e183d1157a 0x340098017112d 0x324e36682b89923 0x2b4400680131145)) (q (w 0x1f403680aa992b 0x32663db8b74992f 0x168464dc6690b99 0x327e1a98790993b) (w 0x3152650c4a71075 0x3b415d4c5581de 0x2d060828b409947 0x3296487881f02c5)))))))) (q (q (q (q (q (q (q (w 0x29b4653c63d0b5d 0x32a61cc839f14b6 0x1dc2655c7531209 0xc2e1858cad8eae) (w 0x32be07f810514d5 0x1e3a61ec1091879 0x1322658c23f0482 0x324c6584cb3820e)) (q (w 0x130a649c23f047a 0x2ee265ac73b07a2 0x1ecc6424cb78f66 0x8fc11e82b69973) (w 0x8fe1838cac847b 0x11602180450ba1 0x16ba65dc56d0f51 0x107c2db4cbd8b42))) (q (q (w 0x1bb43c145b78832 0x32fe38a83290566 0x3306318862d0f19 0x330e1a1875b1885) (w 0xe02662c3d10bb9 0x300c3b74cc78686 0x6e401b83a09993 0x333607484c49997)) (q (w 0x1312667c1070599 0x29146484cd18a6e 0x334e37984c69923 0xe12668c3c319a1) (w 0x1d6c3c7434b8696 0x335e33f8bb899ab 0x1c541988657167d 0x336e00b83a299b3)))) (q (q (q (w 0x192e41a88c10c95 0x331a460c8c90ced 0x7b42ef48c9860e 0x4c4634cc78cfa) (w 0x33765488017001a 0x131a66fc6e90f5d 0x1e4a670c73f187a 0x2d1c3c9c7950d86)) (q (w 0x2fe43c94795870a 0xaec3668b4299c7 0x31d2672cae91602 0x1e42673c7c106b6) (w 0x30c42d74ce99602 0x33b61e883f699d7 0x2eb45ea4cef8c0e 0x1e02678c349175b))) (q (q (w 0x97c1b34cf38ec2 0x336666c8c851772 0xae467ac8551175 0x33e61b68c7499ef) (w 0x20d25f6cbed0701 0x320a67dc53f0a72 0x14e443c4cfd9776 0x5c64a45398a7e)) (q (w 0x1c943c74c9595a2 0x340618b877099ff 0x1c945748b011745 0x340e48787929747) (w 0x3416538856d1315 0x341e429880b0231 0x3212684c7b1167d 0x9dc1104d0b8f62))))) (q (q (q (q (w 0x1e945684d0d84fe 0x336a687c6350c72 0x22f266dc3cb07a6 0x344656280170026) (w 0x344e42e8ae90575 0xfe2672c72519c9 0x345e2408d15876e 0xc543228c05070d)) (q (w 0x346603383f6980b 0xfd268dc47707ed 0x339268ecb5b0782 0x96c0f94ce58692) (w 0x345a68fc5e30bba 0x11341fb4d1780da 0x169631b85a49a43 0x348e1fb802b07dd))) (q (q (w 0x1e3a692c3c107dd 0x1a42693c6cd1602 0x32145dc8d2984be 0x34b66458d089a57) (w 0x2e1e3a98b870709 0x1312697c4f90ed1 0xe92698c3d30212 0xf041f84d338936)) (q (w 0x34de33f8be49a6b 0x34e6340836d0f4d 0x34ee39687b90e9d 0x1a4a69ec0ed1321) (w 0x99c1a54d3f889e 0x13a42738a828697 0x3b41a382ba9a83 0x351602383c89a87)))) (q (q (q (w 0x351e076834702cd 0x1ca41a281df0571 0x352e0f082bc9a93 0x20dc41987e718aa) (w 0x10f421c85cc9a9b 0x9ae13583869a9f 0x7126a8c5630985 0xd1c15b4d538456)) (q (w 0x1ca46a64d5581da 0x177408785de9a9b 0x1dba6abc72d0f16 0x114c1f04d598622) (w 0x10042984d5b8bae 0x9404345318a6a 0x2792012c0a70152 0x11cc2cd4535899e))) (q (q (w 0x2526afc55f1abb 0x35860bd817904ba 0xcf26b1c83b120d 0xcf639086690ea6) (w 0x35964838aed1209 0xdce1b9821906e9 0x2df21bac45107c5 0x1dfa5bec63d0ea6)) (q (w 0x13844fa4d678f96 0x35ae327877e9ad3 0x1a8a6b6c4e113c9 0x1b3c5fb4d6f91a2) (w 0x222425a4bf78d92 0x16bc36588af1ae3 0x22be3808bf70eea 0x1dda5fbc04b18b1)))))) (q (q (q (q (q (w 0x1c24188863d19d6 0x33ae31d85ae98b3 0x35ce4f585f513e5 0x2f0e3a98bc3120d) (w 0x1a426bac4dd13e9 0xf822ebc4530bae 0x126c26484c708a2 0x19a43c94d778e62)) (q (w 0x35ee1a785431af3 0x35f64f685f113e5 0x35fe32981d50b81 0x17025cdcb9b0bb9) (w 0x168c3f14d818b46 0x37443f4d838bfe 0x361e26f893a9b0b 0x1cbc2ff85a31735))) (q (q (w 0x30b63908c2c9b13 0x329e2d08701194d 0x1a726c5c3d107dd 0x2d2e3348c2d1696) (w 0x1ea26c6c11b0289 0x13944fa4d8f8f7a 0x364e272893a9b23 0x1aea6cac4d313cd)) (q (w 0x4fc0b14d97890e 0x36665fc878e827f 0x16c26cdc4e313c9 0x36126cec5a10bd6) (w 0x121c2cd4d8581be 0x1c3c2d186f49b3f 0x368e0ae810a9b43 0x14545388d0b14d9)))) (q (q (q (w 0x1fd415d81450692 0x22a441f884715d2 0x250c18780cf0326 0x262c094817312d2) (w 0x2e4074811b1b46 0xf4452e8729098e 0x140428187310986 0x29c228aca1b051a)) (q (w 0x2ba43dd82bb0692 0x297441f85990e52 0x14541e888a914ae 0x130c50d828d09f6) (w 0x140c28084c701d2 0x138c52744fb8e62 0x25a418784fb0a2b 0x250c08581690252))) (q (q (w 0x1cc42818501098e 0x140428184c70172 0xb844f044fb8e62 0x13ec6d1ca351a17) (w 0x369616f89e089f7 0x13ee27d8da793fe 0xe126d4c4df1285 0x1fcc25d4dab868e)) (q (w 0x134c52947f38a96 0x36be30f89e09b5b 0x13ec6d8cdad1285 0xdfc5f9878e89f7) (w 0x1fe442f890711ea 0xe7414683111076 0x2fce1a48753073e 0x250a6d9c4d31285))))) (q (q (q (q (w 0x1a043d54db589ae 0x36e605c810a9b6f 0x250c27d84e514d1 0x36ee187896889f7) (w 0x29a46dec4e51285 0xd243fc8ba49b7f 0x6043df8a710ea6 0xe7c1ce85970b2a)) (q (w 0x17725d2c311051a 0x1cd43428dc1879a 0x1cd433c87a49b87 0xc443fc8bd69b8b) (w 0x2f5e1cf839d051a 0x371e2ab84730b2d 0x1fca6e4c73b1989 0x1fce07c839d0736))) (q (q (w 0x372e33f855d0f55 0x373600b800d072d 0xc5c5ea4dcf88f2 0x374e06c82a89ba3) (w 0x13c26eac12512d1 0x120c6e744f18e76 0x375e1e883f49b9f 0x1954692cd231a49)) (q (w 0x1e026eccd97090e 0x1974389875d0656 0x22464a288909bb7 0x324a2cdd51315) (w 0xbcc1b38d2d0ade 0x4e409a82130432 0x1cb43868a611362 0xe026eac75d0f62)))) (q (q (q (w 0xc3c38584b5110a 0x369c1cc839d01b2 0x157c212800c910b 0x156c2cc4ddd8b3a) (w 0x14ac4a184d314a6 0xbcc09d81390346 0x37742cc4ddf8f8e 0x1e0c3b0813b0346)) (q (w 0x1c34530852b0f0a 0x221209dcddf0f8e 0x166c23d891d032a 0x2216283855f0692) (w 0x134c5298b050a29 0x3444281691286 0xbf453887830a4e 0x25a409c81351baa))) (q (q (w 0x295c3e38ddf0276 0x13ec50d8a611b52 0xe5c6de8a690e1a 0x36f45348d0b146a) (w 0x4e623d859a826b 0x132209dc7f71161 0x131a17ec4c708a2 0x137c52b43978e62)) (q (w 0x298417e8016910b 0xbf639880b90182 0x169427884db149d 0x1e1c3e3865b14ae) (w 0x1c3405f86f50f06 0x2fe05c80c10e62 0x250c05f85271109 0x187469d40bf85fa))))))) (q (q (q (q (q (q (w 0x247626a894285fb 0x25160c781971289 0xaa205fc0bf1b61 0x16ba6eac7f9107e) (w 0x296c3c88707023e 0x149c3c2863b0cb6 0x14dc2ab85e9002e 0x36cc52984c70e9e)) (q (w 0xe7c1cc8a610f8e 0x1c9405c80c10e1a 0x11442b9411f8692 0x1fcc52984c70992) (w 0x1fce53887251316 0x219c1c0830f1b4d 0xe5c29b8791121e 0x24741a4872514a6))) (q (q (w 0x25143f9812512d2 0x3041a4811f14ae 0x295a08fca710172 0x1b8459c83979b52) (w 0x30409b8db314a6 0x328a3f9c7610172 0x1c2c41d491d851a 0xe744a1891d109a)) (q (w 0x262c1ab828d073e 0xb744ff87f3024a 0x29c4392811f146a 0x2fc37087510eba) (w 0x47e397874e817f 0x141c25a47f38c16 0x3645b182a8928b 0x2d8e1cc839d0e16)))) (q (q (q (w 0x1cc409b8b391109 0x58c40e8846910b 0xd1c076818b1152 0x494199898b13fe) (w 0x46c2638537110a 0xbcc18080b90182 0x2d8a442cdad0e62 0x1cc459c8a570a26)) (q (w 0x27fc14684d314a6 0xcb41948969026e 0xbcc4a18885146a 0x30405c80bf0602) (w 0x29a427d8a1b026a 0x188c4f040bf9b7a 0x144e1eb8ae6826b 0x2d6a442cd130701))) (q (q (w 0x1732689c3d10c16 0x29846e74da98cce 0x373e3a98b429b67 0x29942838db31749) (w 0x1c943828bf317ae 0x1cac2b84ba58ea6 0x294c1a380f915fa 0xe6c2b085591316)) (q (w 0x373a5ebc537073a 0x1c946d9c7531ac6 0xe7429b8bd714e2 0x3776382828d073e) (w 0x28d26efc60d13c1 0xb844ff8de19bba 0x1d3a6f1c9e105be 0x29726f2c72f0c0a))))) (q (q (q (q (w 0x17fc08f4de79bbe 0x28d45d28da69bd3 0x29b427d83971a16 0x286c6de8a69017e) (w 0x2e9607884ba89f7 0x13ec685cde314d9 0x286c1cb8dbd14d2 0xe6c5d244fb817e)) (q (w 0xd5c48e4ba5873a 0x294c2ad898b1bc7 0x21dc4478855174a 0xe74146870510f6) (w 0x14dc3a98725073e 0x1ea40b9810a90f7 0x36b463385590172 0x250c3a786d90dba))) (q (q (w 0x13ec53887bb0e5a 0x5ce6de8a69072e 0x4d626b8135149d 0x1fe42e6875118ad) (w 0xe7c1ce839b1166 0x32a430c89e098af 0x1cb43948c57114e 0x4d452985590bd2)) (q (w 0x27fc1468a6d0e0a 0x297450d89430f76 0x2784306861f14ca 0x13ec53880bf02e6) (w 0x36946de8a69072e 0x166a05fcdbd14d2 0x15c2634135834a 0xf6426241738986)))) (q (q (q (w 0x138c4a143d9820a 0xd1c0c7838489f7 0x250c31185149bd7 0x1cc43a7451593c2) (w 0xe5a6f7c70d1bdb 0x22a26f7cdef0f8e 0x315c5384df18622 0x28d45f98a709be7)) (q (w 0x1f443ea87bb14ca 0x369c38184df14ae 0x1cc40b986dd0e9e 0x37d64a18def14da) (w 0x58c6fbc81d10a5 0x37e60768d43068e 0x66c6fc8db31a09 0xa343828ddd14ae))) (q (q (w 0x341629b839f073a 0x34146d9c2df13fd 0x37d408d89e11286 0x37bc5364d059b46) (w 0x145405f8a1b1a0a 0x7bc22b86928a2b 0x27820f7c5e30bba 0x4a682c5e303d6)) (q (w 0x1324262844d0932 0x15439883f716b6 0x1f443a74ddd8096 0x115c2b94def8e62) (w 0x15428085e50f3e 0x1d3c2648173020a 0x1bbc36d83dd0e62 0x5cc3e38d0a9beb)))))) (q (q (q (q (q (w 0x1b6c3778df50e9e 0x37bc0f74d0b8e62 0x318426484c50dba 0x1cc41ee85e300aa) (w 0x37d632785c083df 0x34126fcc3bd0b89 0x1542644d059a16 0xf743988d049a17)) (q (w 0x14543948a5d1bbe 0x2fca05fc0bf1436 0x34fc1fb45158e0a 0x1c3c5fb8d1c9a0b) (w 0x182c1ea874f0db6 0x16626efc72f000e 0x22b46544dfb8346 0x37fe29b85949bfb))) (q (q (w 0x38063d28d290f51 0x2fc6d84e038e5a 0x38166af8e02817f 0x381e14687050551) (w 0x5ca6b5c7131ad5 0x36fa704c6e10dd6 0x37dc15d40bf817e 0x31743c24dbf82c6)) (q (w 0x20ee146883a98bb 0x2d026fbc1930701 0xa341544e0b8ab6 0x383e23e85969c1b) (w 0xd1c708c18b0701 0x38562ac85949c27 0x33ca6e6c0131b99 0x29846e64cf38c9e)))) (q (q (q (w 0x385e47287429b9b 0x198a35bc2510d6d 0xc040aa4e198472 0x38762d185c49c37) (w 0x2de270fc55f0b2d 0x1f3c5a84b798aa2 0xb2e38982ca96a3 0x38862a885571b99)) (q (w 0x388e2a987630a09 0x2d8a712cb5d0551 0x29b44b4c9690636 0x2d8e28385270a52) (w 0x15c607c85711365 0x26ce39d83d10bc9 0x1c9428a4e278c1e 0x29b45328a350a2b))) (q (q (w 0x1f1c3e887d514e2 0x22e464e4e298f76 0x297452d8a6510a2 0x183430c861f123a) (w 0x156c3a7898b0bd2 0x1c94714839b0e62 0x38ae5eb8a710692 0xa345d280f11121)) (q (w 0x294c71582e29123 0x29c439283491122 0x250c150837717ae 0x14dc50d8dbd14d2) (w 0x149c2ca8da31123 0x36f45348e290e1a 0x15646d64ba59436 0x29b450d887b14e2))))) (q (q (q (q (w 0x38a45d28b630b2a 0x36f45348943051a 0xc545f8487b9436 0x14a40d1859696c7) (w 0x29a443d8da6974b 0x32746f9487b9b7a 0xa3438488910e52 0x27fc51a8a5d14b6)) (q (w 0xb7c170860d0c32 0x29a450d839b13c2 0x1d2c2f488b31b7a 0x29725ebcdbd14d2) (w 0x1cb43978a711936 0xe6c2f48bd70e32 0x22cc6de8a69073e 0xa341a482ba97af))) (q (q (w 0x27fc51a80f117e3 0x278416f82e11286 0x1cb43988a7114a6 0x378462b4da38e32) (w 0x32744f08a7105c2 0x368c1cd87290bd6 0x315e1468ae91166 0x25a6283852312d1)) (q (w 0x355c3428dcd1c46 0x1c943a987f89b5b 0x315c52e8dad14e2 0x27fc5368a5b051a) (w 0x1bdc388870d0e1e 0x368c3a786db0dba 0xe7c1ce8ae917ae 0x36f453480bf1436)))) (q (q (q (w 0x2fcc51a4bd790f6 0x278453882e10e4a 0x27fc536828d1b5a 0x1b7437b87110e1a) (w 0x286c397874f0db6 0x315e6de8a69017e 0x1c3c65485eb14b5 0x368a6d6c6f70e1a)) (q (w 0x1c143a9887710aa 0x368e146839f073a 0x36b43a787311b61 0x229c43d8c5714ba) (w 0x315e6de8a6917ae 0x36ea09ac5610269 0x165465482a90a56 0x296c448870901ae))) (q (q (w 0xb8430c8943146a 0x2f5c4538dad107e 0x315c2f48dbd14d2 0x369c4f08a1b051a) (w 0x1a8a448cdbd14d2 0x379a236c26f08da 0x36f45348c571122 0x1e5c1ab898a9123)) (q (w 0x25a42ca85370aaa 0x1c943a988571212 0x19ec33c8dcd14e2 0x29b45f2828d0cce) (w 0x1c44386870f13fe 0x1cbc302874f0dee 0x2f5e1cf839d14c2 0x15c653885711315))))))))) (q (q (q (q (q (q (q (q (w 0xe741cd85530aaa 0x15742b8498b8a6e 0xe6c4c58dcd0abe 0x38845298537073a) (w 0x341a2b8c7291b4e 0xc445364c5781da 0x1fdc6f782a90e1a 0x12d4269888b14a6)) (q (w 0xb8451a870b01ae 0xe641ce894313c2 0xa342838dbd14d2 0x36946d78a1b13fe) (w 0x2f5c52e85710b2a 0x29a443d889114ca 0x198a1ccca1b1b7a 0x38a46d34571846e))) (q (q (w 0x36f45348a1b0732 0x21ee24c81728733 0x27fa448c28d12d1 0x262e39582df1316) (w 0x29b25ebce2114a6 0x1c344ff85051122 0x1d3c16f86d90dba 0x2fc50d87d10c3e)) (q (w 0x29b2448cdbd14d2 0x1b74386850512d2 0x14844b549698db2 0x380c5388bf314da) (w 0x29743948a65080e 0x1b525f9ca5b0e12 0x2fcc3a8875f1bfa 0x297452d87290e12)))) (q (q (q (w 0x1d3c2f4860d0c32 0x27fc51a828d12d2 0xe7c1ce82df05c2 0x2f5c4488a65017e) (w 0x278450d8dbd14d2 0xe747148db2873b 0x27846de8a691436 0x13ee27d8a4e873b)) (q (w 0xe641ce8dcd08e6 0x1cc46da8a52873b 0x14142908a6c8dab 0x11cc4ff8dcd1b46) (w 0x286c36a8a4f05be 0x1b844f08399017e 0x1cb453887190dca 0x2fe6de8a69073a))) (q (q (w 0x2fc226898b1b99 0x27841ce873114a6 0xe646de8a691436 0x2fc23e84fa817f) (w 0xc4415340bf8732 0xe7642a8d028733 0x1cc468f8ddd0bc5 0x168c27dc60b07a2)) (q (w 0x2fe05f83968dab 0xb2a1cbc0830155 0x1ae2448c75d0666 0x1ecc66c496988ea) (w 0x27fe1f084c29317 0xfe250dc499098d 0x1cfc1664a5b890e 0x2f5e2ae8cd694e3))))) (q (q (q (q (w 0xe7e1cf839b1935 0x2fce39c836b0599 0xf0264dc3110701 0x32a61f78d230856) (w 0x1efc1fe84791a6d 0x131c1ee8d3299af 0x1a4a66cc73b098a 0x1341f14d0384aa)) (q (w 0x34ce1f783f908a6 0xf7a69bc7350bb9 0x368e2ef85e10e76 0x369620f84ef07f5) (w 0x7623f6c73d0fd9 0x168c48f4037806e 0x116e23b845a9b4f 0xaea5d9c19b1765))) (q (q (w 0xdc26d6c6c10d7a 0x236a6d7c0cd01b6 0x254c0068013002e 0x148424c8b789b63) (w 0x11cc23e801296f3 0x8dc17882209b67 0x34426dac7830efe 0xaa2688cac5001a)) (q (w 0x12646a842918522 0x180c6d34d518e6e 0x36ee11587769b4f 0x36f613084590d21) (w 0x2d7418c8dbb054d 0x86419c4dbb95da 0xb7c4d04dcd841e 0x6c40da83989bbb)))) (q (q (q (w 0x1c141888be10733 0x1c141cc4be1934a 0x231646286768733 0x271a6f0c4e5139d) (w 0x16ca6f3c317030e 0x37ce0db81b10756 0x385a623c1ed188d 0x139449b4dfd95d2)) (q (w 0x385c6ee89ce9c2f 0x37760ea8c0a939f 0x173a662c5a31989 0x10ac1de4ce399c6) (w 0x388629b8c2c9c2f 0x368e2f0844b1b45 0x178a4b4c67f12d1 0x2682711c1eb07aa))) (q (q (w 0x10941fc4e2985b2 0x38b621285be9c57 0x2412717c6791aad 0x272c3a987f911ea) (w 0x6d43dd87d113ae 0x273c4d28705036e 0x6d418889ac836b 0x6d64e789a50faa)) (q (w 0x2702718c4d3126d 0xfba4dac9b51be6 0x37ce1d483c308ba 0x273c4d28c0d126d) (w 0x38ce2958782981b 0x1672615c2731855 0xd3c1c04e35889a 0x311e39e8c469c6f)))))) (q (q (q (q (q (w 0x2f82717c6051c5d 0x137c49b4be1939e 0xcfc3d48559137a 0x38c44dc873117c2) (w 0x2f8638689d30db2 0xb1c19f82b71351 0x156463387a901d2 0x38c44dc87310366)) (q (w 0x24da71cc6dd0db2 0x38e44de8be10336 0x26941cc883f15d2 0x1ee438689d3139e) (w 0x365c5ce859c97c3 0x2f3c71489a8973b 0x6cc1cc883f15d2 0x2f844eb89cf134a))) (q (q (w 0x26a21ccc70d13a6 0x240442a8bcf05b2 0xc4428887530ee2 0x1f143dc89d313ae) (w 0x273c4d2870b0366 0x26e430f8def137a 0x187c3a783991c62 0xe6471889b90e62)) (q (w 0xb844d643999342 0xe664d08399135b 0x275c3dd84df1379 0xb644d48937179e) (w 0x273c4d281b30e9e 0x6ce71889b90e62 0x26f44eb81b51c71 0x144425386c30ea6)))) (q (q (q (w 0xc443bb85b50ede 0x1c344e089d30c7a 0x6dc0d881b30e1e 0x269438583991396) (w 0x22b441f8ae9139e 0x26843fb8901108a 0x186431189b48363 0x273c4d2870b0bd2)) (q (w 0x211445689a10362 0x378460689a1135a 0x195424186ba8363 0x6d62938c5c8367) (w 0x130a0dbc5f10e85 0x6c449b43998ab2 0x6a42448c968363 0x16d62198e18894f))) (q (q (w 0x376a49bc70d1a11 0x1efc53947b78f6e 0x26963978b9a9343 0x363a4d4c7311671) (w 0x1c4c67949ad8e5a 0x26e63978da0936b 0x22424dec71516a1 0x1c841cf48918f66)) (q (w 0x27063158da4873f 0x23e24e5c5eb1939 0x17dc50048f98e56 0x274e0c58d46939f) (w 0x34b24ebc00f1aed 0x6341a54a018eba 0x29ce2048cd68697 0x31fa4e2c71f1389))))) (q (q (q (q (w 0xd245d14b398c56 0x2e6e3928c9296a3 0x27225d1c7371a55 0x1c6c4f149c98dfe) (w 0x297e38f8a5e93c7 0x3322475c71b11d5 0x9b46024be18e02 0x30363e58dd8980b)) (q (w 0x38e071800901cd 0x39e2f086e30bc9 0x28022f0c7211395 0x1bfc4e245e58f62) (w 0x262e39b898a938b 0x272e1fa80351a39 0x28064fa80711259 0x31764fa806914d5))) (q (q (w 0x55a61cc0b31871 0x338a63fc429085a 0x1ed45dc4c938e42 0x1d7c2928b58992f) (w 0x327616f89de96b3 0x16ca664c42b0f09 0x4ee38482ab0276 0x1bd2600cc010b9d)) (q (w 0x1e1266bc75d0e72 0x78a198c6570662 0x18fc2d7403d807a 0x150c29e8a9899c7) (w 0x264429d899e8a7b 0x1e6437a453b8a7a 0xa342bf453d8f3a 0x1e7671a85988aff)))) (q (q (q (w 0x9aa679c3150ee1 0x10c07e426b8332 0x1312684c2bb0572 0x1d0a695c049009a) (w 0x3fc66c4b15962a 0x34b600a80090ab6 0x30da481c9030f25 0x34d26a3c73b07a2)) (q (w 0x1e326bbc00700ce 0x20626c7c7590a8a 0x15160d885450a92 0x3686480886706fd) (w 0x1dfa3c4c28f0f11 0x235a32ec96b0cba 0x47246bc7310f8a 0x6c403b411d8362))) (q (q (w 0x31160d88c4480ef 0x123eec1b10fb9 0x6c41b840058362 0x1f860d887e086e3) (w 0x20da3f3c1b10fcd 0x6c404448378362 0x20e60d888388113 0x1f92419c1b11065)) (q (w 0x6c43f747e58362 0x8360d8820c8fdf 0xc7a40cc1b11031 0x6c462a431f8362) (w 0x35360d88d4c98ab 0x36ba148c1b10521 0xd3c70841b18362 0x36be26f89e89b4b))))))) (q (q (q (q (q (q (w 0x2aea607c6c7181d 0x2f8a6ecc66f0ce6 0x1e4435f8c0f031e 0x7926edc34f0a86) (w 0x255a416c7e7105a 0x376c06b8de189ba 0x58c02081649c23 0x38660d881210083)) (q (w 0x235a662c6011989 0x279c5d489f30c2e 0x235c4aa4e2993d6 0x38a44a48ba10c46) (w 0x279c16c8a209c53 0x38d616c893e9c63 0x2be05680af02c5 0x16ba71cc8210391))) (q (q (w 0x82c33a81c90bf6 0x38a60e08e288bf7 0x209443985fb0419 0x18b402081211022) (w 0x209c45f85fa8083 0x1043f087e71066 0x150c23384171c52 0x3862020c7410c5a)) (q (w 0x10f402083fb102a 0x12bc25880d90b06 0x18b44ac84db099a 0x35c01086c90d7e) (w 0x2b8c5bb87910eb6 0x63c40d80af0f26 0x35c4a1834f0a86 0x217c43283611142)))) (q (q (q (w 0xd3c0c7838110ba 0x2a02020ce111bb6 0x10460b40af89b6 0x1e4435f8c0f031e) (w 0x2f8a020c34f0a86 0x389c6a0420d81ae 0x28bc4fa81e912ae 0x24fa20bca95157a)) (q (w 0xb645f1843d81ae 0x1c8438d8725082e 0x199c02086bd0e46 0x63c2a18c0f0f26) (w 0xe02020cd87069e 0x10420bc90f10ce 0x324a020c18f069e 0x119e2d086690bd6))) (q (q (w 0x78e419882b03c5 0x2372235c46b0d45 0x2a8400b800d0026 0x195423f86b08bf7) (w 0x20561b883fa9023 0x126c39f8101098d 0x20962148cc89037 0x209e4aa8c6f128d)) (q (w 0x219638d871d1581 0xa9c15480210b91 0x21ce21d869c8b93 0x2394580866f0f1a) (w 0xcda450c8ed11a2 0x178a45fc20f0432 0x2dde39d81eb07ba 0x3052120c2410ced))))) (q (q (q (q (w 0x2bb45ae851b01b2 0x10bc21285968cef 0x21611c8084982b 0xaec637cb4915bd) (w 0xc3c6e94cc9868e 0x138453a4d418e16 0x3c415d4ddb89a2 0x2dc2708c28d0e56)) (q (w 0x37f415d4b718e7a 0x1c343c04dfd851a 0x2bc63a98af09c33 0x2df2713cb6f0e85) (w 0x18e470c4b7d8cd2 0x151c6224e198c66 0x1d0a714c78f15c6 0x20625c7c753171e))) (q (q (w 0x13945644e3b8c8a 0x10241708db11c7b 0x100e4f88403081a 0x1e9a204c4e90bf5) (w 0xdc2df440d8e6a 0x18cc10a80378b82 0x1540f944e98c6e 0x181c307828883e7)) (q (w 0x13845488a7f1b92 0x86c31a821509a2 0x177a53fc4030c6e 0x29fc56441fb83f6) (w 0x18d430681fa94ff 0x7ee53f872f0c6e 0x2a843e8848b0d61 0xa1c1448605134a)))) (q (q (q (w 0x18d410a8a7f03f6 0x100c31b86330436 0x15c029817e83f7 0xd405a83a282ff) (w 0xa261888acc816b 0x29fe31b863516e1 0x265c568856d0f5d 0x18e419f83470692)) (q (w 0x1cdc56849978c6a 0x254a4cbc9970692 0x1c345904b7189ca 0xb641b74b218e5a) (w 0x1eec3d387a50ac2 0x87c10d86350c72 0x44415d4e3f8e5a 0x265c42e8be315d2))) (q (q (w 0x1c141888a91070e 0x283c26a819b051a 0xb6416f89531456 0x2a842018a4504ca) (w 0x2c8456684031c7e 0x28aa720cb711592 0x39043948e4385b2 0x2dc456481fb1572)) (q (w 0x55c01681549c83 0x391e599837e9c8b 0x27025bec5eb16f9 0x2f540f086730362) (w 0x1e3c5a182a90ede 0x2c045ae8aed179a 0xdfc42e885f15d2 0x1c2c3908349051a)))))) (q (q (q (q (q (w 0x2b22339c3110ea6 0x35ba724cb7105be 0xe143ca88630af6 0x1d3c3e38aa10336) (w 0x9942698a910e62 0x1c340fd8ab90cd2 0x2b344a98403148a 0x1c841328b7d0bd6)) (q (w 0x390456881fb1572 0xaa22bdcb711592 0x2a4408888d70512 0x1c8414684d30576) (w 0x100c52281fb1572 0x217c5748b5d1c86 0x254c0cc838510ba 0x15ec56282831252))) (q (q (w 0x39045688a4504ca 0x1c242018b711592 0x390a0fdce49141e 0x7fc2e042898692) (w 0x7ec556870f03ff 0x2b247208ad10512 0x291431b863316e2 0x5cc4ff41fb8806)) (q (w 0x7ee0fd89f08513 0x7ee0fd820513e1 0x2a42102c6fb0e85 0x1db2201c99709aa) (w 0x342a2bdc7550a16 0x1641f0492980b2 0x2b26336881893ff 0x2c6631b86331631)))) (q (q (q (w 0x27c25b8c2d913e1 0x37b45484b7d85c2 0x1c34685c95309a6 0x137c4a94d6f959a) (w 0x1cb42b087a49c83 0x1dba721c6350c72 0x2b444808e498ea6 0x2a844548e3f0fee)) (q (w 0x18f44f88e4112a6 0x1c3c5078aad0622 0x291468586f70e22 0x2dc45158d6f16fa) (w 0x18d40fd86b3158a 0xb7c4f841fb8c66 0x1f1c7208aa09a17 0x2b42e44d6f83f6))) (q (q (w 0x78414682a90576 0xc445e78b63120a 0x1fdc42a87530e0a 0x2bc44838aed121e) (w 0x7745e740ad8692 0x18d453f85df1456 0x35246a64a7f8c6e 0x70c0e080c715d2)) (q (w 0x305c5f1875710ba 0x2a444cb8bed0702 0xb64515828d09aa 0x342c507831113e2) (w 0x298431487010c7a 0x355c55c8d6f159a 0x1ee456286370c6a 0x7ec3dd8aa10336))))) (q (q (q (q (w 0x31e4a98b7d148a 0x28ac1468403182d 0x13a4382831105b2 0x2c640df8d0b141e) (w 0x2a840cd80c7155a 0x2b345be8a450f76 0x7ec3a489531ade 0x1c940568ab8818f)) (q (w 0x21545158a7f0807 0x24144f8890105b2 0x29846858a0f0622 0x1d4c3a28b7d148a) (w 0x35bc56680c715a2 0x390455087d1158a 0x177c201462983f6 0x13a416c81f91456))) (q (q (w 0x2ab458c8d0b141e 0x2a843e88ac50c52 0x1d240638ad11c82 0x29146b78acd0e8a) (w 0x18dc31a81fb16fa 0x187c4f840c794c2 0x30720fdc0c7158a 0x242c482869f06f2)) (q (w 0x22cc45c8aed1196 0x1d4c334863d116a 0x190431f881886f3 0x13a63dd8e428807) (w 0x18cc31c852b0efd 0x13542b68a908c53 0x87c10d82d906de 0x1d1c56887a71a1e)))) (q (q (q (w 0x18d431c80c70e9a 0xdba319c9f116fa 0x18cc55084e916e2 0x2b443d3821f0436) (w 0x18e4063874d0e8e 0x86e4a98b7d0c6a 0x1c24550819b0419 0x2ab41a4828d0c52)) (q (w 0x18645158a0f066e 0x87c10a82d905be 0x2df452289530436 0x1d3470c83010e96) (w 0x2b210ac9f1018e 0x28ac50780ad8e42 0x183416c82df1572 0x7ec10d80c714c2))) (q (q (w 0x8545668b7d148a 0x7ee6d08904818f 0x1c845788b4706fd 0x14e02983e0842b) (w 0x16ba063c0c713e1 0x335210dc5b31aa6 0x12242cb421f8686 0x1d54277876c89d3)) (q (w 0x1d5c184876e8b67 0x254c0638e3c8c53 0x18ce1128818818f 0x2b8a31ac7531859) (w 0x18de37c871b162a 0x326a31cc26d06fd 0x1fbc414463f8336 0x1d1619f83808c83)))))))) (q (q (q (q (q (q (q (w 0x190c3b684150d39 0x23b446888e715da 0x190632081e48e8f 0x1d261a68343106d) (w 0x19a43a6cc491839 0x265e36e84c692a7 0x173a2e9c1dd0ba5 0x19a461689f18d92)) (q (w 0x34240028800941f 0x20060ed8208800b 0x1a8a515c0db0fc1 0x2dd2522c4450876) (w 0xccc7194a618f6a 0x225428f4a7f8f96 0x19243b748319062 0x148c2948c90912b))) (q (q (w 0x2a863ab876e9523 0xa92556c1d710fd 0x225255cc30d0382 0x121c1f74895862a) (w 0x184c35d4ac58c0e 0xc1c5504acd8c9e 0x2b460f885e29543 0x18be318862f0ff1)) (q (w 0x2c6621c84410d39 0xfea5b8c75b193d 0x1e4c3c884410eb2 0x145c28588788883) (w 0x327e366876c96fb 0xd7e39c835f1931 0xd6a07ac0f51901 0x31c110435b818e)))) (q (q (q (w 0x2e160638b848443 0xcba19ac0c70669 0x31c5df432f818e 0x2f960638be4977f) (w 0xc821b4c0c706d1 0x31c5e04321818e 0xd9e06383669783 0x4a006c0c70019)) (q (w 0x31c00b4013818e 0x262e063898a802f 0x3432640c0c719cd 0x31c66d4c99818e) (w 0x339e0638db499b7 0x1b5227dc0c709f5 0x31c6d946d5818e 0x1d5c14987f8818f))) (q (q (w 0x252c0d389349a13 0x343600688de9a17 0x234a687c345106d 0x226a6a9c00d002e) (w 0x31c0068d6f802e 0x32526d0c47d08e6 0x23626d9c47d08e6 0x36d600680170026)) (q (w 0x343270cc60f07dd 0x1702686c0170026 0x38f630a81cd0ca6 0x21fa71fcdbb0b91) (w 0x36da720c00d002e 0xa6451b4db786da 0x10f44fd4e438dce 0x24d406b89849c97))))) (q (q (q (q (w 0x393e18887769c9b 0x35ba70ec6031c39 0xdfa6b7c00d0026 0x172615385c90446) (w 0x3946181830d106d 0x244a729c31712c1 0x35c50849138332 0x36449e4e5592aa)) (q (w 0x365a5facbf51266 0x9cc0504e578c42 0x54c0ad8171066a 0x23c050407d80fa) (w 0x5c63da85988143 0x396613a827d0441 0x262272dc6210412 0x1e9272ec1a30356))) (q (q (w 0xf8c2288e5f88a6 0x1aec12a8bc09cc3 0x195423f88110f02 0x4c00c4e638e2a) (w 0xfca732c00d002e 0x37c46d43f3884a 0x13ca733c93301ba 0x188435c44f38eaa)) (q (w 0x7041534e69890e 0x4c7204e6b861a 0x354e0098d529c83 0x8824e4c26f1391) (w 0x19c43c74e6d85fe 0x39c611582a69cdf 0x9063c7824106fd 0x1a7a739ccb106fd)))) (q (q (q (w 0x8a40e44e758ce2 0x39e62aa8db09cef 0x255a73dcb810bbd 0xe273ec97b01a2) (w 0x3a062e18e7f8b6a 0x3a0e4b880d11295 0x38ca742cdbd02f9 0x7346054e338f8e)) (q (w 0x3a1e33e85de9817 0x1672744c5231091 0x3122745c7cb0916 0x18542e04c498cd2) (w 0x10a41de4e8d8c9e 0xe0e13783829d1f 0x272a748c3c30975 0x30624e5c60f07aa))) (q (q (w 0xf041fc4c039806 0x3a4e68e83fd0896 0x24da74ac86711a9 0x23ea2f2c5e50cc2) (w 0xd470b493790ae 0x335270bc5c50b82 0x1d6e3ad82931ac6 0x173a6b1ccf518c5)) (q (w 0x38ea336c66d03be 0x14a400b4e3b8c86 0x3a541c24e978a46 0xd8e1b189ac9d33) (w 0x1eba74dc2470f1d 0x134c4ab468b8d16 0x3a7e26882df1d3b 0x3a8639687bb0e9d)))))) (q (q (q (q (q (w 0xd9a751c52b1bf5 0x39646cb436799f2 0x1a1439a8c9699f3 0x3a262948e888e6b) (w 0x3a9632883b50b85 0x39d2739c34d1ce5 0xee42e14e7584d2 0x2122753c61b03a6)) (q (w 0x2d7471f4ea988fa 0xee473f8ea69c7f 0x1b8c2e24e7f83a6 0x188c53d4ea78dae) (w 0x36646314eab8c1a 0x35044218e4e98c7 0x20626ccc70b0a36 0x1aea756c5170a16))) (q (q (w 0x14a46d84eaf88fe 0x3ace6548d969d63 0x38126fdc5611bf5 0x24ca702c1a30ac2) (w 0xf1440a4eb58a36 0x15846cf43c5878e 0x11bc35143c78346 0x6741378384902b)) (q (w 0x3ae604880a89d6f 0x3aee13d82730441 0x1e522d6c5ad0d3d 0x149c4244ebd84ce) (w 0xd046874ebf8a42 0x14ac19a8b1e9a1f 0x3b0e1a78d789d83 0x307209fc143027d)))) (q (q (q (w 0x6cc1e041438d9a 0xfbc10082031d1a 0x3a362438a1d1a46 0x3b16755811f129d) (w 0xd6a763c1811abd 0x115c5ba435b8f6e 0x39023dbc75d0f4e 0x185c3a74b758a42)) (q (w 0x20ee385883a9d93 0x27f2765c23303b1 0x75c2e24c9d993a 0x1542f14ecd8772) (w 0x37d63898df49d9f 0x38761dc81d31c39 0x283e4598b01141d 0x1de0a3807900ed))) (q (q (w 0x178a768c255188d 0x121c5664e7b9cf6 0x340098892959b 0x39dc4544ed3802e) (w 0x17c455542498492 0x26d464c4e77955e 0x2f2e1da8bca936b 0x37024e5c0691395)) (q (w 0x1a0c3584dc18cf6 0x3b565a38c0e8d07 0x2dd276bc19312e1 0x331c1104b759896) (w 0x1d1276cc6e90ec2 0x17f46c047458302 0x304e3488c129b03 0x3b6e239855f0b29))))) (q (q (q (q (w 0x261a76ec63b0d41 0x10944b54edf94aa 0x304e3db8c129dc3 0x3502770cee10efd) (w 0xeb40114ee3851a 0xeb61348e508047 0x2b22772c687188d 0x20c21a4ac98cd6)) (q (w 0x196c1da852d0902 0x3b5676a8be29dcf 0x3060608503093d 0x2c045ae8c0f0551) (w 0x140e1bf885d10be 0xa743f680c105fd 0xd2472382a8853b 0xc442c4e47851a))) (q (q (w 0x216219808490b3 0x3a92662c73b1989 0x1c3c6f44ea58c26 0x2f5e3da8bd69bd3) (w 0x6ca6c7c7231b1d 0x1be45e841b38f96 0x29fe38a8a7e97a3 0x38ca07ac72b01e9)) (q (w 0x1c3c7644e338e1a 0x2fc63928bf09d93 0x3b32774c7d11b3d 0x1f2c5664ecd8e2e) (w 0x383637f8e0c959b 0x3702663c73d198d 0x15b44c54dc18c0e 0x31a62f88c689317)))) (q (q (q (w 0xde23c4c70b0f11 0x1c8457843798bd6 0x306e3828c1a95e3 0x3562735c7091cd5) (w 0x1c147274d598e0a 0x30663808c189c9f 0xf1a2f2c70d0bc9 0x1ca433643c78fa2)) (q (w 0x39fe0378e7e8cdb 0x19da6ddc7051b75 0xa5c72146778e0a 0x38ee3158e3a9c87) (w 0xf12201c62b0805 0x1c8450743c58736 0x2b263168ac8941f 0x832606cacd1819))) (q (q (w 0xd443ad420d8e16 0x38161e38e048eb7 0x2221cdc39b0881 0x2c03e4089830a) (w 0x6163e58e8c80fb 0x1d6a220c31b0ced 0x1eec70246778e4a 0xe6e660839a8eb7)) (q (w 0x61203ec19f00f9 0x1f1c3f941858c42 0x14dc7744cc18e1a 0x14842ca4e058302) (w 0x1b445ff4e8d8aaa 0x19a46bc8c93121e 0x324e23d8e4097ff 0x27e2775c4d31275))))))) (q (q (q (q (q (q (w 0x2ca47504eed9d42 0x152c7614b2992b6 0x25161d489449ddf 0x3a8c3ce8c4b1cf1) (w 0x3bba73cc52b0346 0xdf2777cafd1776 0x39a477482650302 0x2d74229845110be)) (q (w 0x149c1878d411b62 0x38cc3c189330a42 0x38d414687c70e1a 0x36c43be8eda9de3) (w 0x22fc58688110d62 0x2d5c49a8e791d1a 0x121c0c28ef10602 0x1b841708cc10e16))) (q (q (w 0xd243e3874f0dc6 0x1c343118ea112b6 0x3b1c49a48119c6a 0xc3c6d88b5717c6) (w 0x1e0c49985210a4e 0xa343e3870d1c66 0x2fc425c87929d1b 0xaa441f8ae91602)) (q (w 0x25543348e8d0602 0x256c37083491022 0x3a843a7894f051a 0x33043e38b2f1c6a) (w 0x251c4a5870b0c46 0x133c38684b71842 0x12e677584cd09a6 0x12e2408c3491ddd)))) (q (q (q (w 0x1a7a25cceeb05be 0x11cc006422d845a 0x322c59f4e8d88fa 0x3b1e2ae8d5c9917) (w 0x3a7276aced50701 0x3444b044b98972 0x65c0cd893281a3 0x134c266894a832f)) (q (w 0xee430b83f49db7 0x15bc1b6868a9ddf 0x94427a87aa86db 0x184c73186b30a5e) (w 0x1a044488d6b0c9e 0x1ecc3ae82cb1782 0x346068893a8a5f 0x22fc60982f106dd))) (q (q (w 0x1a2e33887948adf 0xd2433a839d1a91 0x1ace3e28de4873b 0x39544478e910309) (w 0x3e447c881110a6 0x3934371895b0a96 0x3b14395828d1d42 0x2cbc3118e790e9e)) (q (w 0x30844a387c71c6a 0x2fd426984cf1db6 0x3bac25c8493096e 0x12e677582df0e1a) (w 0x152e13682691071 0xef225cc4b91d39 0x1ac23e2c3e70842 0xb2c2438bc10d02))))) (q (q (q (q (w 0x193c3ae87b30a5e 0x14842aa85988a5f 0x22462398e1e9023 0x277245fc4d10971) (w 0x17b44a748f98692 0x32241104c13929a 0x39da644c7151782 0x1b6c3c14a6394c6)) (q (w 0x3a45f84e1f8dd2 0x1d2434588369cc7 0xa42345c303061a 0x1c2455c82a50386) (w 0xeb61d6868a9cef 0x882345c7fd106d 0xb84517425184a2 0x1ae035807c8ffb))) (q (q (w 0x1f61d383a3123d 0x20da48fce511ced 0x24ca73cc3050626 0xd3c76a4e91861e) (w 0x3bc614782a89d8b 0x391a779c48907f1 0x36c277ac30d04da 0xb8449d4ef79896)) (q (w 0x3bee72e89669df3 0x103c00980170741 0x3bfe1468d429dfb 0xae018802b0145) (w 0x245a018c9c91221 0x23405149c984de 0x10842278012811b 0x108641c88c08147)))) (q (q (q (w 0x230650c830f12c9 0xdba043c0870149 0xb2a780c20f0426 0x154c6e242cb8dd2) (w 0x216642c80a49e07 0x1652782c4830b29 0x308c7084f0788e6 0x3b841c8859c9847)) (q (w 0x17cc4f64e118f06 0x1cd2784c9f313ca 0xcc4644455d8aba 0x83c13c80248663) (w 0x9e60308370804b 0xe1c1c0826d1a1d 0x96047802486e3 0x23e41a8e5106e1))) (q (q (w 0x255223bc4771d71 0xe9239ac94f0be2 0xbc0ec4c89801a 0x3c2e0788bf09d73) (w 0x3c3623a847f0019 0x2992274c1a909d1 0x39c4634439f873e 0x388a634c26d061a)) (q (w 0x1b9637786e50c1e 0xcc2711c42b0f0d 0x27e2738c21d0432 0xc0c15348f991f2) (w 0x20b441481c30fde 0x3ec735870903ca 0x1fdc5e680f50576 0x178a07ac28d10aa)))))) (q (q (q (q (q (w 0x2fb207dc3d10c1e 0xb644f741e58622 0x3c3e16387a89053 0x2b1a788c73f0ab2) (w 0x23a43a148299052 0x2544272882891d3 0x19ec63948299452 0x3c4e36e84c298e7)) (q (w 0x79278acb031ab1 0x17720f2c18b069e 0x15042c14f178c16 0x3c6631d8d588a83) (w 0x3c6e4a187e116f9 0x3c7655387d115a9 0x24043c786991ab1 0x391c41f87f71602))) (q (q (w 0x1d4c382828d0552 0x77c6314f1f8e4a 0x1dd2631c72506aa 0x36428d82a91086) (w 0x378a790c31b0e0a 0x1ed45d14de38e4a 0xbcc0a581329747 0xe2791c1690172)) (q (w 0x84c11c82350292 0x19841f383ed0746 0x1b5c38984c302e6 0x5a479187830f0a) (w 0x3b3453541498172 0x121c70583eb1dc2 0x1b8c3c1865d066e 0x4c450d84c50dae)))) (q (q (q (w 0x12645bc8149025e 0x69c0d1875f0802 0x165424389d10b32 0x138c541465d8a42) (w 0x22fc54a865d1e4b 0x138c4a4465d92ae 0x1ab446b8f2794ea 0x1dfc2008407091a)) (q (w 0x3ca63af85210e1a 0xe14795ce950d41 0x2884334826f0692 0x28ec5498923151a) (w 0x3b243988733055a 0x11743f984871dc2 0x3cb6386877f0c76 0x3ca63af85211e52))) (q (q (w 0x16540c0865d0972 0x14842cc81a5034e 0x3cbe27289488cbb 0x3a9c0dc81d70815) (w 0x13141f383eb1436 0x121c7708f2f1c16 0x4bc2ca865d117e 0x68c098833702d2)) (q (w 0x1dfc11b8599034e 0xcde3af85210f06 0xf8413180110441 0x286c262873b13fe) (w 0x1abc3548ddb080e 0x5b40b58337091a 0x1004203813102d2 0x16542cc81a50cba))))) (q (q (q (q (w 0x14843bf8783046e 0x2de479741318ebe 0x197445f813102d7 0x5a42638f2e8263) (w 0x4c436b86dd0a0a 0x16643af865d117e 0x52450d41318a42 0x1e1433082111e5e)) (q (w 0x1b5c36e85050296 0x1d7c45f840112d6 0x1e0c0a5816a82db 0x22fc3af816d0e26) (w 0x165424481af090e 0x4c4290859906ee 0x52410e813282d7 0x22fc797416d8172))) (q (q (w 0xcde39a8742843b 0xa945ae88e709ca 0x139449e465d8dfa 0xc040df865d0d5f) (w 0xfac3c18ee10b8a 0x1b5c371871907ce 0x2d4c26384c517ea 0x121c2cc81af02da)) (q (w 0x131a0b6c5950912 0x26bc3c181490dae 0x351c0b681ab0296 0x5ac10e849916f2) (w 0x4c42cc875f0802 0x5ae2908595090e 0x4cc262800f07c1 0xf820b6c2f31e46)))) (q (q (q (w 0x1b5c14443eb82e6 0x8820b6c16d0f06 0xf846d18cc70376 0x286c26181730216) (w 0x1b5c32b86ad0d52 0x52c70f87830f0a 0x101c24c8b79025a 0x4ac09885950b32)) (q (w 0x251a095c5210ebe 0xa26272812d89c2 0x1aa432bc2c90bbd 0x42c70f87850d5a) (w 0x286c0b980b91e46 0x12645bc816d0e76 0x4c42ca875f080e 0x197629085990356))) (q (q (w 0x6ba0b5c16b0511 0x1c4c330848b0cba 0x4cc3c187850426 0x1cec50d80b91e46) (w 0x1d7c200840702da 0x4c429085950b32 0x1232099cb790932 0x101c09981a90256)) (q (w 0x14842ca85990802 0x122c1c88f288257 0x148438687830302 0x219c6d241338ebe) (w 0x19a434e88d502db 0x380c5468a990be6 0x2a4c0d68de91476 0x8dc099848d0cc2)))))))))) (q (q (q (q (q (w 0x1e0c3bf83010c76 0x26444a48a750e1a 0x1004203812b152a 0x165422e85990ebe) (w 0x5ac45f81310a42 0x3cb41c887828257 0x4ce24481810e1a 0x2d4c5098be91bc5)) (q (w 0x28bc180814b035e 0x2b6c36b873f0f06 0x351c0a48ba3098e 0x266c54a849916f2) (w 0x122409989d112ae 0x1004203812b090e 0x14842ca85990ebe 0x4ae0b588bf0262))) (q (q (w 0x1ea098c30f13c5 0xcac3c2407b8d16 0x5262a8812a8267 0x2a520a5c8bf1409) (w 0x22fc4dd416b8972 0xb5c16a89f48917 0x12e61e584c2891b 0x1e1463c832b1d71)) (q (w 0x11f41da865b086a 0x155c783432b8f9e 0x19762728f24886b 0x279a330c3ab1979) (w 0x155c25c468b917e 0xc8411d80768973 0x348c1d240778602 0xf2c25c8d311036)))) (q (q (q (w 0x8ee2ab873f08e6 0x1232195c5270655 0x155c6ae448d89ca 0xe8466d8ac48d5b) (w 0x5c0068d111b6a 0x123449d496b8026 0x22fc66e42d585aa 0x130c37785e6891b)) (q (w 0x1bbc26149ff8e76 0x1c4c2e28ea716a7 0x31e639b8c9696f3 0x325e225801307c1) (w 0x4e2663c4851c81 0x1b5c58841398aae 0x357636b8f129623 0x42a1ccc7370731))) (q (q (w 0x13c42618da38ab6 0x139446d4ddb8e76 0x130c6d184c89d4f 0x101475388490e62) (w 0x1f3c0a48cdb05aa 0x378c42788169b47 0x25ec4968a1300ee 0x28bc563899b1cfa)) (q (w 0x1de19480bf12ae 0x139449e8bf51389 0x139449f48178a56 0xb5403b8817109f) (w 0xca4180852b0a0e 0x2b6c272895a80ef 0x17a403bc78100ee 0xfc41fb83c10b76))))) (q (q (q (q (w 0x35747048d2b0e62 0x155c25c8181035a 0x4c21b84350d5a 0x336c6d18e0b018e) (w 0x42a40bc7cf0292 0x103c3568b05034e 0x185c03b4da38022 0xfdc1e085bb0bd2)) (q (w 0x6040d68d2b07e2 0x10dc21a86ad0aae 0xe9470580c70026 0x336c40b86eb0dba) (w 0x1f3c0a482d51b46 0x205e6c989f480ef 0x1241f883911049 0xf4c3e78c4b08fa))) (q (q (w 0x13243758e109b47 0x27d438687310c3a 0xcae3e785270656 0x21341808b5d1151) (w 0x284c1f88de3104a 0x1a44ab8a2f1336 0x11f416a832b0c46 0xf4c3e78c4b034e)) (q (w 0x20963708c7a8657 0xf4c41289bd0655 0x2d543bf432b8a4e 0x24f2588c8251622) (w 0xc04272893f138a 0x13c45fa86dd0f06 0xb5419587410c4a 0x20944de8c4b0356)))) (q (q (q (w 0x196c65485e90caa 0x2c4421583f100d2 0xf4c23e87cf0a4e 0x10ac1f8806913f2) (w 0x149c1e98da31622 0x222195c7cf08fa 0x207460388a90452 0x378c426885316ba)) (q (w 0xd5c65f88df051a 0x238400c81b901da 0x234c42d88a3131a 0x38419583ff11b6) (w 0x69c0d681ab0a6e 0x149c625847d0b2a 0x2fc3e780770822 0x1ff44ee401985aa))) (q (w 0x5c006801880ef 0x386003810a8113 0x1b0464f42298032 0x1dcc35f87768657) (w 0x14fc33787928d83 0x1a141eb8d368ee7 0x42408083a08eef 0xffb))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456776133339973017135667135255494038388785156),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,628950012817067022547109953668),(17,124522052807082149096259589),(18,596749970605233053198351302801),(21,7674732831760427630725),(24,23928558387878532827359213299402252312),(27,604186074354943536044875022504),(30,1324087980348203017),(32,4685909879624235917343),(34,108203214755541699262603271),(40,113260906021007),(41,1035941177416278159),(53,5131994374424140835061297017135237),(59,106115086876726),(61,262466260059102798556430442500),(62,574474000446768720772995268740),(66,130302598054029),(67,4219246330294658328979492876386436),(68,5152358504997523792227912499404993),(70,62870046294216368882516103),(71,3568273057008844520987282489614878585668354080),(80,53199193144132843315757192),(81,1076480171736342663),(86,314474553079777614694311190581),(87,131954818023521),(90,7342691439533838475398),(95,1491011),(96,14363025563),(99,1013429776953188487),(104,11275567125),(112,819742003734659205),(113,12080873621),(115,1071984270166769830),(122,4828271966373406593117130012688183737151037486),(125,74357461319993474833260710),(135,1121523314164293758),(142,2150128559605231334346751075393563),(143,1153058410180968679),(145,1270082716897075218),(149,1153060607929073883),(150,13422764056),(152,2576165636215955190222519139557405),(153,9445872506202152771757),(154,9445881507353287975057),(156,9445746393866841620625),(157,257522057164172478927826354196),(159,708130115659372115451963482134),(161,14093884491596093177907),(164,1153060607929049303),(165,139102583685172),(181,139104865665144),(182,15975452360723302440985),(184,9408979012007554154656),(185,1108007568553951367),(187,5152286701149998147341654684778638),(191,5152281744856110891827563379024007),(194,626471413245747492230952173737),(203,85768417058849),(216,1842008535035191302),(217,9335137996365679403184),(218,9445872500153832145056),(219,13872496543863466238055),(226,1315079681447600132),(227,1315106070263595045),(228,1315106069726666756),(236,810742502202318980),(237,1026919682631049348),(241,32038674285319895036256262),(242,2576175541550101118205813579833369),(247,75264192600716641195188359),(249,819750800968704151),(250,1035927981128999046),(251,1035927981531652230),(253,309521886228262374873621823536),(255,73753182904656193364828329),(258,1693419988264484965),(262,19647332235247982129446937),(266,314474553079777614144354091056),(269,7221260810945623479514783197593604),(270,16980295801),(271,14093884494345342033979),(272,102266259734690),(276,42208120872938807694998955266707480722),(278,111225344864159680141066285),(285,70125999540869394259697826),(286,1396146124343336982),(287,14020088509750529499195),(288,4259940559476217273453168278638742062718500924),(290,11437512780695877312527),(292,93098061459255695694307332),(294,128452426897000134244352014),(295,100067437764742),(296,860289795288826018),(299,105014636109975),(309,11806208974138261053457),(316,123615100138413450204356614),(324,1638521),(328,419247152002633912475140212974032112369668),(334,5071206585475893846501901630660791),(338,1387141674136010772),(342,136905774579798),(347,1396149973036613654),(351,1121513960731312182),(357,9445872508951536099516),(362,1581239),(374,8338387735762541395992),(375,130870721258093759498174490),(379,123159664394265),(381,9076897086833086128283),(382,1148554810553671881),(389,14020088509750529450013),(399,307041168527758110209454997532),(400,1139516821281816738),(405,1711436585126035507),(407,851279847053607069),(408,77380587593326032837787810),(410,1139514621251829917),(411,113647882516824965675647000),(413,1135012671898681500),(414,314474553079800153585719427120),(421,1441187618040832017),(429,9408979014204631015586),(431,1148557008100139191),(432,3416421),(433,9408965514402811355295),(435,633902378211998707190869541023),(436,1148522920622260386),(438,9408965512752537133215),(440,1000352269977598010409483690016),(441,1144019871287656606),(442,1035950524204638342),(444,108505778346419773397311553),(449,2535581005434108737882547497992209),(459,62871706577752443885592712),(460,1148541614467727558),(461,1010274529158647972564272996414),(462,38387195225417763256680495),(463,13208949690512576405571),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(470,8194407950801318875095517702299680),(473,11953940561512800755716),(478,112163609419908),(479,125357748953220),(480,125358017388676),(482,262474421489161483201370275844),(483,77078208564472535988822173),(484,12027664488512367419398),(492,999917328669073543),(495,963883583378350214),(496,1035941177416278150),(497,1035945575865442438),(501,609136020754357694537387278535),(505,71637415024765417651994760),(509,15053020595190753755202),(511,923326993851793540),(513,279807395833728110513388732462),(514,932334193106534532),(516,8265123243004034752537),(517,986377388634980484),(518,9445881521099197178046),(519,119860593524899),(523,1724914395572043808),(528,277332120402588641210264829996),(538,9445746396616157946057),(542,100059182440469),(544,229256563433501),(557,71939277553794800009076881),(563,38387564200851427920691238),(565,111225344864159682557190192),(566,111225344864159680946511889),(571,62569327548896197049720968),(581,16980295843),(582,1139530566855147724),(591,119861130453138),(595,8301940153461960220805),(604,9076811512392852299977),(610,122060220711062),(613,1148536115969646727),(628,8302034753246343700625),(632,1040449725517078678),(633,126035128804232467466305562),(637,75264155684704446714396840),(641,2576153250165031468994611160416276),(649,1148544913002610895),(650,38388006967726499579748405),(663,631425893486010170042979098786),(664,138553499295900),(666,13423149143),(668,119688342092277903713206338),(669,1144031963700273247),(670,77682892848727232232439986),(672,106389051208812818512216095),(674,2576128491667288936085707345477676),(677,15089945617330784911409),(686,1148557008704381135),(695,2854842515468004553090506548517137812328530076),(696,1135039063399170237),(701,1711436585663037531),(703,38388006895667805359087654),(722,15436906723),(726,911158025127196121707256872997),(729,14020088509751603486811),(730,138554573168781),(731,107598678058756989990314020),(737,1062977070777794724),(740,3568538478916780642102079643193135147400708102),(745,108205022599515166275854406),(746,108203546823956623799140390),(747,1080995317846433966),(748,139652339056665),(749,8302025743298779676831),(752,13208440776058035019846),(754,77078356174462170833584300),(765,1008926177124515936),(788,14020088509751603191861),(791,15237542093418975084594),(793,2150158270771006118243477641109550),(794,14093884498193834369118),(795,4686036011203080994878),(796,11806425149670295044141),(799,96718677692073663508422681),(800,32040297616812779986280454),(805,2271899778577775274351287710793772),(806,13429788191944442740780),(811,74357719601440902302064791),(814,16644636697),(816,107598678076773038438522953),(817,1135039063399170220),(818,1135037413527748780),(822,108203030288100962167349295),(825,314474552710676099483480530992),(827,38387674912839417496821815),(833,77380144848956864553672879),(837,16980295848),(838,1144046262788341966),(839,1144046262788341934),(840,1080995317645164718),(841,1144046262788145326),(842,1144045712428351662),(854,9445746393866841956512),(855,12080586804),(857,1139547611298930919),(859,77380144857966262831538351),(864,1711436585126035516),(874,75264155698215245596508328),(882,1040447525889581191),(922,1080990362527146008),(930,1441256894924070972),(931,933444573054567718107344601165),(932,14905541226988472623148),(934,63477898215840277688793395428265082942),(941,631424987086784354852172718237),(948,1144052860663316666),(953,14093884491595690663998),(955,9408884439714182652111),(962,1153060608667254972),(964,1387141674538803225),(969,1720444884026638398),(970,38387453479834795660148768),(973,5213203264276220065956782671282351),(974,1153045214430617760),(981,1153061708313116862),(982,126456656355462),(987,9445881522749001294014),(994,114912321380484),(1006,1751936540138848260),(1007,11437553313091718209561),(1008,1787965337157812228),(1009,9187541525778134745284),(1010,1751958533056086060),(1011,1823994134176776196),(1012,3318039),(1013,7748447747163028619411),(1014,75566866777478066511241399),(1015,1769972931565568044),(1016,126035128903311657187844116),(1017,1153058410180960457),(1018,3514653),(1019,3547445),(1020,124826092412252981700476978),(1021,3318025),(1022,7932987261437885997188),(1023,3481873),(1024,4706083583113257583045430704406660),(1025,38385793097219529056239648),(1028,3449113),(1029,3514649),(1030,3547417),(1032,9445872500154771439775),(1033,3318043),(1034,111225344864159682556985361),(1035,2031784),(1036,262470492037476332793191841836),(1037,122060220588179),(1039,3547423),(1041,3252517),(1042,138003139313814),(1043,1080973871396036632),(1044,876598),(1045,3252519),(1046,30830043577577798159613956),(1047,14499618272979467206722),(1048,2515281263158786803703400460992540),(1049,1783483730447679532),(1050,14942340130748496445506),(1051,1819512527466643500),(1052,1842030525603495980),(1053,126035018231857714196570165),(1056,15790975927630359339028),(1057,3121461),(1060,1117012568181407864),(1061,2924855),(1063,12214804534),(1066,3547447),(1067,127243944051482240049889330),(1068,515042602433362833698198765704),(1074,139653412757623),(1075,3547457),(1076,3187015),(1078,3318085),(1079,3252551),(1081,111225344864161882050388047),(1082,3318087),(1083,130568490055422470280331314),(1084,14610298737421724516418),(1085,1108007568822427783),(1086,3318109),(1087,92368775725188),(1090,292173496603584993957834391574),(1091,3449173),(1092,3514709),(1094,15034138720),(1095,3514711),(1096,8302025738900263403679),(1097,900800198816596040),(1098,114852565098911131977130029),(1099,864771401797632064),(1101,1134987379439861884),(1104,933445177517486532621052477519),(1105,1143994578694602878),(1108,1387141674270367769),(1109,3449189),(1110,3481957),(1111,7707625167042290613445144036737044),(1113,3383655),(1115,3449191),(1116,3481959),(1118,1080944183911415920),(1119,2072663),(1120,7084369465202650300469),(1122,14462751817976295047214),(1123,963850593599782998),(1124,11806488233050628382752),(1128,3481969),(1129,819735405523927094),(1131,1139547611097530583),(1132,1035908187637710950),(1133,80273342496792),(1134,1008886589873487968),(1135,810728206269186100),(1136,657604719426961424),(1137,299617157098853693286259228704),(1140,1715937986401435752),(1141,314473344264642967556124311583),(1144,1134992872366907445),(1145,4611978781543446609949),(1147,93696104744499372399837215),(1148,1144014372185055295),(1153,314470926191642825358326612016),(1154,14020088513050473963580),(1158,14130642861308592652320),(1161,5756032705080064180249),(1162,8560329705973257527462),(1166,93696104730988573517668377),(1167,67132261031769992436841700808414363654),(1172,1108003719927357575),(1179,115154685855335948302827570),(1186,12544781373949824614420),(1193,7748766872050815147554488925601854),(1204,77380661380308926490812592),(1205,4564081967666118052877509807964262),(1221,77078356138419626764943519),(1222,711649014467035166),(1227,1108020213407473814),(1232,1148550411231920335),(1234,9187550532977523703905),(1236,9187491976835109216406),(1238,9408965514402811355326),(1241,8781695141207319584934),(1242,633901773564567400001813487778),(1244,9224493560170953719986),(1246,9335178524913699397813),(1248,15053034108739421585474),(1250,4464580473187998277652),(1251,299617157098853693286393544736),(1252,756683909819277361),(1253,8523422693281114529927),(1255,111225787599526599590420497),(1257,86441664383096057816621070),(1259,9187514494832574906515),(1265,314473344264642967556929617951),(1272,108203399286036679835312166),(1279,8781690632659889864870),(1280,1117003217701371920),(1287,124826276857169123925016614),(1293,1108007568822427798),(1294,8892344063958369771656),(1301,14647012061239258005510),(1307,5192928284428498061084938158391454),(1314,13577312602189103489072),(1320,8855473082259450224692),(1322,1144014365272825887),(1324,2454463750954141672437497559515153),(1325,8892375602350102446216),(1327,299616552193046385068060434461),(1328,9408979023552627589310),(1329,1080990369707925609),(1331,810733703222796349),(1333,1116972980930379896),(1335,9445818456959444811983),(1336,7932955736241568268438),(1337,77078319244940828349309135),(1343,9335178533710127866013),(1352,8302030241949530955840),(1360,14020088509751603241019),(1366,8449424029661579591814),(1372,11363649248705133256724),(1378,8892371098750475092164),(1380,279808000370424893023302664236),(1382,9335137994716411928752),(1384,74357498236005667501957255),(1391,11806208974138932191261),(1392,15034138745),(1393,14093884498194169839678),(1394,14093884498192558907423),(1395,1148536116574019782),(1396,3383607),(1397,2547993),(1398,3416445),(1399,7564052382712138514580),(1400,14093884498193834369086),(1401,1153061708313116883),(1402,544759509646406076895413289100),(1403,11437535333329435811862),(1404,945879886451055134942964211737),(1405,11437512784544503603222),(1406,11437373172956055117855),(1407,1148539965200285846),(1408,3383679),(1409,3137917),(1410,1013428127551529110),(1411,10330469431197724491784),(1412,2535603292889062664220725840937040),(1413,93091568025196665124397081),(1414,1144045712428294318),(1415,1157562001754161216),(1416,77380587570808036982833302),(1417,108203214782563847118823494),(1418,1724945185656176744),(1419,9150310206077084893214),(1420,13577312604388730724423),(1421,12950091770787864870978),(1422,9445818456959444811977),(1423,9408979022453115945148),(1424,140204713124072),(1425,604182443666302012290700673096),(1426,2548021),(1427,3416405),(1428,616567892340718221979176992792),(1429,73753182891143743537709225),(1430,4295409688),(1431,8053587992),(1432,74357498236005668642955430),(1433,2629941),(1434,11400380605617169367072),(1435,14093884498194169970782),(1436,307042076661112988414421516332),(1437,12147228696),(1438,14093884498194169970750),(1439,9445881522748867313852),(1440,999917328266420359),(1441,14093884496543291547703),(1442,9408852905719019782279),(1443,3137857),(1444,2629943),(1445,314473646385435442613838397520),(1446,136905640345652),(1447,7933005284632488460420),(1448,15237582613718174720038),(1449,1108010317802823878),(1451,287228385649131817761157406740),(1452,1153060607526084765),(1453,1044947826982305928),(1454,3416373),(1455,9445872508950931939516),(1456,9445872508949925167261),(1457,114852565098911132782436397),(1458,1080989263015518232),(1459,14020088513050674954269),(1460,1724914395571945504),(1461,1391648023012311072),(1462,1108003719122149526),(1463,3449209),(1464,14093884494344268242975),(1465,14094388902452215595070),(1466,633901772974235567993786794144),(1467,8560329705974398263431),(1468,626467786025548770678129852580),(1469,9445872500154973159629),(1470,14610384314611744227394),(1471,123158724870169),(1472,1144046262788087982),(1473,77380144857964063808397509),(1474,9445746390018014355616),(1475,314474553079777614144353992736),(1476,9445881518900643610814),(1477,11400619296397084499990),(1478,292173496603584993958035767328),(1479,314474553374993101358482817084),(1480,11400650854583918886972),(1481,309521886338902304169849552916),(1482,136902620020790),(1483,11843332145867213127700),(1484,14362091606),(1485,14094708658021262041135),(1486,435603969843311442845647254387574379651132),(1487,2576175539735826751410799137669158),(1488,13422567448),(1489,631425893449107672498691563726),(1490,8302034746649542385821),(1491,38385793119740276106379296),(1492,13423149153),(1493,3121473),(1494,314474553190408538990710325280),(1495,74357940935341591244529842),(1496,16710549528),(1497,86867928686625),(1498,13540387581146570522690),(1499,11806488200064138477599),(1500,9445881522749001547998),(1501,3137847),(1502,136902151143476),(1503,623995533130310267332200071364),(1504,1139514621721690274),(1505,14130777986341454708796),(1506,11363716799950899028004),(1507,107598936367221066481573924),(1508,1139531116677685405),(1509,76473561146694288360972489),(1510,11437512784544503603238),(1511,11437553318590417379366),(1512,14020097521899533074524),(1513,76473634987712128990462130),(1514,14020097521899197399100),(1515,9408979023553701355727),(1516,1153058410315186405),(1517,136902151159862),(1518,136903560536150),(1519,8855464076159572877366),(1520,940942028867007175288410374204),(1521,287221736446443471758726266900),(1522,633901471333153050184327495884),(1523,139651399532569),(1524,1400652473152479257),(1525,1148555905367113890),(1526,309521886338974364513270726688),(1527,37783433354935644281241632),(1528,11437553318590417379350),(1529,9408663734191356371094),(1530,12080873493),(1531,9076843046387410083975),(1532,3137895),(1533,8855464086055177527368),(1534,114852565098911131373248581),(1535,2576158207669025284389225705693222),(1536,7261870196599025378302320429162534),(1537,63145550647122476797166260155119796292),(1538,37783212016539602115731488),(1539,1387137825643986969),(1540,11437553318590417354790),(1541,9335097462319832473769),(1542,76473450466227645402628272),(1543,1720444882952634419),(1544,9003056068993060806820),(1545,1035953266741813272),(1546,1067476821644779680),(1547,287221736446443471758726299680),(1548,14020088513050473963612),(1549,14020088513050473570349),(1550,14093884496544566927422),(1551,1441240395807178812),(1552,14362771508),(1553,2352974934330993486388430870093844),(1554,19647332212727234408218646),(1555,16913186940),(1556,123151745474633),(1557,62870599741582824055120008),(1558,14093884496544566927454),(1559,1121523316177813670),(1560,3121509),(1561,13171538285660035973180),(1562,9076811512392852299974),(1563,1108009218089869510),(1564,1108003719121903763),(1565,118210789040275),(1566,9150553435095270719608),(1567,77380661420849020926615742),(1568,633901470742785174533660311708),(1569,14093884496545103724606),(1570,314470321470415540720478142508),(1571,8781695141208258961583),(1572,886403456061535570322036416582),(1573,9445872500153832251552),(1574,9445746393866908729503),(1575,9445818456958974943392),(1576,9445746390018416705693),(1577,9445746396066401747101),(1578,14647012062339038109700),(1579,93996011761017758568054792),(1580,2535581006341135292622127065735221),(1581,73753035317191151377784965),(1582,9150490364358582894712),(1583,77380144857962415681773744),(1584,1148541614467629206),(1585,314473646274736963223181254703),(1586,8560329696077853819015),(1587,1148541614467727510),(1588,500946821961624773695481621470613831303213),(1589,74357940935336641697374386),(1590,123314603042287727034376258),(1591,11474167580812160262173),(1592,73753367372096930460573897),(1593,74357830281905344760897734),(1594,633902378211998707192077582498),(1595,767600205018338591858888204310),(1596,9408979019154581078231),(1598,968373436358566035),(1599,7564052382712339865754),(1600,77078097884006443927306402),(1601,11437512784544503373843),(1602,9445881522747390746814),(1603,1080994217999442092),(1604,65894242622850079749456006),(1605,77380661434362020106969276),(1606,1148536116574019785),(1607,59487983381331663684235822655876169829),(1608,981897982156210240),(1609,8302016732800721682577),(1610,1144034165945630846),(1611,8486484173537817460935),(1612,1085473625552068770),(1613,11806479192865823432736),(1614,136902083084340),(1616,1032478869355459468290238750770),(1617,93696104730988573316341785),(1618,115758115495227372037423126),(1619,107599010140684363347304516),(1620,8744801651410163278022),(1621,14020097521898996146236),(1622,14020088509750529458235),(1623,9150553421901131186296),(1624,14093884496544902029359),(1625,9076766473646994022559),(1626,1040453574143393993),(1627,9408979023553701462238),(1628,9408979020803647135934),(1629,77380661420849020255322271),(1630,107598678076773038438522948),(1632,1139547610426384585),(1633,14093884495993535733819),(1634,1071983720276877513),(1635,8302016732800855900305),(1636,292173496529775496914805170198),(1637,108312969494662),(1638,122060220710935),(1639,74356870862035935812698271),(1640,118207567093831),(1641,1108007568553697430),(1642,14093884494345342009403),(1643,77078356151936474907336882),(1644,8523395679379461947524),(1645,65894390187793823386845316),(1646,981902380337037398),(1647,9408947493957323702462),(1648,74961592138865116760277112),(1649,881448370989392170525762625604),(1650,15237582613718174720022),(1651,633901773896676362166604251298),(1652,15237582629114894598206),(1653,107603142224867673034735684),(1654,8560329699926614810760),(1655,8892371093253386739848),(1656,314474553190408538990576066592),(1657,114852565098911131373150253),(1658,2941239),(1659,13245293703768039637030),(1660,5192893616968946841756749807296674),(1661,122408425186410819356295234),(1662,14130737419306097909779),(1663,14093884496544365264951),(1664,114852565098911131373150237),(1665,1144046262788145329),(1666,628946084324738670260160675976),(1667,11474018942780788867080),(1668,1022576255735541137062188507191),(1669,869283245211238424),(1670,981897982156111924),(1671,14905446628856175190060),(1672,1080983771162443888),(1673,9187518998432538239112),(1674,8560226111637156855941),(1675,1044947826981871749),(1676,8560226109437932347527),(1677,8560221605838304977032),(1678,8560316181430479683716),(1679,609136625549358428175966994566),(1680,8560293666731079549064),(1681,1044949476249747589),(1682,8560316185279173566662),(1683,15237582626915334209587),(1684,1080995317645164735),(1685,122060220211335),(1686,1040455223410417811),(1687,1144052860663341242),(1688,999917328266616967),(1689,72241878047169870420320452),(1690,68916446482413364322566276),(1692,77380661420849022000029855),(1693,1148554810553671912),(1694,7895918079571503816727),(1695,1144046262788169902),(1696,1387144422915194909),(1697,93696104744499372198453273),(1698,12027664488512367419431),(1699,1040455223679312073),(1700,11437445232199360462895),(1701,93696104915636158038458375),(1702,3456759802610970293228846808983953707041439748),(1703,108203214755541699263078479),(1704,140202431144134),(1705,981897982156128310),(1706,11437274089914821238809),(1707,9408961004756541432034),(1708,14020088513050138124341),(1709,1076488417469587590),(1710,134705074331846),(1711,9445746389468392456351),(1712,549707643026093256057979797638),(1713,93998336402091954316025894),(1714,14130768977492731273276),(1715,76473782561672966145056988),(1716,16644374601),(1717,9445872513900143747292),(1718,13423149177),(1719,1135026966690889852),(1720,15827828883382608625684),(1721,1080989266169765993),(1722,16644374625),(1723,68916446482413364322640007),(1724,14093884491596093440062),(1725,115457101755155197662339103),(1726,1080990365681393769),(1727,73753367372096930460377261),(1728,9003096605238333579428),(1729,1121526065091354820),(1730,815243902068105350),(1731,1376353),(1732,1121527164602982497),(1733,8560329699926614810820),(1734,85839452097665674579779604),(1735,1720444884026613847),(1736,16644374553),(1737,1376377),(1738,14362673177),(1739,77380144848956865694474416),(1740,4612172442924828999709),(1741,13423149081),(1742,107598678099293235598630948),(1743,9445818456959444656288),(1744,9298172442926567202940),(1746,11806488200064943775769),(1747,1040457421293019305),(1748,108207678930658481849253958),(1749,11806208971389683367967),(1750,1396180210076278806),(1751,15033761817),(1752,119860593524760),(1753,9371959419221405409406),(1754,1035947774888738918),(1755,9445881516150320652447),(1756,819742004003135622),(1757,15385147558008279416877),(1758,131957436235919),(1759,2393557084698662332589892580884502),(1760,9076883578784056991945),(1761,9408884439714182586569),(1762,9445881521099398504670),(1763,8302025743298712903840),(1764,8781695141208057897161),(1765,9445881516150522241214),(1766,1135012671898681519),(1767,14093884498192558989367),(1768,114852638899398225093468189),(1769,11363716799950764785693),(1770,2474746160557239841457292339200020),(1771,8560329699926145007752),(1772,1080990362929848399),(1773,4685793756448725631185184772735110),(1774,9335097462319832539309),(1775,1153058409308299399),(1776,16643792920),(1777,11437553313092724842521),(1778,1153058410181042407),(1779,2535600817613557656686692804059165),(1780,140754200355045),(1781,11806353092075787255839),(1782,1153058410180968663),(1783,9187577559523157352663),(1784,11363757335096324431897),(1785,1044945619904946245),(1786,9335137996365948010660),(1787,11806208975238779346969),(1788,604184865318429934081275101316),(1789,9445881507354093281437),(1790,299617157098853691636656283670),(1791,1153045214430625887),(1792,633902378359595187678180262094),(1793,633902378359608698477062373582),(1794,9187564039926100779041),(1795,11363757332347545362452),(1796,138003609215111),(1797,1013428127148531847),(1798,11363739317949035880468),(1799,8302034753246612496544),(1801,11806208974138932191257),(1802,9445881507354093740240),(1803,73753035317191153793925269),(1804,8523332621290513662121),(1805,8117288054694580748349),(1806,9003051565391755419781),(1807,1153060608063275196),(1808,14094316844858177626215),(1809,76473782561661419192361148),(1810,15385107008019447037972),(1811,1896081971496255592),(1812,4259615217133407037068699517697311712884391967),(1813,8744801638765309755528),(1814,73753035317191154398240964),(1815,1148554810352263394),(1816,136903559659574),(1817,9335178538108174434461),(1818,136900539498520),(1819,11806488200064943783967),(1820,1747451633954234372),(1821,309519165997544756919495245870),(1822,9003096601389706879145),(1823,567611759564566626206602904013685966127110),(1824,119860593524904),(1825,633902378470167539337812926622),(1826,8117414157133615939717),(1827,314471831225602389870454898708),(1828,14020097521899197530172),(1829,100067638165525),(1830,98966649946133),(1831,14020088505352482988085),(1832,14905446628856040955950),(1833,756690507694350397),(1834,131953475846165),(1835,77380144848953015792959657),(1836,1085469776657326242),(1837,596747854320938922644857962632),(1838,1013398437381013534),(1839,77380661420849020725223623),(1840,633902378359595182179548192902),(1841,11437661439067005837365),(1842,981897982155915292),(1843,815233455163146264),(1844,77380144857960215047700649),(1845,11363649248705133297709),(1846,619027450555899340452879679642),(1847,115457101795695841719599151),(1848,9445872508950931792053),(1849,945882908765622199109221318703),(1850,111225861386506744799698991),(1851,51177428023221085793878941840464576518),(1852,14905446628856040898589),(1853,628947897750361596845895303334),(1854,136349911810069),(1855,76171182104311845520310405),(1856,5111761501465224958596606862622853),(1857,123155772080149),(1858,594283460661206683532781674650),(1859,74357830281905344559308966),(1860,9150598491985956544632),(1861,9335137992517052792977),(1862,1013429776953188485),(1863,121509458256004),(1864,702597280091775000),(1865,8560316184729215893636),(1866,3023169),(1867,1013431426018943123),(1868,1661864000788758560),(1869,115457101795695838296924199),(1870,16643981399),(1871,12148088919),(1872,1148554810553598177),(1873,9445872500154972758173),(1874,1085493418036633764),(1875,80273342496889),(1876,74961702832839809687953528),(1877,1121524411662123080),(1878,309517049787010571166598676524),(1879,77380144848956864352297136),(1880,8302030248547540246552),(1881,5192893615759873448193380253745328),(1882,85770296336408),(1883,11806425167262682431505),(1885,837766848812695697),(1886,314470018906806646047871598609),(1887,9335169517714511872120),(1888,77078356151935922735431837),(1889,115457101755155197461012511),(1890,2576153250165031459983562205552660),(1891,9445881507353221210272),(1892,1153058410315161801),(1893,851279296895164548),(1894,8560320698774204096645),(1895,74357498236005667501695111),(1896,8560329707621518287023),(1897,981897982156275784),(1898,2576153250165031468994611160285204),(1899,8264843959344669401113),(1900,5132071149981424160061995609325730),(1901,1835095),(1902,13577871053491706396720),(1903,9371765731442414837814),(1905,1387144423049437213),(1906,9408884439714383716527),(1907,9335083938325132976273),(1908,9187564039927510933664),(1909,1376343),(1910,9187577554574884798590),(1911,9187509983536231809157),(1912,11363716799951167463444),(1913,8560302670631463428232),(1914,314471832996512338944708681748),(1915,633901772974222057194904616984),(1916,16711688216),(1917,8301899612812734611484),(1918,981897982156251268),(1919,93696104744499372399779865),(1920,864796144030818462),(1921,77380661420846272550281435),(1922,9445818456959444811981),(1924,1080990367829262441),(1925,93696436884977388666396697),(1926,1085487370991116421),(1927,77380661420849020725026967),(1928,77380661420837475383173271),(1930,14130768977492395434037),(1931,75264709141078651300290758),(1932,14020592917858610585653),(1933,309517049787010548074169810948),(1934,9482761497890326970464),(1935,2576175538828136249009048058765332),(1936,4612235516959112183837),(1938,136352864600089),(1939,14362935382),(1941,11843318662559812943920),(1943,14362288214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb41c08b491b59 0x1564530481d8692 0x17fc2ee485b8e6e 0x1742530c72f0b46) (w 0x1bcc261403f807e 0xe9426145d18dce 0xb8443f4b558746 0xd243a981fa98f7)) (q (w 0x327e45f8a2083f7 0x193641c88c30c99 0x1afc461cce910b9 0x17fc2e24cbf8702) (w 0x1d5c3aa8e3a99d3 0x1b3478c85c29a6f 0xc4415282a9037e 0x308e1468c229b47))) (q (q (w 0x36b60dd81bd0bc5 0x38464dd873b07a2 0x103a75cc7d11bc9 0x183443f4ee18a46) (w 0x3c4e30c887e9e0f 0x3b8278cc4851749 0x2c543c74ee18a52 0x3c8e37c87530e36)) (q (w 0x31e258dcb1b0a9d 0x12142cb4c798ab2 0x383e2948e0e9e53 0xa3406680db0009) (w 0x28ae0668a2a800b 0x13146b0845502f1 0x3cb622583e082f3 0x30460de81b91821)))) (q (q (q (w 0x198a235ce9908d5 0x21fa74cc5c11822 0x44005801505be 0x6e41088e989e63) (w 0x33520decf13037a 0x1c3c0de435186a2 0x3a6626f8938837b 0x1732789c2d910fd)) (q (w 0x31ea6a2c5cf1a8a 0x31ee008800b002a 0x2e02799c1a71899 0x17fc61785df1d42) (w 0x224a79ac72f0e1e 0x547088f3789c6 0x12dc49c80110016 0x3cee21185989e73))) (q (q (w 0x2c00a8f071e71 0x134c49c4f078022 0x234a783cf071376 0x23644d880ad05b2) (w 0x31ec44b89a31e0e 0x26c6008800b002a 0x146c3a8875b12bd 0x393c6ac8981136e)) (q (w 0x22b44808d430cc2 0x20fc42287f715d2 0x1ca418887011152 0x44005801511b2) (w 0x26fc16c88d3051a 0x3c1c46c85eb1d32 0x225c4d189390c7a 0x44005801518f6))))) (q (q (q (q (w 0x3cc446f89b113b2 0x44005801513aa 0x1d6c0de89c28eb7 0x4400580150d2e) (w 0x268c3118f36837b 0x231c398874f1272 0x3a644df87c7117e 0x2c00881bd0e1a)) (q (w 0x13ac44941bd802a 0x257e27289388eb7 0x5400581bd14d6 0xf446ed41bd8022) (w 0x9bc0cc83869303 0x3ee39d80fa9363 0x176a4e1c4e514d5 0x1cc426149d98912))) (q (q (w 0x7742f388d898f7 0x14ac4ec8f368bcf 0x62c4708e65131a 0x101420581990326) (w 0x36c40de818107fe 0x6f41ff84050816 0x39962ac8b549bb7 0x3c1e2f886691e45)) (q (w 0x1cec39b88d91146 0xe8c63d8a6b0986 0x376c44d81bd074a 0x26340c58db091b3) (w 0x101420588d90ab6 0x36c246cc1bd07fe 0x23642fd8ddb8336 0x6f41ff84050816)))) (q (q (q (w 0x234c1a488a291b3 0x2632798c73f0e6e 0xd241a788d31966 0x6f41d283a31146) (w 0x1dc24c6c8d91e62 0x39942fd4cb38a16 0x2364798898d1bb6 0x6f41ff84050816)) (q (w 0x1cdc0de8e6491b3 0x376e03883f4931b 0x399614683111109 0x3cc62fd84df11b5) (w 0xffc2058405131a 0x15b45aa498d837a 0x3ce6321876c9e6f 0x2d446bc86670bcd))) (q (q (w 0x6f41d183a70f2a 0xd241c2885d1602 0x6f429b8b548bcf 0x156c2fd4b518e62) (w 0x132408584e70986 0x188c6ed4f3d8e62 0x9bc4708f3d1da6 0x234c43f8b510bce)) (q (w 0xe8420587311e26 0xe941ff84050746 0x263445188d9037a 0x1bf43a145e79386) (w 0x102c2f38db091b3 0x179e0de83ff080a 0x32606480d50fcd 0x29aa275c4eb11b5)))))) (q (q (q (q (q (w 0x38ec3b648e19d4e 0x177412d8692931b 0x21bc6a24b518bc6 0x179c1708c909bb7) (w 0x102c2028ea71092 0x3c4e43f81bd07fe 0x347a79ec55918f5 0x134c46d4f3f8c16)) (q (w 0x10142058f1319ba 0x3cfa7a0c1bd07fe 0x3a7c66e4f3f8e5e 0x102c1ff84051e26) (w 0x5ca74fc87f037a 0x15440b94f138aae 0x3d163da812a9e87 0x38b61f78e2d177d))) (q (q (w 0x1b6c37484291c45 0x37ee3dd8dfa9c47 0x3d1e688800d1e81 0x3d2623e80c7002e) (w 0x16643ce859d0aa6 0x19c0464f4b8f76 0x182c1e68d24811b 0x11ec2428c949e9b)) (q (w 0x31ce1eb8c729e9f 0x305a7a8c5651435 0x241260bc7050622 0x23f41538f538d9a) (w 0x367445888ad0fee 0x228a458c7050c7a 0x130a7aac0ff020a 0x3d5e39d85dd08ae)))) (q (q (q (w 0x3d6622984570989 0x30d2767cecf1a3d 0x54261ac73b07ae 0x1b027adc0b30172) (w 0xe1a18ec31d0c8a 0x286a7aec317032a 0x1f442ca4f5f8aa2 0x168c6744f6188f2)) (q (w 0xf445624ce98e1e 0x3d8e30e88d6958b 0xa340c980cf17c5 0x373c222878e9ecb) (w 0x32c0218b011e36 0x2f8c442885d0042 0x2e9c6788381182e 0x3d943928753051a))) (q (q (w 0x8618b87050692 0x276a065c34715f9 0x3c446334afd85b2 0x2e9e75086d90dba) (w 0x3232cc6591d5d 0x3d3266dccdb0796 0x3c5c5a883fd089e 0x3c6e26f893c9e23)) (q (w 0x108c6864f67940e 0x2fb27b4c4f5089a 0x34327b5ccc90d9a 0x25a7b6c48508f6) (w 0xd3c5d64f6f84c2 0x3dce31189da9ee3 0x22127bac3171ee1 0x18f45338bed0d9a))))) (q (q (q (q (w 0x299c6b24f778e02 0x3ab26b2c7531b9e 0x29cc1f04f798cde 0x1d2c6ae8dc502e6) (w 0x1d2e39886d90dba 0x119a6e2c3790bc1 0x97c11044678692 0x3df60b7859a9ef7)) (q (w 0x7741e18b6d0599 0x20ca5b6c5cf0b9a 0x3dcc3a74ddb9bb6 0x1cc478d8a070f8e) (w 0x280c5a68a150296 0x3dce672885c8297 0x2d527bfc61f11ad 0x3e0666c810501fe))) (q (q (w 0x300642a88b71801 0x34327c1c10705c5 0x24f27c2c4790906 0x52e0a58f8789c6) (w 0x16642ce85511ed9 0x4e42948d0c9edb 0x3db60d48f6d0a46 0x16642ce85511f09)) (q (w 0x1d3c3088a089f13 0x3e2e0a586f70e02 0x3e366f286db1c5d 0x1b641e583d11c01) (w 0x1eec2ac8ea11aba 0xc047ad4f8f8e62 0x21746d2842d1e82 0x261470c8d2300d2)))) (q (q (q (w 0x16345ad8ce51aca 0x3a429b855b0b12 0x13c426189fb1a1a 0x1bbc3a782d90972) (w 0x1a5c2d38f110db6 0x1cc40a58a17127a 0x27f46a383d10c16 0x34126b2ca0305c2)) (q (w 0x30bc66281e703fa 0x182c34b8d651412 0x2d42682ca0307a2 0x1cc436a85a30476) (w 0x237a6b2c3d10c16 0x42408085891a46 0x13c426187d505c6 0x3c4436d86ef0e9e))) (q (q (w 0x182c1e88d051aca 0x1cc45018697134e 0x2ede0c58bb6934f 0x3cf2682c34f170d) (w 0x356e3758e091ab6 0x3dea6b2c38b0b35 0xbc435d86b9046e 0x1ac413b86949e7b)) (q (w 0x3dee2f58cbc9eb7 0xf0c1e885e11415 0x2ef65de8a129f23 0x1bac3a785d70985) (w 0x175e39687a90db2 0x24227adcf5b0d75 0x1c943c7890f1802 0x177c02c824e9803))))))) (q (q (q (q (q (q (w 0xc844da4f938bba 0x49c0a8427784ee 0x54639d8c72824f 0xc866a8887b07c1) (w 0x3dba43dc8e917a1 0x17c3f0445988b2 0x6840bd405f80c6 0x3a143d74063820e)) (q (w 0x6865798ae682f7 0x11cc4dac4e31405 0x28447c88a0895cf 0x23d47748ec91166) (w 0x1c0c27187711406 0x13dc29184c314ce 0x141c3988ae71a1a 0x16442c784231ed2))) (q (q (w 0x2ef44fe8753127a 0x30843578a130296 0x28241c1891895cf 0x3ba476484891422) (w 0x52c53385910a0e 0x1cb427c87a9067e 0x163c7b48ae7142e 0x27f429189630326)) (q (w 0x1abc509893d177a 0x164625b8c208707 0x112e227844b0341 0x34347c383831405) (w 0x285c2c88a050896 0x3da4503858f15ce 0x33fa1c1cf1b0846 0x38ec46249638692)))) (q (q (q (w 0x8fc3b68cf30fde 0x1af439084490496 0x2c040b38ae30f26 0x227c44e881f15da) (w 0x150c1a78583114a 0x389c467423f8ea6 0x2c043a6424b8d4a 0x2e3a224c6691166)) (q (w 0x35e22c1c6f90e36 0x1146a5474d962a 0x1e1c3538782913b 0x231607f88de913f) (w 0x284a13bc7cd04ed 0xd6c3db46af8d5e 0xf0c2e6435b8e6e 0x124436784c30f6f))) (q (q (w 0x180412d85e28d9f 0x1a4c39d83d10b46 0x2bdc4b147cd8d1a 0x237e02381e2919f) (w 0x2e8a503c4890269 0x1cdc65b4a138ab2 0x2bde0d98cda95cf 0x2b9e33f856915cd)) (q (w 0x16620a8c5fd02a1 0x32025c7c59b0706 0x17ac5894ba38e6e 0x23125e8c72106f2) (w 0x155c68648c5820a 0x1be47244c218aa2 0x32063b18e0098e7 0x1ea4673825f1771))))) (q (q (q (q (w 0x6a42cb4bb98eba 0x97612e8096996f 0x2f861b08aed17c1 0x18f42fb869d119a) (w 0x33ce12f869299cf 0x11b267fc3490709 0x2fe42f04d4b8bee 0x21a44404e279d86)) (q (w 0x10e413784710792 0x2f445a5833d008e 0x19a42f583790b9e 0x18f43a985a10e42) (w 0x178c1f48ce8867b 0x168c30b81fd0402 0x107c41a43e98e5e 0x1dbc3b885490e92))) (q (q (w 0x24046c78b370f1e 0x1c8c41f87f71602 0xcc07244398ea6 0x3962019c2090562) (w 0x152635c87a50eca 0x8be178822f04a1 0x3184128c49b0215 0x173e39b85590986)) (q (w 0x25ba046c4810119 0x28143b2c949019e 0xf0c2e98cce90d3 0x41c26384c50de6) (w 0x1cf41ea8ad08ba7 0xda467985de9103 0x2f4639e829d058a 0xb323f5c2c90fd5)))) (q (q (q (w 0x1cf40f68c4704be 0xf7c6388bd09b1f 0xb3422982f1002e 0xa5c2d1873d122a) (w 0x84c00a800f0e2e 0x127405e849b0dd6 0x198c6e0801697a3 0x170421583bd1c93)) (q (w 0xa7419282af0b8a 0x2438b85a30e7a 0x127424d86eb0426 0xb145e885de853b) (w 0xa762d1873d053a 0x40400b8c7107bd 0x177c16684531702 0xbe43b3800f122a))) (q (q (w 0xa5c14e86f517d6 0x5438b873d0b46 0x3922162c2130432 0x385c2e285c10856) (w 0x1d9c16287eb0562 0xa7437a82fb0ec2 0xa5c2d1873d0426 0x370c3b4429d8e2e)) (q (w 0x2b844fa42c5880e 0x2d4466283e70b2a 0x13fc3b186930fb2 0x1bd4162801709f2) (w 0xb3c16980b71c2e 0x10ac11b86530566 0x7546ee85c50b82 0x1cf40f481ed0442)))))) (q (q (q (q (q (w 0x5438b82970b46 0x194c67942c5853a 0x88415887a10b82 0x2dc6c782cd0dea) (w 0x5438b82970166 0x177c48a8453053a 0xac639e85a3058a 0x7542e082370565)) (q (w 0x1d7c00b42378e2e 0x133454a42fb9796 0x16543afcae1154a 0x100427f8bbf0f8a) (w 0xbec3ec87691a5e 0x40405e83df0dea 0x3a1c6c782cf05a6 0xac411b82211dca))) (q (q (w 0xb1448a85df08a6 0x240078015053a 0x1c5c14b85a30e7a 0x88424f8c6a817b) (w 0x385c32984070566 0x75c76685c107be 0x16fa14ec717000e 0x193c76c889f1d1e)) (q (w 0xf6c6c786931782 0x7c448a85df00ae 0x1c5c14b873d1102 0x231a158c5a31bba) (w 0xac605e82b1117e 0x311c34483df1229 0x385c1598bc103da 0xac400381d71d9a)))) (q (q (q (w 0xac638b82970b46 0xacc33183250441 0x170470b83bb046e 0x75c766829d0b8a) (w 0x311c0dd81f10746 0x168c39e85df0bba 0x6ee05e8717052e 0xda40608bc11cd9)) (q (w 0xac466b875d0d0e 0x1c5c14b85a31bba 0x22041de40c18376 0x2efc2e081d71996) (w 0x1bd424f84010cc6 0xa5c2d1873d17d6 0x19e406080bd0e2e 0x22041d0429d8376))) (q (q (w 0x8dc2e280351c2e 0x1c5c14b85a303aa 0x1aa42ca41d5817a 0x10041de85bf0d4e) (w 0x1bd424f84fd09ee 0xb4c166875f05f2 0x7c448a80571702 0xa5c2d1873d1102)) (q (w 0x7c60dd80bd0e2e 0x2f40f8807d10fd 0x1f60ea829d0442 0x3427e84f70b29) (w 0x19ec35386a90dea 0xacc3af866305ea 0x170470b82d30776 0x1f40eb8ecd0b8a))))) (q (q (q (q (w 0xa5c2d1873d0442 0x75406081bb0e2e 0xe8c76683de80fb 0x1a246c7891500ae) (w 0xa5c2d1807d03da 0x274202bc1bb017a 0x15c4dd82d309a2 0x1f638b8d7e80af)) (q (w 0x2b42060cf411179 0x198a0ddc73d07ba 0x170400683250cf6 0xd466583bb0566) (w 0x7c638b85a30742 0x2ebc0f88aad0b89 0x36b40f681d50442 0x1cf42f18da70bba))) (q (q (w 0x6ec05e8717052e 0x198a0f8c5a300ae 0x1bd40f68e870ef2 0x345d784990442) (w 0x170470b83bb0566 0x7541d181d70b8a 0x2f438b82970e7a 0xf5c1e885a30376)) (q (w 0x37e205ec05703e2 0x2f400581b91822 0x168c02b81f107a2 0x6f44e640578e2e) (w 0x6f624c8bd2817b 0x35b20eac18b12b9 0x7b602b86030c02 0x7c606e80df0181)))) (q (q (q (w 0x180c2ff81ed13e9 0x22fc4a4405780ae 0x2a0c271895683db 0x125428584f2846f) (w 0xac623f83f8853b 0x4ca162c1ad0271 0x107c5da41338cbe 0x1be42c1876f0482)) (q (w 0x1dc427787530e36 0x2bb447788670ea6 0x1d0c4728b0111ce 0x18dc22286f90e36) (w 0x89c3b742419e46 0x2f52167c31506fe 0xd2418b837f1756 0xbe638686b285eb))) (q (q (w 0x3d1217dc7b91f19 0x1c4c5e543258aa6 0xf76382862887b7 0x3d0a1efc72f1e2d) (w 0x6944ec44958932 0xd463928350893f 0x333a225c5690895 0x1c0c2bd44f38e7e)) (q (w 0x2b628a80ac89ef 0x193227ec7070cc1 0xf5c7ab44ff8c56 0x15ee39d8f808a2b) (w 0x18a117c22f1e79 0x15a40d0406386ba 0xd7631684208343 0x3cd2210c6130a5d)))))))) (q (q (q (q (q (q (q (w 0x103c4b5452f8b46 0x19361fe8f4c8c53 0x255a224c7210891 0x1ca444e464f9652) (w 0x198636286ce8cbf 0x792344c72917fd 0x15bc19d41e58e0a 0x15be3978f108677)) (q (w 0x8fa353c73f16d9 0x250c002423f831e 0x3d639580f4800b 0xfe2354c7bb0e95) (w 0x68c72646b3876a 0x1d8c78146c597ea 0xda463a46cf8f7e 0x256c4b48db08e7b))) (q (q (w 0x9ae18a826a8e97 0x2f9239cc7390e79 0x4947a3473d9706 0xed4314475f8252) (w 0x172c56281511a8e 0x13bc3b846298d2e 0x35745dc47678eaa 0x30623bcc5590f6a)) (q (w 0xc6c58547a18ea6 0xee42e247c58e0a 0xba417382ba8fd7 0x168c3008b3085d3) (w 0x20c04648818e76 0x11ec2428ed2811b 0x5c62ac8170913b 0x227e39b855902e5)))) (q (q (q (w 0x18ec5808b730d69 0x271c5f6885d0bd2 0x22f637c87530702 0x64c1a4841712c5) (w 0x25763088dee882f 0x25a62ad8f3b1899 0x29ea4b5c4851b69 0x122455e89c789c2)) (q (w 0x154462985970f8e 0x6a445f8a8d0a56 0x25ae23d896a939b 0x220c13684710495) (w 0x376441788190806 0x310c3c987590ce2 0x15d455b8a5d1986 0x26541a78abb0132))) (q (q (w 0x2c541f288651582 0x271c7738aab14c6 0x1f1c55e86fd10ca 0x36d420887cf1482) (w 0x167429b85570ab6 0x5c44e6896b0b2e 0x2a340d4852b1d16 0x155c2cb424b917e)) (q (w 0x22fc546440388f6 0x289c16c89ec88e3 0x2edc42e8b011686 0x2aec2ca826f0a6e) (w 0x20be3e38655084a 0x10d42ca8c9718f5 0x20bc432cdb50aae 0x2c7c37587511582))))) (q (q (q (q (w 0x26544a78e330f0a 0x6ac0d1814d1482 0x52412589270a56 0x53638687c708e2) (w 0x9bc1a7870b0a05 0xccc55d8a411416 0x120c4ca8301065a 0x14dc2ad8ac1036a)) (q (w 0x1e742cc81711b6a 0x14ac062814d0b3a 0x1f1c0a4824b124e 0x2e44eb414d88e2) (w 0x156c2c58af502a6 0x38241f08c7a82a7 0x11f43bf86eb02a6 0x1c342958425084e))) (q (q (w 0x54e1fe87c70292 0x35c4ca8ec51581 0x6040d185370ab2 0x14ac2ce8595129e) (w 0x290418084710f8e 0xccc505870b065a 0x253c2718a7a82e3 0x5c40a98db5086a)) (q (w 0x11c43e381490a56 0x20bc4a7414d829a 0x6ac0d18a41132a 0x1d445608865036a) (w 0x38cc3c28b1f0dd6 0x1f1c3868149029a 0x11c412589270a56 0x130c23e83e0829b)))) (q (q (q (w 0x1b841fe85951c12 0x13944a741538dd6 0x26720a6c14d157a 0x3c2c6f18a970ab6) (w 0x10ac17f8cf882e3 0x1d3c52d86d90dbe 0x2b5478e861d05c6 0x2a146898abf1d86)) (q (w 0xc0408c84e300b6 0x243c08d88a901ae 0x3b46df8b5d1016 0x213442988550316) (w 0x5c44ce83731ade 0x14dc2ad85510aae 0x1e2c15a837713aa 0xa8439883490e4a))) (q (q (w 0x42a0b8c575051a 0x121c0d185951d2e 0x178456a8f1d1dd2 0x2acc1e183d1157e) (w 0x357426381730972 0x15d439886dd0e1e 0x92e30e8dee836b 0x165c1fb852319b5)) (q (w 0x12240d480710822 0x15342a3892f011e 0x2edc3c9826f04d2 0x2ba442a885d121e) (w 0x29b4565818b1a86 0xd24392828d13aa 0x55c01685e6811f 0x3d4429180ff02aa)))))) (q (q (q (q (q (w 0x2d04707875f1ade 0x31ea016cad50346 0x2afc6e483d10dde 0xb8c04786670cd2) (w 0x2b5415082b506ee 0x27da047c1710496 0x267404781578c46 0xc043988171005a)) (q (w 0xb8a016c24b11e2 0x3492196cea10c46 0x109e1fe83cb08e6 0x127c4428199125d) (w 0x35bc7a8852301d2 0x23c4ce81a31c1e 0x109c0168f6512fa 0xa343988ab30e12))) (q (q (w 0x55c0b883490e4a 0x25f4291849e884f 0x6640c9899d125e 0x286c07488850316) (w 0x24bc0cc820c88e3 0x162e1da83f900e2 0xfdc24d80690809 0x35bc66d84b91a46)) (q (w 0x27542388da10b16 0xa841bb82e3051a 0x2d042024471856a 0x11cc4ce8d230936) (w 0xb404783cb0972 0x55c213847111e2 0xd24392873113aa 0x6d4478402d82e2)))) (q (q (q (w 0x21445ae88b91152 0x131c0748bf1109a 0xad40b8802d0dba 0x23c4454402d8e62) (w 0x42c4268e9716ba 0x1ca40b785950576 0x3a455f8ee9090e 0x12e41e8833f1a52)) (q (w 0x1e943d48c6702e6 0xcb436c86dd1aba 0xb456e87bb0ab2 0xa8439882b506ee) (w 0x112c2cd402d851a 0x55e2258d64811f 0x2e9a0dac4e312b1 0x3d7c299432d8f76))) (q (q (w 0xfac6ae44278e62 0x6d60da8a8487d7 0x256416c802d1461 0xb64fb82e11496) (w 0x6d60da8c27169a 0xfd416c83d10219 0x272c0728035004e 0x242c46740278166)) (q (w 0xd2445d88b910aa 0x3961468be2806b 0x285401684e31509 0xb64fb895905be) (w 0x33fa238c61f1bdd 0x309a2c5c19904de 0x10a4692402d805a 0xb740a5479d87de))))) (q (q (q (q (w 0xae048802a905f 0x336a048c7bb140d 0x148c28248659c1e 0x134456c48838252) (w 0x133455348f1805a 0x4a40bd48f191e2 0xfcc2df417b8ec6 0x156c2bd43f3876a)) (q (w 0xf3e1e783f6925f 0x8e611c84330cc9 0x34624b5c26f1eb9 0x182c6c5497d87aa) (w 0x104c27b8818933b 0xc1c14988848827 0x1eec5c48ea0938f 0x3ab44c649cb8ac2))) (q (q (w 0x27361018e56931b 0x2f924eac1a318a1 0x357438789d788a6 0x27663e884710c3e) (w 0x276a503c6d90f49 0x1dac2918d0d13b2 0x1f4461085950296 0x14ca4ecc591140a)) (q (w 0x16540a5876b080e 0x164450287d11842 0xa0c72b4a1593b2 0x5bc78081af0cca) (w 0x207450b87a90d52 0x11c438782d913f6 0x285468684f913b6 0x2764533842701d2)))) (q (q (q (w 0x2e3c2ca81810a0e 0x27f40a5876b1842 0x28143988741177a 0x296a40ec7d10b22) (w 0x2736214842f139a 0x18ec40984f70241 0x8f418b8d97106e 0x320c0b1889504ca)) (q (w 0x207c57683850702 0x243c483886710aa 0x1c946e780ed138e 0x285c4c28753069e) (w 0x60429b85590ab6 0x28344e68f890b2a 0x1d045de89fd0296 0x1f443988f8b127a))) (q (q (w 0x1c3c504861f103a 0x281416c89fb08e2 0x8f649e89b50b22 0xfaa40ec70f12b9) (w 0x8f44ed43eb8dba 0x14140b48db8847b 0x126423886d905b2 0x30847c48f5f092a)) (q (w 0x120c1c18f8513b6 0x281439887d1047a 0x3db448c41698b22 0x282c5c38f7704de) (w 0x3b450b89a70e4a 0x28244fd8f8f068e 0x280c76482d90c46 0x27f40a5818b1f0e))))))) (q (q (q (q (q (q (w 0x1cc449e8741177a 0x5a45088591140a 0x3e3c0fd8a16847b 0xb643118a0913f6) (w 0x68c53387311d92 0x69448c826f0296 0x1644502855b171e 0x2ef44fe823d130a)) (q (w 0x7ee0b48a110e82 0x7ec11ecf871405 0x146c17a41fb93b6 0x32441b42f58e06) (w 0xe0e28d8cf08193 0x299c0d48e970b2d 0x131c46289851c26 0xed42f38c210936))) (q (q (w 0xf4c1e58a090772 0x1c41fb83f91f22 0x22dc2c589190912 0x258c487890910ce) (w 0x276c3118afd13f6 0x8f41f289a714a2 0x7ec3dd8a170ea6 0x281439881691422)) (q (w 0x27f40a5893d0b22 0xfe20a5c741177a 0x3d9a0b4c3b900de 0x10942e1414b8296) (w 0xed45ad83ef0402 0x8f60378d1483f7 0x109638786111a75 0x16461108beb0fd9)))) (q (q (q (w 0x1f920a5c14b0d5d 0x2d4c6e44345868a 0xd1c0c68a588d5f 0x101c64047ed8e3e) (w 0x14e22a8052918b 0x14c48cc40f19b5 0x204466e405388aa 0x9dc56644559896)) (q (w 0x36418d8e0c84ef 0xc3c59a82a89023 0xca40a5493d851a 0x106620c8bfc8653) (w 0x4a4aec0eb1a99 0x1f24c2c4951e26 0x1aba03ec5a30bfa 0x2dea2fec73b07a2))) (q (q (w 0x39bc32546af8f96 0x2b8c3c784451032 0x111434c864a934f 0x2b8c3c7837f1ab2) (w 0x1fdc580885f1202 0x30b234cc83f16ba 0xb844f949b59892 0x276e2698a9293b3)) (q (w 0x347a4fdc2dd0295 0x1fcc1e886db05ae 0x1f54170860b1bbe 0x158c46249fd8e62) (w 0x281626f8ef89407 0x296a504c42f1eb5 0x121c5c28375009a 0x282e3878eec809b))))) (q (q (q (q (w 0x3ba402682fb13f1 0x121c2ce8a0b0f3a 0x15644fc4a0b8c3a 0x1f4c4f48ee91416) (w 0xb844f24a0b85c2 0x27645028a0b141b 0x27f45048d529417 0x121c30e87d30d5a)) (q (w 0xafa504cee909ea 0x121c2ce8a0909a6 0x1e2c3e983771446 0x281477c82d71416) (w 0x363417f42bf93b2 0x1b6436f87f50322 0x32646f288471246 0x1f141c48285071e))) (q (q (w 0x21a435d8f5b0636 0x14a4217802d12de 0x187415083fd1896 0x1f4c243859d0a0e) (w 0x62408c41919376 0x16c42989231016 0x35c0768de3050a 0x11444c886b907ee)) (q (w 0x64466e8d5f08ae 0xa3430e878b09a6 0x1f4c243859d09ea 0x10bc48c41919dd2) (w 0x20744fe879d1eb6 0x167427a81910d5a 0x1e2c3e984871dd2 0xb8415f89e90c3a)))) (q (q (q (w 0x27ec4ec8a051df2 0x1e5a0c8ca0d1416 0x3d8c34542858a6e 0x1d4c61f89f8857f) (w 0x365c4b0863b1e42 0xe2c26f89e90356 0x1cc43a786d90726 0xa344fb861d0fa6)) (q (w 0x283415f89dd1b2a 0x3be417082d70322 0xafe4ec819193f6 0x220a1c7ce0b0181) (w 0x2e6c12646df8aaa 0xd54122867503be 0xafc2728ad2848b 0x378c5dd8ae4849b))) (q (q (w 0x93612689548f2f 0x21a639b85631435 0x204418d851b1721 0x40406048118dfe) (w 0x156439c48838212 0x23a64748c728e73 0x348a4ddc42f0cc9 0x24ca4ecc60707a2)) (q (w 0xc6c4744a0589ca 0x9fc32c4a098dfe 0x282e268894884ff 0x13d62cd84f50b39) (w 0x4043fe83a307dd 0xe841f741098212 0x3d7c66d8013002e 0x42639f823b0212)))))) (q (q (q (q (q (w 0x40461d8f5f19b5 0x154458e41018e7e 0x28463038e108ffb 0x31cc50ac22b0549) (w 0xd6440c4a178632 0x22fc5444a1b86a6 0x1f4c3de869294a3 0x2a162718a1e94db)) (q (w 0x246c0d280ab0912 0x7f448088671362 0x7942978d59130e 0x37a451987db0ea6) (w 0x16d4516820f1c6a 0x1704118863b1c7a 0x28c4188870f039a 0x52c2ff85a31816))) (q (q (w 0x7361708a1905be 0x3a84118c4df1445 0x17fc38781cd0a5f 0x1c3c29741cd9c6a) (w 0x130a297ce350bfe 0xf443e6849b1a42 0x1cbc1de8f4107d2 0x16d62ff85a316ee)) (q (w 0x198c54bc7c70461 0x1c3c67485c10856 0x38d46f485ff0b46 0x2a5c6f441cd839a) (w 0x24bc5104a979c6a 0x36945b189870872 0x2d743fb885f1202 0x1f6c1888753054a)))) (q (q (q (w 0x177c3338a971462 0x7340df81d303f2 0x14bc5198e4b0e16 0x17fc2d1872f145a) (w 0x37a451489ab017e 0x286416f814b1c6a 0x1f4411841cd85c2 0x27746f48e35039a)) (q (w 0x7e67c986b8839b 0x1e2221ccf2b070d 0x15946d8452f8606 0x2a5e16c8d86925f) (w 0x3d62331c663006d 0x2a5c0e64aad8592 0xa7c24d89b8952f 0x17fc2d181bb1996))) (q (q (w 0xa94421876e853f 0x27e418880d70ea6 0xb4382893b13be 0x52c16b8de90fb6) (w 0x15c6c181bf0c76 0x1f1c0a449b999d2 0x196c00689e91567 0x15c6c1823503b2)) (q (w 0x29c20ecc3d719d2 0xda408786f3097e 0x26e43c58ee50b22 0x17fc2d1870f03b2) (w 0x360c6748235017a 0x1e7c16484c4821f 0x1cbc2ee85e31bd2 0x2d420ecc5a30bfe))))) (q (q (q (q (w 0x178c2ee81d9155a 0x17fc2d1872f021e 0x2e041078662821f 0x12fc006853d037a) (w 0xb0c1648c2f07ae 0x168c387872f1bd2 0x195c44180570bfe 0x168c39788830776)) (q (w 0x1f6a0ecc10f0bfe 0x3211ac1bd1ebe 0x1f1c4f442c38776 0x1bd401b82130ed2) (w 0x3041de849b0856 0x37a416082350586 0x15c16b870f0376 0x177c6e481d9021e))) (q (q (w 0x1cbc2ee83d71aae 0x2e02109c5a30bfe 0xa7c10788250f32 0x168c38785c1006e) (w 0xde6f480570bfe 0x198c5a8820f1701 0x10ac4f487c71d42 0x84c6f48f59006e)) (q (w 0x1c3c397810f03b2 0x2a5c02b85ff0b46 0x1b347124037839a 0x279a02bcbef10be) (w 0x1b346ac410f9dd6 0x22fc3e38a8883b3 0x8d626989408427 0x43a14fc02d154d)))) (q (q (q (w 0x1d4c0f24037806e 0xb0e4218d588583 0x25041ddc4d31475 0xdc75c89e8897f) (w 0x73416c8a970e1e 0x288c26f8e34806f 0x9bc21c41cd85b2 0x14f62698a208873)) (q (w 0x1c424483f707a2 0x240443389b11236 0xdc512860d1956 0xb7c0a58311145a) (w 0x330451882e11432 0x14f22c8c2d9039a 0x18342c88a331f1e 0x73671a82d9039a))) (q (q (w 0xb640e68a851c69 0x1a141eb81a0839b 0x1776242859c8b23 0x30d426286ef1d9d) (w 0x27721ebc3d70aae 0x73449d45ff839a 0x198e18a88388caf 0x1b4c36582c30551)) (q (w 0xaa2161c3110e0a 0x1fdc47f81d983b2 0xc44382888b1112 0x27e47c78d948ed3) (w 0xc4427189e51956 0x30ec1d3856e8f33 0x279c1e88f8f1a46 0x245c244897d09a6))))))))) (q (q (q (q (q (q (q (q (w 0x1e6448088671362 0xc4427189e50c16 0xb5c4ef479993d6 0xdc0e685ff0f32) (w 0xb4c0a547998cae 0x17fe2ff87991117 0x366a3ccc55b1d45 0x12146d848ff9982)) (q (w 0x25f60d481390b3a 0xb40e688ff1275 0x22fc4b745ff8bfe 0x26e66cd893a91ff) (w 0x17fe0e685ff13e5 0x29c630583d10add 0x348a32bc4df0cad 0x1bbc2784a9788ba))) (q (q (w 0x1c343a08b22955b 0x195c4f44ab7954e 0x288a0e6c1cd0bfe 0x322ffc9e905b2) (w 0x2f5232bc5290a46 0x3ae40e64ad19086 0x43c1e88d9a95ab 0x24ec56a86db122a)) (q (w 0x73430282d90592 0x4344c08a84922b 0x245475c86dd127e 0x26060038009039a) (w 0x38bc33c86e90819 0x1f4416c82c713f2 0xbec519440d839a 0x24fa206c1cd081a)))) (q (q (q (w 0x2c7454246798a7a 0x2eb476a85070a6e 0xc444c38a550316 0x2f6c4698a1901fe) (w 0x7bc0a58e4b005a 0x37bc36d87110e1a 0x1e2c4c0893f0cf2 0x18143e88707081a)) (q (w 0xdc51285ff039a 0x2e720f7c5ff122a 0x2f546ac85070c76 0x2d743fb885f1202) (w 0x10361888753090e 0x3b1248ac2d91b29 0x29564c189818316 0x14dc18880d713f2))) (q (q (w 0xb426389a913be 0xcb446b86dd0dee 0x1cbc0f789151bde 0x18142ff82d30296) (w 0x245616c82d7039a 0x2b563868def03d9 0x2b8627a8eb10b39 0x245616c89151275)) (q (w 0x1fcc36e84f10a79 0x7343e8891503de 0x24fc48a8a850bfe 0x139c49f41ef922a) (w 0x11fc6a944e783de 0x3a411f447588ea 0x3494278898708ba 0x13b420084990aca))))) (q (q (q (q (w 0x14441e88a29017e 0x12407f88d2847f 0x126c5fb88d288ff 0x15cc23f84c90dde) (w 0x11d467789d90c9a 0x181401b872f047e 0xafc50c81ef0aea 0xbec51983d10d2e)) (q (w 0x7342738a1f1442 0x11d40fe8cee806f 0x1bbc24c8ecf01f6 0xf4401b84c50986) (w 0x734302872f1442 0x24fa01bc4e7143e 0xde01b81ef09aa 0x73401b82f91461))) (q (q (w 0xde0f78d8705b2 0x73654c84d312b5 0x12c1fb86ab1a7d 0xad46178f3f04b6) (w 0x47a025c5a3006e 0x256a0f7c70d0f8e 0x256a11fca8709c6 0x3b408c447589be)) (q (w 0x34b40cc880b133e 0x35c4518931108e 0x16c03480711152 0x348c1fb831112b6) (w 0x33046d98a4d15ba 0x11d45548d4705c2 0x182c01b82df0296 0x27e40e6823f07a2)))) (q (q (q (w 0x11fe3e98de4839b 0x1c041b08aed1805 0xd044e344d58c7a 0x39c05183f689cf) (w 0x199c4b140a387ea 0x23d40ee8b010bbe 0x177e3a98bd5173e 0x3d2326c2df0295)) (q (w 0x12bc2ef40f59ce6 0x103436d82a90fa7 0x1f4475c82fb039a 0x25044aa89470622) (w 0xa34381860d0e5e 0x133c01b82df0296 0x24564a582e11292 0xd1c4e3c1811109))) (q (q (w 0x2bb472749d981f2 0x32c5ab884d095e 0x3d2518c3110e06 0xad405f87530692) (w 0x3d6433872b0622 0x3d2c6af85231d61 0x24d407a81cd0f76 0x18bc15489470d8a)) (q (w 0x240447a87f71602 0xa3438185cb1c9e 0x133c249872b0622 0x3d601b814b1462) (w 0x32ac0e68dfb1269 0x12bc15487f71202 0x1c0c51880f50a0e 0xc4401b828d0d2e)))))) (q (q (q (q (q (w 0x221207ac63d0296 0x276449a462f868e 0x1b163958dfb1e96 0x36644a480f51265) (w 0xa3448a894b0c7a 0x1f4a07ac14b006e 0x1834397894d0b46 0xc4401b828d0e06)) (q (w 0x3c7a3e9c14b039a 0x7343e989d98692 0x1f4e0a58311006e 0x1f4c3dd8de91299) (w 0xb7c48a894b01ea 0xa7a07ac741165e 0x3d607a87d383da 0x2522002c0430009))) (q (q (w 0x3d607a85751db6 0x3a43c98bbb17e1 0xd2426184c90a6e 0x2fc256ec667122b) (w 0x2f544808855000a 0x1c941a4857f0082 0xae2572c3110e16 0x1614682bb000a)) (q (w 0x219c42a8381031e 0xf4456e80e695eb 0x1bbc56ec0370e5e 0x15fc4d28ba103ba) (w 0xb7c0a5860d006e 0x6046294afd81ea 0x12bc6d8893317c6 0x14542ef84830a36)))) (q (q (q (w 0x1f4436d86dd03f2 0x1cbc57e894b08e2 0x1c2c146860d056a 0x52c18880370692) (w 0x3d417c895905be 0xaa42578bd483f3 0x243c48387f715da 0x1d4c0fc866712c6)) (q (w 0xa3417c89590622 0xdc16f814b0e16 0x258c2578bc283f3 0x1c2c18887531e3e) (w 0x387446d45158692 0x1bbc24d86e514e2 0x252c5d083d1122a 0x14544ac870d03de))) (q (q (w 0x52c30680370e5e 0x1e2c0fc895505be 0x24bc085451581ea 0x344c1fb8009089a) (w 0x130c0f581fd1a3a 0x1bbc1e88add09e2 0x252c4d28ba11b12 0xdc15a872f03de)) (q (w 0x3d416f814b0c1a 0x24da0f7c5150cce 0x12942ef8bd50b3e 0xc443a98f1f095e) (w 0x7e44aa81ef12b2 0x183439787250692 0xb7c0a5870b051a 0x7f407341ef806e))))) (q (q (q (q (w 0x130c6d8879f16b6 0x252c5d083d11aa2 0x1bbc08f8ea10a26 0x734306872f0db6) (w 0x2d6a0fcc0f503de 0x3ec6a88db103fa 0x7e43bb8ba107a2 0x183407a81ef039a)) (q (w 0x24cc0d4859a8a27 0x339c6cc845d104e 0x251c4a683ab0c7a 0x3e3c3dd85590e1e) (w 0x199c289894b1d42 0x255418881f91aae 0x73459082fb12b2 0xb7c0a5828d03de))) (q (q (w 0x2cbc07a860d006e 0x1d0459740f58e82 0x3d607a893a83df 0x7e64b58e95139d) (w 0x4c00b85e70919 0x3192289c527001a 0x2f1c6ac451597ee 0x2ab427d459f8e02)) (q (w 0x27922f3c037056a 0x1ec45dc46e58756 0x209e24083f88eef 0x245668b808d07fd) (w 0x12e305804b14c1 0xe8a497c2df13cd 0x348a49bc6571d2e 0x11cc64849cf9d1a)))) (q (q (q (w 0x134c4974a6188fa 0x3492497c0f50296 0x3d2025c60b0096 0x9840534aad89be) (w 0x29a349cd030d26 0x39c0f9824f04b2 0x10b402480730d26 0x273c4ce83f70096)) (q (w 0x351c1eb85890b1a 0x2ab44f48eb91d42 0xf442f386ef0986 0xdc15a892f09f6) (w 0x1c4430587f305be 0x34f2025c14b0e5e 0x31c64440a781e2 0xfd20f9c47d08e6))) (q (q (w 0x27da127c3d517ee 0x15405142599ca6 0x135c51c40a38092 0x96612c89de87af) (w 0x366a216c0131e8d 0x3d40a582df0096 0x314c44e859a8097 0x1a1c2eb45898352)) (q (w 0x148c21645d78f56 0x10b22f3c5291d2e 0x6a42ee442d802e 0x314c09c842c8bbb) (w 0x32da09cc1a90bba 0x22fc51d45dd890a 0xaec5dd89628d0f 0xd2439286d30d96))))))) (q (q (q (q (q (q (w 0x22763378e3a8d27 0x10b2497c30f1ec9 0xb8a292c5250a5a 0xdc15a811f0c1a) (w 0x47e386804b0542 0x20b2296c30317c5 0x22145f180eb01a6 0xa3415a80bf0692)) (q (w 0x25a2069c7250e12 0xb846cd482d834e 0x1f1c5bf496981ea 0x2ab407a8969023e) (w 0x42c292806a823f 0xfdc004844d091e 0x7ac0fe8b5b1a3a 0x13c456e84c3004e))) (q (q (w 0x2c8417c8a710dde 0xad4397860b05c6 0x24bc4b883d10f92 0xa841098ab70692) (w 0x2c3c38585cb07ca 0x12c38687f30ed6 0x3304556803701ea 0x16d41fa4027823e)) (q (w 0xfa470e8cc507e6 0xb8c1e880270b46 0x2c843e482131546 0x47c30587f31982) (w 0xad438682f9155a 0x9e02582a1006e 0x113c69f8d510859 0xfa40f383f70d56)))) (q (q (q (w 0x1b54662888103f6 0x182c01b82b507a2 0x137c17b406b9bd2 0xf0408fc0f500d6) (w 0x7f46eb41eb8012 0xbda0fdc60b01f6 0xb8c0fd8213955a 0xa8407a8037056a)) (q (w 0x1e5c4c141fb8096 0x2ec3cd42f78a76 0xbdc097817702fa 0x1cbc4d28a6d04c2) (w 0x127402580f5006e 0x9c61387bd039a 0xe542b784fb13d2 0x11fc17087bd071a))) (q (q (w 0xad400b81eb03f6 0x1fcc305811f006e 0x5dc17b8c268177 0x27a44d28a6d04c2) (w 0x13ec0e683d5021a 0x1ef41c6839516a2 0xdc15a847f05c2 0x1cbc013804b01ea)) (q (w 0x2ee05d87f30c16 0x3542086c21301e9 0x3492097c10d07a2 0x5de30583df0d56) (w 0x5dc0f5c3d10425 0xf04006812f0fb6 0x1fcc08f802703f6 0x347a05dc0f50176))))) (q (q (q (q (w 0xf7c170844f0a2a 0x37046e183cd0fb6 0xad439787f30176 0x2ee3058027006e) (w 0x4be00383c1049d 0x347c0bbc1fd0bc5 0xdc15a811f025e 0x42a0fdc60b0e5e)) (q (w 0x43427884c30aca 0x7ec68e8009001a 0xad41ef8d25089e 0x2ec09786dd006e) (w 0x7ac397860b023e 0x137c54440bb81ea 0x7343cb8992825f 0xa7c2fd8d510aca))) (q (q (w 0x9c02580f5006e 0x349422684df0a6e 0x1cbc08683d10986 0x1bbc08f860b01ea) (w 0x7f468940bb8176 0x1b6c07dc10d01f6 0x3ec05d411f8176 0x1e7c07f857281f7)) (q (w 0x1bc03480e7074e 0x344c27884c303fa 0x1cbc377810d07a2 0x2ec20083fd0c16) (w 0x2ee07d811f0fe6 0x27a207dc071104d 0x3d205dcaad0176 0x35c611410d8776)))) (q (q (q (w 0xd24188870501ea 0xdc0258027005a 0x22a43e8840c823f 0x3d401b811f1526) (w 0x12c18887050c16 0x47e01380bb005a 0x47c0e682fb13b5 0x272c0e6411f81ea)) (q (w 0xdc397833f0692 0x7ee26980f483d7 0x7ac0488f1f0399 0x384c4d889911246) (w 0x35c4548b5d10be 0x434188811f03f6 0x182c07a80370096 0x43601380bb005a))) (q (q (w 0x34b429b87971311 0x1bbc1d38add18f6 0x15bc0e681fd00d2 0xad475c8ea105c6) (w 0x12c15080f5006e 0x1ac68e8027005a 0xf4405d8d47139e 0x13ea08fc60b021a)) (q (w 0x347408f86db02ee 0xf440358d47139e 0xdc15a872f021a 0x3d2035c0bb0c16) (w 0x1ac17089fd1b2a 0x179c7a5406b8176 0xf9415f86970356 0x31dc5fd8f208177)))))) (q (q (q (q (q (w 0x1eec2ac82fb0e1e 0x28e45f881cd1d42 0x1ac397860d05c2 0xa343e2883f15d2) (w 0x279407a80370096 0x18f4790410d80d6 0x2a0420e81230766 0x3ae425a880f10d6)) (q (w 0x1b742488c550fba 0x156c2bd89a90036 0x44c4c78145028e 0x3a407680eb01de) (w 0x29d453b89b7021a 0xad405f851b09c6 0xc6c38280cf00d6 0x1f1442388890fea))) (q (q (w 0xa340138aad053e 0x3ae07a80370096 0x1fdc45689010b3d 0xc4438282a7108a) (w 0x138c0358a0c821b 0x138c4b6411f81ea 0x1662091c06b01ea 0x177c73285070302)) (q (w 0x1c1414683110692 0x138c51c41778e4a 0x131c074817703d7 0x1e5c271898e82ef) (w 0x1b740bb85370ab6 0x181475c87d10db6 0x12c07a80370e5e 0x138c540417780d6)))) (q (q (q (w 0xc4406b8f1f0427 0xdc0bb81eb0692 0x9c14f806b01ea 0x8320bbc11f0096) (w 0x6040f5824f8622 0x179c2eb8599067e 0x1eec2ac859105f6 0x12c1468177039a)) (q (w 0x48c03580f5006e 0x9e013829f023e 0x3d201bc31113b1 0x1ac53b804b89c6) (w 0x24041674027804e 0x2d743fb869910be 0x2fc45485170a16 0x1c941888705056a))) (q (q (w 0x9a07ac3490ea6 0x29d2013c0eb155a 0x9e013806b0096 0xd244b18b470c7d) (w 0xd1c732404b8ea6 0x91c07780d280d7 0x12c2bf8349110a 0x1c94146819b0622)) (q (w 0x1dbc4218e068097 0x7ec01340d38e0a 0x33c18d80d2804f 0x3be1708a3881d7) (w 0x21a08fc4d71501 0x25c00480710506 0x5bc08581af1e02 0x1ea444f8c671522))))) (q (q (q (q (w 0x1b7453989cd0d02 0x367c2ca85490db2 0x1564750881d090e 0x1cb451d8a39135e) (w 0xb6434b82bf0f76 0x3d7c1d48d32810f 0x3c04365816f096a 0x365c31d89bb0eea)) (q (w 0xcfc1be853304ca 0x1e940c08507139a 0x9c77485950f52 0xc443b5870b05b2) (w 0x1eec76482df0296 0x34ec36c84870e5a 0x26443948d42812f 0x48e2ac8561151a))) (q (q (w 0x27342918013126d 0x165404b879d1dc2 0x1eec764848714e6 0x1aa204bc76b0e5a) (w 0x25c53a8ea1103a 0x222442f89010246 0x211c5ae87f715d2 0x21c18888a9107e)) (q (w 0x1a5c15f80270ed6 0x52c06b84d3051a 0x21e590802d05be 0x2403882831001) (w 0x42c3d681af1e02 0x2c743d4893702de 0x35746cf83d318ce 0x25e36e86d90ab2)))) (q (q (q (w 0x27341e080071cc1 0x15242ca8d330f3a 0x25c29e4177890e 0x3b245908d3b14e6) (w 0x9c0438a1f1356 0xafc3dd872d05be 0x12ea043c2d90d2e 0x20ec4478755078a)) (q (w 0x33406d884d10a6 0x3e45ab80cb0822 0x15842a989351b62 0x25240bb84930a6e) (w 0x29cc18885a1012e 0x1c2c4ac86d9129a 0x2b543948d3b1d92 0x24e44a38b2f12a2))) (q (q (w 0xb64043894f127e 0xb7c0a580270e82 0x1a5c15f87bb0e5a 0x357472f8e00810f) (w 0x1b642698a750ab2 0x1cb401389471d42 0x31da04bc0870f76 0x2ba40918d4912ba)) (q (w 0x7040e18757107e 0x18f408680d31152 0x2a4c06b83110bd6 0x2a3c5468a3b1516) (w 0x357a086c28d1292 0x1b1449a85e70346 0x18f46cc89331462 0xa342698955129a)))))))) (q (q (q (q (q (q (w 0x3e3c16c80bf021a 0x9c04382e11d92 0x1cb416f814b0622 0x25c590802d0f76) (w 0x3d2c76385e68247 0x48c11a41778f76 0xb7c0a58027021a 0x3e3c3968ec905c2)) (q (w 0x1eec16c80bf010e 0x19e404b8b21005a 0x21c04b8f8f05b2 0x188c2698946810f) (w 0x356c3d54097810e 0x15643dd872d0f52 0x24840cc824e821b 0x1eec497896d0b12))) (q (q (w 0xa3453c87090ab2 0x112c7be8f588247 0x7362ac8a1318f2 0x7340168123128d) (w 0x287c30c861f004e 0x1934086833f05b2 0x21c311809714ea 0x397c1f541238f76)) (q (w 0x17920fdc6d91aba 0x399414f8a3705e2 0x263c4a380ed0316 0xcfc32681231e02) (w 0x25c53a8559021a 0xddc16c8a1f0e52 0x3aac3dd872d0aea 0x21c30f86230c32)))) (q (q (q (w 0x4362ac81fa812f 0x1e941fe844f1881 0x3ba091c8c51c02 0x21e0438623012e) (w 0x9c53d80ad01dd 0x287c3268087150e 0x2d9a04bca8105b2 0x30b40fdc90715da)) (q (w 0x230451987050ea6 0x52c5138a2d12ca 0xb8401382df05b2 0x93e16c8a32846b) (w 0x1c44a789b1124d 0x14dc11a802c84c3 0xb645164235810e 0xb3e5818caa854f))) (q (q (w 0x3d944a742f78c6a 0x2b41a48a6712ea 0xbe60a58705004e 0x259c31a831b03f5) (w 0x52c38282f91482 0xb43a982e1004e 0x7ee11a853705be 0x24c43e28b331361)) (q (w 0xbe618b807112b6 0x217c2aa8adf133d 0x52c1468d9885f7 0xb84526863d05be) (w 0x9bc0ca88f2872b 0xbea1e2c4891262 0xed4228842d0882 0xbe41e283f907ee))))) (q (q (q (q (w 0x2ad416f814b051a 0x29344bf8317072a 0xb84311808703f6 0x25e11a802d012e) (w 0x845ea81410551 0x193418b8705051a 0x243c48387f715da 0x291c56b89791b9e)) (q (w 0xb8411a80971586 0x860168537010e 0x34442448071072d 0x6642af85551256) (w 0xe044cc82650302 0x193204bce1306fe 0x219c04b81418622 0x14dc1a48dcf121e))) (q (q (w 0x291c56b8955054e 0xb404382bf1502 0x1acc6a940218042 0x157c2aa848900e2) (w 0x32ac4c3891b144a 0x219c5768da51362 0x28cc31a890f120e 0x9c31182d9144e)) (q (w 0xb404380210a6e 0x7ee16c8a1e812f 0x5040fd80971c69 0xb6450c4097805a) (w 0x104a04bc09705c2 0x2d2c7bd83dd1632 0x2fc31e85e118c6 0x22dc1b08669056a)))) (q (q (q (w 0x1c1448588d11212 0x241c57687531836 0x1a41f141418c6a 0x10b41da83ef07f2) (w 0x156c2af855514c2 0x28fc0f78de31312 0x243c42a8623012e 0x29040438a4d0c6a)) (q (w 0x14dc01682e1004e 0x17ac0a041ef8042 0xb429b81ef0283 0x9c52080970042) (w 0x21c1708a4d1486 0xb3c6e741ef8c9a 0xaa425986c083f7 0x1c145ae8aed17c2))) (q (q (w 0x2b2458c8b12846b 0x2a8427b85171d5a 0xb3e2f5863d0d82 0x1fdc17cc8a912b5) (w 0x23346a482cf1202 0x2fc11a884d116a 0x18f41468705056a 0x7042f58729159e)) (q (w 0xc440138ac11162 0x1a9420a8ac885f7 0x7ec17d437f8d3e 0x156c54c41fb8622) (w 0xa346a184d3133e 0x2b0439482f9164a 0x193c17cc027010e 0xc443a08ab50e1e)))))) (q (q (q (q (w 0x25c0f7864d03f6 0x21c29b802d0042 0xe5606b894e83f7 0x7ec05683491e3e) (w 0x9c0f7864d0622 0x7be04b8021005a 0x25c0fdc0ad0c99 0x7bc543802714f6)) (q (w 0x3bc010802d010e 0x156c53a402183de 0x21546f18f0b131e 0x28e41a48793121e) (w 0xb8450f89470296 0x2a1c33482d905be 0x21c0138a7b1502 0x157c22a40978a6e))) (q (q (w 0x378c4918991034a 0x243c43388550b16 0x28841a486690f26 0x2a4c54c8949151a) (w 0x1cc445f85371476 0xb6416f874f0296 0x1f1c04b862305c2 0x21c01380210e1a)) (q (w 0x296c32a83c08043 0x1c0348d671ad6 0x114402683e30b0e 0x1d3c37086e3030a) (w 0x187c013870d11ae 0x1d4c5f740978fa2 0x28cc17c895a830b 0xc0425f818503df)))) (q (w 0x396c10482ff04ca 0x25c016863b0b7a 0x1b846f782df0296 0x296c008874f0dce) (w 0x1a450e80590c3e 0x21c3e882d906e6 0x1660108697057e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6287839156975481946875309909540885),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,628950012817067022547109953668),(16,9187559536327950409800),(17,124522052807082149096259589),(18,596749970605233053198351302801),(19,2040039),(21,62871780459304331032797317),(22,138555177050236),(24,23928558387878532827359213299402252312),(25,70124191552762044386263176),(26,108505778314892924187762710),(27,38388006967725399397015572),(30,1324087980348203017),(31,886400735277397600360252645383),(32,4685909879624235917343),(34,108203214755541699262603271),(37,2576175535504918568270860653076505),(38,42540184500305487750577539494706733216),(40,113260906021007),(41,8486484176836352336015),(43,53337808919304938368753045164637028372),(44,22747340244502134957091461980822688692094955487264),(47,14647043593583743614985),(49,67103315957858958371430554),(53,309520675531348156986387849238),(59,106115086876726),(61,262466260059102798556430442500),(62,1085494519158710445),(66,130302598054029),(67,1148554809278013512),(68,5152358504997523792227912499404993),(70,61964864567030738534408327),(71,77380661308245835431665824),(72,9408960997607634886801),(75,76473745654665222878208169),(80,53199193144132843315757192),(81,70126220915305778919956615),(83,963857185367072791),(86,38388006967746290789048373),(87,131954818023521),(90,7342691439533838475398),(93,77078208492404496590708893),(94,1966243),(95,1491011),(96,131951194325124),(99,1013429776953188487),(100,262463237744553761984097722374),(101,11437373174605322559519),(104,11275567125),(105,37783433354932895636430868),(112,819742003734659205),(113,12080873621),(114,287221736446443472858439221268),(115,1071984270166769830),(117,37783433354930146722947097),(119,1121506269720019008),(122,2576175536713807476382943899197465),(125,8560212598638916214929),(128,68010010372119423368839315),(132,4706076166052303528145285402607748),(134,633902378212016725990982738120),(135,1753256),(142,2150128559605231334346751075393563),(143,1080973869248602137),(145,42540468503563585849316579985233526940),(147,56826413324834500674486412),(149,1153060607929073883),(150,13422764056),(151,123159664312345),(152,2576165636215955190222519139557405),(153,9445872497405053116589),(154,9445881507353287975057),(156,77380107905922524633079953),(157,257522057164172478927826354196),(159,708130115659372115451963482134),(160,2576175538829649066693219569819701),(161,14093884491596093177907),(164,1153060607929049303),(165,1474612),(166,1139537164662710374),(168,1085494519158989007),(169,633901168695811224612172914893),(171,633902377437149883856206700735),(180,8560320688878599348357),(181,139104865665144),(182,15975452360723302440985),(184,343046002641769123741221696039842111463449),(185,1108007568553951367),(187,77078208559968936361459869),(188,549710363109187388973622886534),(189,42374132432687432042684275709155991709),(191,5152281744856110891827563379024007),(194,38388006945207401125904416),(200,1121528811319328840),(203,85768417058849),(208,9445881514500583710918),(216,1842008535035191302),(217,9335137996365679403184),(218,1135044011738538108),(219,13872496543863466238055),(221,8560329705974398378119),(222,76473634987712128990503090),(226,1315079681447600132),(227,1315106070263595045),(228,1315106069726666756),(230,5192928284428276736202994550825119),(234,5829873724570430832665),(236,7708078258235046549356053585633300),(237,1026919682631049348),(241,32038674285319895036256262),(242,314474553411841525468658655257),(245,109964048203801),(246,16980295704),(247,345768261577136621476840216591845384749109),(248,1080963426908545158),(249,68010121084113462272213138),(250,1035927981128999046),(251,1035927981531652230),(252,37783101282021518969380881),(253,616545221366034101787362336823),(255,73753182904656193364828329),(258,1693419988264484965),(262,19647332235247982129446937),(265,131954818023449),(266,314474553079777614144354091056),(269,7221260810945623479514783197593604),(270,16980295801),(271,14093884494345342033979),(272,102266259734690),(276,42208120872938807694998955266707480722),(278,111225344864159680141066285),(279,77380144830929270763659426),(280,123157516566553),(282,1032479775680835256239453020210),(283,16644636792),(284,138554371768461),(285,70125999540869394259697826),(286,8560226111637157126277),(287,17047289982),(288,172884214037719771400932070998304895778876),(290,8620969961438410985317472563249199),(292,93098061459255695694307332),(293,9187577559522687508681),(294,131954348261448),(295,1144051205892194358),(296,7933050311282644934790),(299,105014636109975),(300,1135012670489198653),(302,927846537203146886),(304,6490940586341363862776882068463676),(309,11806479192864682352657),(315,76473450452716846520475810),(316,123615100138413450204356614),(319,77380144830927622167339181),(322,115460643593078191449555006),(324,1638521),(328,419247152002633912475140212974032112369668),(334,1878069770399211546),(335,138555176222816),(338,1387141674136010772),(339,1121528259952902198),(342,136905774579798),(344,8892375591354986168456),(347,1396149973036613654),(351,136902150586440),(352,38388006945207401125765145),(353,4612172452821238980628),(354,9445746393866841890961),(357,9445872508951536099516),(359,2329668625111143496595337990300300814104361132691516932140),(362,1581239),(372,11437512783995016241174),(374,8338387735762541395992),(375,130870721258093759498174490),(378,4686035980413466705949),(379,38388006967746293205286972),(381,5152348571552863919901035574255669),(382,1148554810553671881),(389,14020088509750529450013),(398,14020088508101261893661),(399,307041168527758110209454997532),(400,631423777459952433327421112520),(402,140204712927451),(404,139101174472756),(405,1711436585126035507),(406,9408961001457536655543),(407,851279847053607069),(408,77380587593326032837787810),(410,1139514621251829917),(411,113647882516824965675647000),(413,348491517859473674017431342529031705968796),(414,172884213875438210139559112320511715639361),(418,117571946960034927953240108),(421,1441187618040832017),(424,1720444884026351671),(429,633902378470199077181333184674),(430,33854018585804027250196524),(431,1148557008100139191),(432,3416421),(433,9408965514402811355295),(435,633902378211998707190869541023),(436,1148522920622260386),(438,9408965512752537133215),(440,1000352269977598010409483690016),(442,1035950524204638342),(444,108505778346419773397311553),(447,500914421643819640010615308132436888911916),(449,314474553190286939051522261021),(455,72543851180095351255351428),(458,126450682732565),(459,62871706577752443885592712),(460,1148541614467727558),(461,1010274529158647972564272996414),(462,38387195225417763256680495),(463,13208949690512576405571),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(470,8194407950801318875095517702299680),(473,11953940561512800755716),(477,117660629598233),(478,112163609419908),(479,125357748953220),(480,125358017388676),(483,77078208564472535988822173),(484,12027664488512367419398),(487,8560226112736668483719),(491,900825484429361177),(492,999917328669073543),(493,9335097462319832735945),(496,1035941177416278150),(497,1035945575865442438),(501,74357977846845786440712392),(509,15053020595190753755202),(511,923326993851793540),(513,8302025743298712567953),(514,932334193106534532),(516,8265123243004034752537),(517,986377388634980484),(518,420631545698780244816438441696837488877621),(519,119860593524899),(523,314473646274561299195126587417),(524,14020088513050675093573),(528,77078356138427324688670882),(530,140204444623077),(531,623997043734132916113422647446),(534,131956026753228),(538,9445746396616157946057),(540,279807698323392388059113979921),(542,100059182440469),(544,229256563433501),(548,124826276857169123924820030),(549,1153061706769506511),(556,131402243891334),(557,71939277553794800009076881),(563,314470925933374897526504087590),(565,2292184663456931848695686485114912),(566,111225344864159680946511889),(568,9187577559522687508649),(570,17046683745),(571,62569327548896197049720968),(581,16980295843),(582,1139530566855147724),(586,1108009218089869447),(591,8302025743298309906577),(595,8301940153461960220805),(604,9076811512392852299977),(607,14362869824),(610,122060220711062),(613,1148536115969646727),(618,126035128889807458127282244),(627,37783285587324972227100694),(628,8302034753246343700625),(629,657599221734514761),(632,1040449725517078678),(633,7932955736241568268447),(634,1153045214363517088),(635,208915598770267),(638,13134568226422474448969),(639,37480722248663321169739820),(641,2576153250165031468994611160416276),(649,76472860120873842840051777),(650,74357498236005668173193351),(662,287221736446438968159098896404),(663,1387144423317872665),(664,138553499295900),(666,13423149143),(668,119688342092277903713206338),(670,117659958427673),(672,106389051208812818512216095),(674,2576128491667288936085707345477676),(677,15089945617330784911409),(686,1148557008704381135),(696,1135039063399170237),(701,8523395679379462021252),(705,4686036011203080978492),(708,633893310382790776248054456392),(709,96718751551107551914565649),(722,15436906723),(726,911158025127196121707256872997),(729,14020088509751603486811),(731,107598678058756989990314020),(737,1062977070777794724),(740,3568538478916780642102079643193135147400708102),(743,77077323003648562936660102),(744,122060220711091),(745,487325227694881569500936433706974923522151),(746,108203546823956623799140390),(748,139652339056665),(749,8302025743298779676831),(750,8302034753246612136081),(752,13208440776058035019846),(755,1080987620459790493),(765,1008926177124515936),(766,8781695141207789461705),(767,136904230830134),(788,8892371100951109099721),(791,292173496529775496914872295446),(793,2150158270771006118243477641109550),(794,14093884498193834369118),(795,4686036011203080994878),(796,11806425149670295044141),(800,32040297616812779986280454),(805,2271899778577775274351287710793772),(806,16711491636),(811,1013431426018943109),(812,77380144830927622167199917),(814,16644636697),(815,886458763716739102561779728391),(816,886439425257561279649062641747),(817,123617277219031559224901678),(818,1135037413527748780),(822,108203030288100962167349295),(825,314474552710676099483480530992),(827,38387674912839417496821815),(828,14362787894),(833,77380144848956864553672879),(835,139102583783488),(836,314470925970277392872976605222),(837,16980295848),(838,1144046262788341966),(839,1144046262788341934),(840,1080995317645164718),(841,4685968436315331944470),(842,1144045712428351662),(851,59487313999912299240833095701996822626),(854,9445746393866841956512),(855,9335137992517187403981),(859,77380144857966262831538351),(864,1711436585126035516),(871,1148550411634614491),(879,9224385467181551575197),(882,109962437894213),(922,1080990362527146008),(924,633902378027459205012183679138),(926,633901471333153050184327495877),(930,1441256894924070972),(931,933444573054567718107344601165),(932,14905541226988472623148),(933,5192893615759504418732463918923800),(934,2576165636820861038088427181686846),(941,7379355228705555161113),(943,72543150154257864512987270),(946,963856087936049173),(947,14020088509750731038780),(948,12581242467601325924372),(953,14093884491595690663998),(955,631425893781221133864861925538),(956,631425893670446080635820359842),(962,1153060608667254972),(964,1387141674538803225),(969,1720444884026638398),(970,38387453479834795660148768),(971,38388006882151508784439321),(972,9445872500154502996125),(974,8560316192426267582662),(976,14020097521898996146268),(981,1153061708313116862),(987,108206203191135883687157858),(994,11363757328498918924313),(998,76775645059170552631640265),(1001,1121513963281711128),(1007,11437553313091718209561),(1008,1787965337157812228),(1009,9187541525778134745284),(1010,1751958533056086060),(1011,1823994134176776196),(1012,3318039),(1013,73753035317191153861034117),(1014,299616552525263421529078882321),(1015,1769972931565568044),(1016,126035128903311657187844116),(1018,3514653),(1019,3547445),(1020,124826092412252981700476978),(1021,3318025),(1022,77380144799410672321093833),(1023,3481873),(1025,38385793097219529056239648),(1028,3449113),(1029,3514649),(1030,3547417),(1032,4612235524106072006685),(1033,3318043),(1034,111225344864159682556985361),(1035,2031784),(1036,262470492037476332793191841836),(1037,122060220588179),(1038,1121528813736173783),(1039,3547423),(1041,3252517),(1042,138003139313814),(1044,876598),(1045,3252519),(1046,9445746393866707673247),(1047,136902150684724),(1048,2515281263158786803703400460992540),(1049,1783483730447679532),(1050,14942340130748496445506),(1051,1819512527466643500),(1052,1842030525603495980),(1053,126035018231857714196570165),(1056,15790975927630359339028),(1057,3121461),(1060,1117012568181407864),(1061,2924855),(1063,12214804534),(1066,3547447),(1067,127243944051482240049889330),(1068,515042602433362833698198765704),(1069,1148557008301646014),(1074,4564091872093458728512109260570781),(1075,3547457),(1076,140202431144086),(1078,3318085),(1079,3252551),(1081,111225344864161882050388047),(1082,3318087),(1083,130568490055422470280331314),(1084,14610298737421724516418),(1085,314474553374993101358751350876),(1086,3318109),(1087,92368775725188),(1089,1080982120351064196),(1090,292173496603584993957834391574),(1091,3449173),(1092,3514709),(1093,16711606324),(1094,15034138720),(1096,8302025738900263403679),(1097,900800198816596040),(1098,114852565098911131977130029),(1099,864771401797632064),(1101,1134987379439861884),(1102,2576175538829833561149505236582446),(1104,933445177517486532621052477519),(1105,1143994578694602878),(1108,1387141674270367769),(1109,3449189),(1111,7707625167042290613445144036737044),(1112,37783101291044111051563044),(1113,3383655),(1116,3481959),(1118,328066765209693651387457608235826188615712),(1119,2072663),(1121,11843381719552337100862),(1122,77380661402831324217852123),(1123,963850593599782998),(1124,11806488233050628382752),(1127,7748648029807043737515856499236886),(1128,3481969),(1129,819735405523927094),(1131,1139547611097530583),(1132,206716307161192),(1133,80273342496792),(1134,1008886589873487968),(1135,32039153918684608174850087),(1136,136349240836228),(1137,299617157098853693286259228704),(1140,314474553374993101358751350844),(1141,314473344264642967556124311583),(1144,16912449623),(1145,4611978781543446609949),(1147,93696104744499372399837215),(1148,1144014372185055295),(1151,139102583488540),(1153,314470926191642825358326612016),(1154,14020088513050473963580),(1158,14130642861308592652320),(1161,5756032705080064180249),(1162,4706026644217794445646830953971857),(1164,8043748803320638677191),(1166,93696104730988573517668377),(1167,67132261031769992436841700808414363654),(1172,1108003719927357575),(1175,35061247124807245331931161),(1179,68010231742054406217244806),(1182,2352920464969080453205648971374612),(1186,12544781373949824614420),(1193,7748766872050815147554488925601854),(1199,1335417),(1201,14093884496544365289527),(1205,11806479219254303629329),(1214,633893310309017318998435569688),(1216,2576153250165031459983562138394644),(1218,9076811512392852275335),(1221,77078356138419626764943519),(1222,4237311749177358841163997548140120247428825132),(1227,1108020213407473814),(1232,1148550411231920335),(1235,285857938298936282707408083334315654616395251412582444),(1238,9408965514402811355326),(1240,11806425149670160539665),(1241,8781695141207319584934),(1242,7748766872050815147554488925798470),(1244,1638568),(1245,1135037413527888044),(1246,9335178524913699397813),(1248,15053034108739421585474),(1249,1116972980930379801),(1250,4464580473187998277652),(1251,398652358359927065826350743574),(1252,756683909819277361),(1254,633898146455049163783311794345),(1255,8560302679977648242821),(1257,86441664383096057816621070),(1258,9445746390018416697501),(1259,5192920853160968408155732638793927),(1260,314474553079606474609265123348),(1261,131955757547545),(1265,314473344264642967556929617951),(1272,108203399286036679835312166),(1277,16711688244),(1279,8781690632659889864870),(1280,1117003217701371920),(1281,77380661402831324217827543),(1282,10469974044),(1283,9445881518900643741918),(1284,314474553374993096960435986461),(1285,14362288152),(1287,124826276857169123925016614),(1288,1085494517279514710),(1289,77078356133924276428005582),(1290,11363685274753373151252),(1291,940927521831035346569444827156),(1293,2576128490155799620174094440693791),(1294,8892344063958369771656),(1301,1787965339506745350),(1314,13577312602189103489072),(1320,139103255052384),(1322,27916992846672442590442998824115052564),(1324,2454463750954141672437497559515153),(1325,8892375602350102446216),(1327,299616552193046385068060434461),(1328,8302016732800520552512),(1329,1080990369707925609),(1333,1116972980930379896),(1335,9445818456959444811983),(1337,77078319244940828349309135),(1343,9335178533710127866013),(1346,109963377033241),(1355,1044945627757191249),(1360,14020088509751603241019),(1369,1139547610023682263),(1372,11363649248705133256724),(1378,8892371098751414640836),(1380,279808000370424893023302664236),(1382,9335137994716411928752),(1384,11400659863432441069628),(1392,77379554427031419408850968),(1393,14093884498194169839678),(1394,21104029974474172029498585183758254101),(1395,1148557009375387855),(1396,3383607),(1397,2547993),(1398,3416445),(1399,7564052382712138514580),(1400,14093884498193834369086),(1401,1153061708313116883),(1402,589388667587609923115991503005209543770133),(1403,42041724001884632882673640584720548002),(1404,945879886451055134942964211737),(1405,11437512784544503603222),(1407,1148539965200285846),(1408,3383679),(1410,1013428127551529110),(1411,10330469431197724491784),(1412,2535603292889062664220725840937040),(1414,1144045712428294318),(1416,77380587570808036982833302),(1417,108203214782563847118823494),(1419,9150310206077084893214),(1421,2150173131189928875084353894891550),(1422,9445818456959444811977),(1424,140204713124072),(1427,3416405),(1429,73753182891143743537709225),(1430,4295409688),(1431,8053587992),(1435,14093884498194169970782),(1436,307042076661112988414421516332),(1437,12147228696),(1438,14093884498194169970750),(1439,9445881522748867313852),(1440,999917328266420359),(1442,9408852905719019782279),(1443,3137857),(1444,2629943),(1447,7933005284632488460420),(1450,74357129229031411410845828),(1451,287228385649131817761157406740),(1452,1153060607526084765),(1453,1044947826982305928),(1454,3416373),(1455,9445872508950931939516),(1456,9445872508949925167261),(1457,114852565098911132782436397),(1458,1080989263015518232),(1459,14020088513050674954269),(1460,1724914395571945504),(1461,1391648023012311072),(1463,3449209),(1464,14093884494344268242975),(1466,633901772974235567993786794144),(1468,626467786025548770678129852580),(1470,14610384314611744227394),(1471,123158724870169),(1475,314474553079777614144353992736),(1477,11400619296397084499990),(1478,292173496603584993958035767328),(1480,11400650854583918886972),(1481,309521886338902304169849552916),(1482,136902620020790),(1483,11843332145867213127700),(1484,14362091606),(1485,14094708658021262041135),(1488,13422567448),(1489,77077913330993465621053602),(1490,8302034746649542385821),(1492,13423149153),(1494,314474553190408538990710325280),(1495,74357940935341591244529842),(1496,16710549528),(1497,86867928686625),(1499,11806488200064138469401),(1500,633902378470275654318923940002),(1503,623995533130310267332200071364),(1504,1139514621721690274),(1506,11363716799950899028004),(1508,1139531116677685405),(1510,11437512784544503603238),(1511,11437553318590417379366),(1514,14020097521899197399100),(1515,9408979023553701355727),(1516,1153058410315186405),(1518,136903560536150),(1519,8855464076159572877366),(1521,287221736446443471758726266900),(1522,633901471333153050184327495884),(1523,139651399532569),(1524,1400652473152479257),(1526,309521886338974364513270726688),(1527,37783433354935644281241632),(1528,11437553318590417379350),(1529,9408663734191356371094),(1530,12080873493),(1532,3137895),(1533,8855464086055177527368),(1536,314473646274736963220564008998),(1538,37783212016539602115731488),(1539,1387137825643986969),(1540,11437553318590417354790),(1542,76473450466227645402628272),(1543,1720444882952634419),(1544,1099005867796832419),(1545,1035953266741813272),(1546,1067476821644779680),(1547,37781330218939061262123040),(1548,14020088513050473963612),(1549,14020088513050473570349),(1550,14093884496544566927422),(1551,1441240395807178812),(1554,19647332212727234408218646),(1556,123151745474633),(1557,62870599741582824055120008),(1558,14093884496544566927454),(1560,3121509),(1561,13171538285660035973180),(1562,1040455223410835663),(1563,1108009218089869510),(1564,1108003719121903763),(1565,118210789040275),(1566,9150553435095270719608),(1570,314470321470415540720478142508),(1573,9445872500153832251552),(1575,9445818456958974943392),(1577,9445746396066401747101),(1579,93996011761017758568054792),(1580,2535581006341135292622127065735221),(1581,73753035317191151377784965),(1582,9150490364358582894712),(1583,77380144857962415681773744),(1584,1148541614467629206),(1585,314473646274736963223181254703),(1587,1148541614467727510),(1588,500946821961624773695481621470613831303213),(1590,123314603042287727034376258),(1591,11474167580812160262173),(1594,633902378211998707192077582498),(1595,767600205018338591858888204310),(1596,1148557009174143191),(1598,968373436358566035),(1599,7564052382712339865754),(1601,11437512784544503373843),(1602,9445881522747390746814),(1603,1080994217999442092),(1605,77380661434362020106969276),(1606,1148536116574019785),(1607,59487983381331663684235822655876169829),(1609,8302016732800721682577),(1610,1144034165945630846),(1611,8486484173537817460935),(1613,11806479192865823432736),(1614,136902083084340),(1615,139102583701558),(1616,1032478869355459468290238750770),(1617,93696104730988573316341785),(1618,115758115495227372037423126),(1619,107599010140684363347304516),(1620,8744801651410163278022),(1621,14020097521898996146236),(1622,14020088509750529458235),(1623,9150553421901131186296),(1624,14093884496544902029359),(1625,14020088513050675208252),(1626,1040453574143393993),(1628,9408979020803647135934),(1629,77380661420849020255322271),(1630,107598678076773038438522948),(1631,314472437607126708736328433696),(1633,14093884495993535733819),(1634,1071983720276877513),(1635,8302016732800855900305),(1636,292173496529775496914805170198),(1638,122060220710935),(1640,118207567093831),(1641,1108007568553697430),(1642,14093884494345342009403),(1644,8523395679379461947524),(1645,8043748802220925706402),(1647,9408947493957323702462),(1648,74961592138865116760277112),(1649,881448370989392170525762625604),(1650,15237582613718174720022),(1653,107603142224867673034735684),(1654,8560329699926614810760),(1656,314474553190408538990576066592),(1658,2941239),(1659,13245293703768039637030),(1661,122408425186410819356295234),(1662,14130737419306097909779),(1663,11806488200064608370720),(1664,114852565098911131373150237),(1666,314474553079777614143414337567),(1667,11474018942780788867080),(1668,1022576255735541137062188507191),(1669,869283245211238424),(1671,14905446628856175190060),(1672,1080983771162443888),(1675,1044947826981871749),(1677,8560221605838304977032),(1678,8560316181430479683716),(1679,609136625549358428175966994566),(1681,1044949476249747589),(1682,8560316185279173566662),(1683,15237582626915334209587),(1684,1080995317645164735),(1685,122060220211335),(1686,1040455223410417811),(1688,999917328266616967),(1689,72241878047169870420320452),(1690,68916446482413364322566276),(1691,37783470270965980770877486),(1692,77380661420849022000029855),(1693,1148554810553671912),(1696,1387144422915194909),(1697,93696104744499372198453273),(1698,59489565169092874325779411905010057288),(1699,1040455223679312073),(1700,11437445232199360462895),(1701,111225344864158031679070225),(1702,3456759802610970293228846808983953707041439748),(1703,108203214755541699263078479),(1706,11437274089914821238809),(1708,14020088513050138124341),(1710,134705074331846),(1711,9445746389468392456351),(1712,549707643026093256057979797638),(1713,93998336402091954316025894),(1716,16644374601),(1717,9445872513900143747292),(1718,13423149177),(1720,15827828883382608625684),(1721,1080989266169765993),(1722,16644374625),(1723,68916446482413364322640007),(1724,14093884491596093440062),(1725,115457101755155197662339103),(1726,1080990365681393769),(1728,9003096605238333579428),(1730,815243902068105350),(1731,1376353),(1736,16644374553),(1737,1376377),(1738,14362673177),(1739,77380144848956865694474416),(1741,13423149081),(1742,107598678099293235598630948),(1743,9445818456959444656288),(1745,63144577356414825140697486813760495636),(1746,11806488200064943775769),(1748,108207678930658481849253958),(1749,11806208971389683367967),(1751,15033761817),(1752,119860593524760),(1753,9371959419221405409406),(1754,1035947774888738918),(1755,9445881516150320652447),(1757,15385147558008279416877),(1758,131957436235919),(1761,9408884439714182586569),(1762,38388006967746293205090369),(1763,8302025743298712903840),(1764,8781695141208057897161),(1765,9445881516150522241214),(1766,1135012671898681519),(1767,14093884498192558989367),(1768,114852638899398225093468189),(1769,11363716799950764785693),(1770,2474746160557239841457292339200020),(1773,32702415028987521927355516848328005818250493804588),(1776,16643792920),(1777,11437553313092724842521),(1779,2535600817613557656686692804059165),(1781,11806353092075787255839),(1782,1153058410180968663),(1783,9187577559523157352663),(1784,11363757335096324431897),(1785,1044945619904946245),(1786,9335137996365948010660),(1787,11806208975238779346969),(1789,9408960997608909955229),(1790,299617157098853691636656283670),(1791,1153045214430625887),(1792,633902378359595187678180262094),(1793,633902378359608698477062373582),(1794,9187564039926100779041),(1795,11363757332347545362452),(1797,1013428127148531847),(1799,8302034745000006516893),(1802,9445881507354093740240),(1804,8523332621290513662121),(1805,8117288054694580748349),(1807,1153060608063275196),(1808,14094316844858177626215),(1809,1139535514053419196),(1811,314470925933374897526839713823),(1812,4259615217133407037068699517697311712884391967),(1813,8744801638765309755528),(1814,5111771407403501709985382783303876),(1816,136903559659574),(1817,9335178538108174434461),(1818,136900539498520),(1819,11806488200064943783967),(1820,1747451633954234372),(1821,309519165997544756919495245870),(1823,567611759564566626206602904013685966127110),(1824,119860593524904),(1825,633902378470167539337812926622),(1826,8117414157133615939717),(1827,314471831225602389870454898708),(1830,98966649946133),(1831,14020088505352482988085),(1832,14905446628856040955950),(1834,131953475846165),(1835,77380144848953015792959657),(1837,596747854320938922644857962632),(1838,1013398437381013534),(1841,11437661439067005837365),(1842,309520675531379683284700364822),(1843,815233455163146264),(1844,77380144857960215047700649),(1845,11363649248705133297709),(1847,115457101795695841719599151),(1848,9445872508950931792053),(1849,945882908765622199109221318703),(1850,111225861386506744799698991),(1851,51177428023221085793878941840464576518),(1852,14905446628856040898589),(1853,628947897750361596845895303334),(1854,136349911810069),(1855,76171182104311845520310405),(1856,5111761501465224958596606862622853),(1857,123155772080149),(1859,74357830281905344559308966),(1860,9150598491985956544632),(1864,702597280091775000),(1865,8560316184729215893636),(1866,3023169),(1868,1335393),(1869,115457101795695838296924199),(1870,16643981399),(1871,815231805896556657),(1872,1148554810553598177),(1873,9445872500154972758173),(1874,1085493418036633764),(1875,80273342496889),(1876,74961702832839809687953528),(1878,309517049787010571166598676524),(1879,77380144848956864352297136),(1881,5192893615759873448193380253745328),(1882,85770296336408),(1883,11806425167262682431505),(1885,837766848812695697),(1886,314470018906806646047871598609),(1887,9335169517714511872120),(1888,77078356151935922735431837),(1889,115457101755155197461012511),(1892,1153058410315161801),(1893,851279296895164548),(1894,8560320698774204096645),(1896,8560329707621518287023),(1897,981897982156275784),(1899,8264843959344669401113),(1901,1835095),(1902,13577871053491706396720),(1903,9371765731442414837814),(1904,1013431426018992285),(1905,1387144423049437213),(1907,9335083938325132976273),(1908,9187564039927510933664),(1909,1376343),(1910,9187577554574884798590),(1911,9187509983536231809157),(1912,11363716799951167463444),(1913,8560302670631463428232),(1914,314471832996512338944708681748),(1915,633901772974222057194904616984),(1916,16711688216),(1917,8301899612812734611484),(1918,981897982156251268),(1919,93696104744499372399779865),(1920,864796144030818462),(1922,9445818456959444811981),(1923,4686036011203685048382),(1924,1080990367829262441),(1926,1085487370991116421),(1927,77380661420849020725026967),(1930,14130768977492395434037),(1932,8302034744997187920017),(1935,2576175538828136249009048058765332),(1936,4612235516959112183837),(1937,4686036011203483729982),(1938,136352864600089),(1939,14362935382),(1940,8302034753246612160657),(1942,1035942826683719814),(1943,14362288214),(1944,67707889606689054371397764),(1945,9445746393866908999839),(1947,631423776906279862148512399492),(1948,114852565098911132782657613),(1952,80273342496881),(1956,8855450585157538005193),(1959,9371959419221404950654),(1960,1108005919286091926),(1961,14020088508101865996339),(1962,9371914350785645805694),(1964,131406069620886),(1967,1108009218089869462),(1968,9187564039927511089359),(1969,1139547611097391305),(1973,1393957207461347229370157313526685973935792150),(1976,314474553190408538990575878175),(1977,11843381704155617222678),(1978,314474553190408538988696821789),(1980,21104030014093996422269793254708199468),(1981,107598678099293235598630980),(1983,1139547611097391273),(1985,7932964741790884421783),(1991,77078208559972786263220425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140402c81ff0d75 0x121c1e080130aaa 0x1c3e8874f0dc6 0x8430f806914b6) (w 0x1aec12a8b0c80b3 0x1641da842b0e7a 0x9c0348a5b143a 0x25c24387d10c3e)) (q (w 0x7ba02cc0870042 0xb7c0a5831105b2 0x21c0108097005a 0x1d4c78a878c83ff) (w 0xb7c0a5853703fe 0x1d3c38c8097005a 0x12fc010861f0fa2 0x39a46cb86670c76))) (q (q (w 0x1641ba8a1d0406 0x37bc34b82bf004e 0x166010861f0fa2 0x349450e820318bd) (w 0x121c1fe845108ae 0x348c4e68efc83ff 0x1342ce84f507de 0x9c6f780590302)) (q (w 0x187c3e881ff090e 0x336c02640598042 0x13d44e6879d081e 0x1360ff84870b3a) (w 0x95410786651b2d 0x121c6928be5161a 0x2fb41a48ede85f3 0xb6418881ef0ea6)))) (q (q (q (w 0x21c04b802d0e0a 0x1340c082df0296 0x187c3e880590e1e 0x378a0f7c0270042) (w 0x250477d80d718ae 0x4f40f78a19149a 0x3ec02d855b035e 0x18ec2158e5b1a66)) (q (w 0x85c10c8d9703b6 0x2c3412a825b041e 0x60416f814b05b2 0x1c3c17c823d009a) (w 0x1a5c15f809700b2 0x187c01380870fa2 0x296a026c021090e 0x121c35c873d0406))) (q (q (w 0x9540268eb281f7 0x16438780fb0d2a 0x1f4430f802703fe 0x21c0108097090e) (w 0x5c43cb898e809b 0x134c53a855b11ae 0xb6416f8a1f0296 0x21c543861f0a6e)) (q (w 0x1a5c15f8a39128e 0x1d22010c04d0042 0x367434f88750446 0x22ac4688d4515e2) (w 0x23ec47e8d4f1602 0x1c843d08b0911ea 0x18f433483790b42 0x2df2026c7530bd6))))) (q (q (q (q (w 0xcf421f8d4510de 0x19a42f5804d0a2e 0x2a0401683791b8a 0x1f543e887c71472) (w 0x1c8453e8a4f0aea 0x9c53d85a10e0e 0xbdc21f8b1a80b3 0xc440f2850b0a2e)) (q (w 0x1d4c5fd804d1b8a 0x1c1c2d38a7d149e 0x2d242c540979502 0x16244c789211a86) (w 0xa34497896d1d46 0xa7c16c8a1f0692 0x1c840108575012e 0x29d4383802714f6))) (q (q (w 0x21c54380590c9a 0x25e26980ef1502 0xfac1fe847913ad 0x187c23888d71aba) (w 0x29d43988059012e 0x2a1c010802709a6 0x1664a385a7010e 0x2a043e380ad0059)) (q (w 0x29d4398881d0e9e 0xb84269814b1472 0xb6450f894705be 0x16453c870f0c32) (w 0x21c543802714f6 0x1d3c39881ec80b3 0x253a04bc70d0f8e 0xb471a802703f6)))) (q (q (q (w 0x2cbc02c8623012e 0xc445d640ef8e82 0x141c04b802d0e06 0x38d42ca814b0692) (w 0x3ba424382df0302 0x3bc4a089550fa2 0x16431182e10042 0x16842f58c58812f)) (q (w 0x21c04b895a81df 0x22a207dc4d3012f 0x52c016831116d6 0x3ec54c82df1566) (w 0x36cc498819904de 0x296c1fc8ad70912 0xb8452680970c46 0x30da07dc08700b2))) (q (q (w 0x267a0b8cdb307ce 0x5a45748f551a86 0xbec4548ab5107e 0x2acc7af802d0622) (w 0x1ca41708a4d0c46 0xa3439880271582 0x76e56b82df0296 0x16543e382fb0059)) (q (w 0x32541da8429156a 0xb845268ad703b6 0x1cc40b882df0296 0x2c744e682f883b7) (w 0x1f447b1881d03cb 0x5c41fb83cb03b6 0x176431180270e62 0x21c02c80970042)))))) (q (q (q (q (q (w 0x2bac6a140fb81f6 0x35c146899f0232 0x131c0a580e91eaa 0x1ca439882df0936) (w 0x842ec80271582 0x1bc03488a300b6 0x3ec03889310332 0x1641708a4d012e)) (q (w 0x3d4c11a40fb810e 0x93a0b8c63d15da 0xfe207dc08701f6 0x6942448597128a) (w 0x1c2c1308995124e 0x3dec6f9869c83b7 0x76c3348dc50bd6 0xb0c3b488fb1156))) (q (q (w 0x35c31e89051362 0x369446687530e16 0xa9a0edc31110be 0x7be18880d701a6) (w 0xe041a482d917bd 0xac74941fb8e1e 0x12240388d1107f2 0x25e44958e0f0dbe)) (q (w 0x7ec0c081930332 0x1b643a9899903de 0x217c6d2870f0dba 0x9c31181db0622) (w 0x9c3e881e48057 0x5b445d41e58c46 0xf0c08385cd1332 0x134c54984c3098e)))) (q (q (q (w 0x2aec2858517188a 0x16a436386d114ca 0x32ac5ea876f145a 0xa943c482a91572) (w 0xac5ae8aed1152 0x1d4c38580d7004e 0xae36e86d70622 0xd3c6d28b4715e1)) (q (w 0x2b416c8a2482db 0x7940158aab155e 0xae01680270e1e 0x2aac55780ad1449) (w 0x126c07f84c683df 0x134c510873103f7 0x5a41fb817f0182 0x122403881a51856))) (q (q (w 0x26a0b4c2e10c46 0x10ec22381c9003a 0xa943b383fb1046 0x1ffc41c8833166e) (w 0xd345808b5d15da 0x218c32286430686 0x61410a885d10be 0x246c0cc826f1362)) (q (w 0x5b4514898702d2 0x35c39080ad0cd2 0x7bc05f83110e16 0x2764513401d804e) (w 0xc4406b8027003a 0x381c07a8b90803b 0x35c00e8ac3145a 0x7618887530e16))))) (q (q (q (q (w 0x2ba407ace63098d 0x2a4c41f84910e62 0xa342698e071baa 0x2aec51687210b42) (w 0x1d4c38580d7004e 0x25c07d801d0622 0x5a6043802100b2 0x5a44828aed03b5)) (q (w 0x840438027003a 0x1d4c04b80590c46 0x14f200ec31101f6 0x1f446f7840d1152) (w 0xc4401582d9003a 0x188c0108087005a 0x1c2c04b80fb00b2 0x29c18089c6803b))) (q (q (w 0x14ac7518e330b32 0xd24146892f11fe 0x1b8438c8731193e 0x1c343e382d90e9e) (w 0x1643118021003a 0x76385809701f6 0x1c343e38ded0d0d 0x22443af8d608057)) (q (w 0x3a4705849f1c1e 0x2bec4b389891df6 0x241c42a84411bc6 0x291c3908af1121e) (w 0x94c0198154814f 0x5f404a80511b9a 0x18f451f40338ebe 0x38c4b38e7f01d6)))) (q (q (q (w 0xfb407f80c10066 0x11f45308c371ebe 0x291c15085971122 0x1f12019c49f1c16) (w 0x1c2c28d831b1722 0x3bec1ab80a680a3 0x1d4c14680510b26 0x21544878af0812b)) (q (w 0x2bea075cde306ae 0x179c42a8b0501d2 0x1c8457880a7121e 0xa340288967148e) (w 0x348c06040a78ea6 0x179c25c83cb0936 0x29c19f80330b1e 0x1cc43a780951c16))) (q (q (w 0x1d4c146805112ce 0xb6450c80eb1312 0x188c015802d148e 0xeec17080271482) (w 0xa8c650403385c2 0x5c46ce8f7b0f42 0x2c4c45a836115da 0x134c51d8d5d0786)) (q (w 0x28fc2d0863d0bd6 0x291c33480330e1e 0x9c52087210e16 0xb84015802d0ea6) (w 0x20741dd40338c46 0x74015803303ca 0xb843118021010e 0x193407d809700b2))))))) (q (q (q (q (q (q (w 0x861a48e64803b 0xae38687c70e9d 0x2f8a019c1931225 0xf3a043c28d0692) (w 0x2f3a04ac42d018e 0x27a204bc7211ac6 0xd041a240a79dda 0x5a63988c3681f7)) (q (w 0x5f64c1818b13bd 0x166423e85511c81 0x52a0bfc6ad0b3a 0x2cbc03b89ed01d6) (w 0x9c16b82dd057e 0x35f203bc3770e82 0x17a435d83ef07a2 0x27e403b89f50c6e))) (q (q (w 0x166c4c185370ab2 0x11f4416842f0852 0x2dd44fb8389067e 0xe2c4f286ad02fe) (w 0x1cdc4624077871a 0xb746c88b3a830b 0x2bc448384410296 0x27b44f9818513f2)) (q (w 0x15446a38961090e 0x1dc720852309ea 0x1ab40bf8b7513ee 0xe2c1c6833f06ee) (w 0x1f1c6d7407793ca 0x254a0edc93b13ee 0x79648788bb0e42 0x24ec34b84e30321)))) (q (q (q (w 0x7be26d89e88323 0x7fe39889970e9d 0x2cba02ac05503e9 0xddc1f281f59b36) (w 0x22d42f0420f8e82 0x52c1e189eb0882 0x1cc416e81691d92 0x27cc3ea802713da)) (q (w 0x134c59742158322 0xd8c4fc821513ce 0x39044fb896109f2 0x166c2118b750bce) (w 0x6443a083770b32 0x83c4f281a71abe 0x11044fd42158faa 0x18d44ea890712c2))) (q (q (w 0x1a2c72089f708fa 0x15842ad855513f2 0x9c4f682150a6e 0x69c6af819113e6) (w 0x83e3ea820f13ca 0x9c39685531189 0x1d041bb81f4842b 0x32342ac8e0083eb)) (q (w 0x258210cc6dd0db2 0x1d446468f210176 0x156403b89ad0dd6 0x27740a5828d1b2a) (w 0x18f416b8b2f05ba 0x7d41f28ec913d6 0x6444f9874106ee 0x321203bc72d0faa))))) (q (q (q (q (w 0x1a2c509855902ae 0x644013807713ee 0x25141f840778faa 0x16c23984350796) (w 0x19840c481191b36 0x2ee1628557122e 0x1e0c3a8828502a5 0xc0405d8e410a4e)) (q (w 0x22e4405890f1152 0x214c42a8b5d164e 0x35c2f4884d10a2 0xac076891d0e16) (w 0x2acc49d8357105e 0xb5434589dd0e62 0x260c3ea89f70e1a 0x27e43348721041e))) (q (q (w 0x27cc01389ed00ee 0xddc59740bb8322 0x3ac16b89dc82af 0x27cc01389ed1df2) (w 0x27e410789830322 0xb740a580bb00ee 0x2ee2f58ca680ef 0xddc59780771b5d)) (q (w 0x70c09d40778e82 0x1dc6c8413b8762 0x78406441899276 0x181c4d940c983be) (w 0x70e59d814a8323 0x273a0fac5d31305 0x9c4fa420f9a8e 0x2c04467422393da)))) (q (q (q (w 0xd2447788e510aa 0x9641c142358e4a 0x8f63b589df12c2 0x1c0c4ef8961030e) (w 0x20c30b83c0849f 0x6a405583f707e2 0x2724063826500ce 0xf4c4f98169170e)) (q (w 0x366c4f489e70496 0x1c444f684df09a6 0x37c27289f5004e 0x62c010814b1b0a) (w 0x93c1ab872501da 0x31e49d818913be 0xd1c4f9863d1ed5 0x1c044ef818b01da))) (q (q (w 0x19a401389ec849f 0x94e4fc89f30fb2 0x1c44171832d1b29 0x24ec03b82fd0c3a) (w 0xa162ab8f6084c3 0xa8e0d78d770b9d 0x1e9a153c4830d5d 0xd9a161c6810d6e)) (q (w 0x17ac0b842d78ada 0x1c143f842dd90be 0x361411e89dc85bf 0xbde3818105020e) (w 0xdb217dc19b1275 0xc8217fcc8d0dd6 0x52a190c4070ac6 0x634682429b8536)))))) (q (q (q (q (q (w 0x131c0f98f088683 0x291440d81071ea2 0x141c4e0859713ce 0x18d45ea85370a8a) (w 0x20e45808aed11a2 0x190c42e885f10c6 0x1c145f783870c8a 0x2784169814b0622)) (q (w 0x1d4c34b89a313de 0xd341a183411306 0x7ce39989ed170e 0x156c7a88f191c81) (w 0x2dc0598c6685a7 0xace159814a816f 0x52a06fc0df0295 0x1c440a540dd81ba))) (q (q (w 0xd1638a814a8683 0x52a1b1c7170295 0x73c0a542db85b6 0xb46168814a839f) (w 0x52a14bc2970295 0xc8c0a542998532 0x7460e8814a8647 0xb8a0ebc1d70295)) (q (w 0xa8417242e38542 0xce6150833885cb 0x52a157c2af0295 0xcbc0a543338666) (w 0xd9e5e0814a865f 0x52a1b6cc7d0295 0x26f40a543739316 0xde65ac814a86eb)))) (q (q (q (w 0x52a071c2a101c5 0xa84726438994fe 0xf16721814a871b 0x52a1e6c2a117e9) (w 0xa8472a43cf9cce 0xf76766814a87ab 0x52a19dc2a10675 0x39c40a543df8842)) (q (w 0xcc6198814a87cf 0x52a1f4c2a11f05 0xa8476543eb9d3e 0x7c60f8814a8543) (w 0x52a03ec07d0295 0x1634263414b85ee 0x97217bc6dd0dae 0xa346e9417582ea))) (q (q (w 0x16843348d4484bb 0x15342a38a1a87db 0x10062228b1a87e7 0x104e3a9878f15c6) (w 0x10860ef82691005 0x16cc1738cb10c65 0x2bb447488a10d3e 0x3c8c47688d111ce)) (q (w 0x1d1c4728b01166e 0x1d4c37c871b0e86 0x4c637f813085cf 0x255c21dc01d1275) (w 0xe2c151444d87ca 0x284c1638b048547 0x9c34582c790b6 0x1a2a228c3e5003a))))) (q (q (q (q (w 0xa8a22ac02d003a 0x11cc35684530a56 0x73463c8bb907fa 0x115442d85591426) (w 0x3b24016870d08a2 0xf9401387bb0e5a 0x3afc3bc42a3817a 0x31e439b868507a2)) (q (w 0x2cfc19d836688ab 0xfc41e085bb06b6 0x173c0038d2b012a 0xff40e681490ab2) (w 0x3b04509845308e6 0x2f43da87370432 0x1e42d8c7904be 0x2941dc8ebb0c49))) (q (q (w 0x6bc036807f07e2 0xd7c11d836506d2 0x2c1476080071106 0x36f423986ad08a6) (w 0x115450981cd0432 0x156439b8c7904be 0x1ed405e816b10b6 0x26c2036c2a315b2)) (q (w 0x96416f407f90be 0x73608c88070ed6 0x294166805b01d2 0x34a4348825504b6) (w 0x2fb212ac0d71b7a 0x9644f589df0c7a 0x9543d5833f13e6 0x222c1f2801d0e06)))) (q (q (q (w 0x9c09187510dda 0x10c41fe85070e5a 0x14cc23e859b0302 0x9563dd876b042a) (w 0x732151c4731e91 0x40c1f183f100b6 0x96c2798bf301d2 0x6bc1b587ab0d22)) (q (w 0x9540c083fd0852 0x16542cd85070a66 0x9c3b581230dda 0xa8c1f2801d0e5a) (w 0x1eec44580d7042a 0x40c2ac8d948207 0x3652081c3e5003a 0x73622683e5003a))) (q (q (w 0x260c4b58091122d 0x1ca4480824f10ce 0x277c4b089dd1832 0x9644f689f313d6) (w 0x48c2ca87510a0e 0x9c3b581cd0ab2 0xa8c1f2801d0e5a 0x1b408187bb042a)) (q (w 0x744ef4091889a 0xb744d841cd87ca 0x27b44f989eb122e 0x2d8c756424f8622) (w 0x1a7c366832b0cd6 0x2ba457688d11a86 0x77c42e885f10c6 0x3b42738c25070a)))))))) (q (q (q (q (q (q (q (w 0x272431e8729068e 0x27cc4f589dd1306 0x3a842f489ef13da 0x93c4458341017e) (w 0x6040d481a3039a 0x9c00e809102ee 0x1b4381844d07ca 0x20641d784d480db)) (q (w 0x18f457684f71d5a 0x73603689f48123 0x66413780571361 0x210c16740578622) (w 0x70436686c30552 0x5c446688b51162 0xfa127c3110bd6 0x1144158119007a))) (q (q (w 0x1e2473b86c71066 0x356448087f70552 0xe1c134824f01a6 0x7042d080d70c7a) (w 0x22d4403885f1162 0xf618885eb02e2 0xfe14c83230565 0x25ea127c36d071d)) (q (w 0x351c0c242558356 0x15642cd8d9f0546 0x314c754859c830b 0x27c2166c6ad1d12) (w 0xc1c33142cf8d86 0x27fc12b87ae85bb 0x13146e186850c1e 0x1cec26186ef0dd6)))) (q (q (q (w 0x704458425787a2 0x30c445743238632 0x1dc219dc701197a 0x7621adc3170e06) (w 0x7663828b5d15da 0xa345f685a9182d 0xc443a987010692 0x266c4c0895686bf)) (q (w 0x2cc085436595b6 0x3d7c48c84c88167 0xda625c89850216 0x239a1b5c0b90a09) (w 0x38a21c3c74305be 0xa0472b438f8ea6 0x93452344318fae 0x14842938cda849b))) (q (q (w 0x121c3eb8f3288a7 0x2c1424d822888ab 0x92a114c55d186a 0x36a457944578682) (w 0x15646308c670786 0x158c3d2447f8f7e 0xda2247c7370ec6 0xda637386f30536)) (q (w 0x23c2248c0b915dd 0x4ac216449d917e 0x3312259c6ad1896 0xc6c5b344bb8f9a) (w 0x156404744d58e06 0x313c75f859c811f 0x194430985be89f3 0xba418f44fb876a))))) (q (q (q (q (w 0x219c42a838117e2 0x2212174c3490e4a 0x105a292c28d061e 0xd2439288850d9a) (w 0x184c78683f88a77 0x15265ee8a3a8a7b 0x214460088b9059d 0x154e1a48bcf0cd2)) (q (w 0xc445728ad10551 0x38e22aec511051a 0x2bd45e280fb81f6 0x2e322afc0db0fee) (w 0x2f7454a456f8622 0x34ac1fa45739e5e 0x1b8c66f457f87a6 0x1dec34183668b13))) (q (q (w 0x11740d285968b23 0x1efc6e5459f922e 0x16ce4868ec28b53 0x16540b687bb13f1) (w 0x27b4274848904b2 0x27dc03b89df004e 0x16f615185948b6b 0x3e61a380f90a49)) (q (w 0x5a2292c72d0eed 0x165c72081051e5a 0x260c2ad8f1905a6 0x6a4201893b02da) (w 0x279c4fa89170e62 0x3c2426784e108da 0x19a434b85cb13ca 0x14444f4890b11a2)))) (q (q (q (w 0x2bb45ea851b12c2 0xb4e3818635120e 0x260c48b849f1b29 0x243c433816d1362) (w 0x2f5428889e905a6 0x1c0c31a890715da 0x1c840db42d39276 0x8e02f80228b9f)) (q (w 0x140472084371319 0x71c01189e509d2 0x20c41988230fc2 0x245c0f081df0192) (w 0x23e4641858b0d12 0x46c14e888b13ba 0x27bc0ad815500ea 0x1c843c585a713c2))) (q (q (w 0x243c42a88671602 0x1d4c4838aed16c6 0x964188893b060e 0x361c4f482d30602) (w 0x277c2e789f50ed6 0x1c0c31a890916de 0x13a42aa80948047 0x245c4c1891500ce)) (q (w 0x1a5c4d1858b018e 0x17c44589dc80bf 0x7c46c389e90c2e 0x366c02fc0dd0d2e) (w 0x24ec48788670046 0x1dac16982590622 0x2dbc4ef85cf13ea 0x8e38186351212)))))) (q (q (q (q (q (w 0x6a44c189c9176d 0x155c6ca40758346 0x13a404185011c82 0x222c4ee858b122e) (w 0x3c2402f815b02aa 0xc4449d80750046 0xb4c4f4830104b2 0x277c2e789f51b0e)) (q (w 0x1c0c3b586970b96 0x24245b7890f10ce 0x6dc4fa40238c6a 0x24245b7802300ee) (w 0x8e39087030c6a 0x13cc0f18c69052d 0xcfc47c8349008e 0x77412189830d9a))) (q (q (w 0x3b0c6168793136a 0x2c0450788d11986 0x239447687f71166 0x1bf42f885cf11de) (w 0x19a4390878b13de 0x1c8445986a6808f 0x41c19f8c2d0d92 0x1e4c47c8ec31306)) (q (w 0x17e4f3878b0cd2 0x1cc43e38ec91b35 0x279c02389f51276 0x12744fb818913be) (w 0x8e49d8daf0046 0x2074023cd8713d1 0x13944fa8d95018f 0x8e49d802313e6)))) (q (q (q (w 0x39020aac18913bd 0x16542258e0102a6 0x156439b881d1406 0x6de28d835a82b7) (w 0x156439b81531c01 0x172c2ac8f0507fa 0x156458e8d6c838f 0x390421a8d6c83c7)) (q (w 0x27d40e381e31406 0x71e39b85cb02b6 0x27a40e387bb102d 0x71e01189f91b0e) (w 0x14d20f1c7bb1b21 0x27d439687bb1d92 0x27a40e389e709a2 0x8e01189f91b0e))) (q (q (w 0x4020e3c027102d 0xfbc43f8d1f076a 0x18a415189cf0a2a 0x18042d189a31a8e) (w 0x27b2080c3d10e76 0x12011c023038e 0x12541f0400581ae 0x23e20b4c73102d2)) (q (w 0x22cc224833f0ba6 0x90e33487210f16 0x11b448b81a51e51 0x5a472082431196) (w 0x10dc21f854d1306 0x19a42f983e50a6e 0x1dc4ef873113da 0x165c2018cc68487))))) (q (q (q (q (w 0x260c2a781a509da 0xa5e4f484b70a6e 0x1f1c5598c930b29 0x38ec40c89f70822) (w 0x1fbc44c82970a8e 0x1a8c34e8917044e 0x14dc4f089ef08da 0x89e03b89df13d2)) (q (w 0x1e0c2cc8301183d 0x1e3c4fb87510f8e 0x277c334872115e2 0x2c0446a886700ee) (w 0x7d447c42979196 0x22cc14b833f069e 0x19a4390878b1196 0x7d603b89df0e62))) (q (q (w 0x260c12c816d13ed 0x6940d487c71276 0x245c22e85970b2a 0x90c0fa846d044e) (w 0x35a403b870f13be 0x8c29b84db13d2 0x71c4f686690be6 0x1f1c12c8380844f)) (q (w 0x165c2ca81810352 0x3902121c07713be 0x90c242847b02d2 0x1dc4ef846d122e) (w 0x219c46884e113ea 0x1c8466a890f1216 0x27b433485f307ca 0x90c1a181548487)))) (q (q (q (w 0x11aa0aac53703de 0x277c1a6826905f6 0x35d433485f300ee 0x167c35141ef93da) (w 0x277c0fa826908da 0x260c6b480770e1e 0x27b433485f30a6e 0x55411381ef13d2)) (q (w 0x2ce2121c023038e 0x7d41348e75170e 0x1dc38789df02fa 0x8c29b85a713c2) (w 0x35a410581c713da 0x27b42f984651276 0x151c0ae81ef13d2 0x89c12183590a9a))) (q (q (w 0x82e01181c702aa 0x277c0fa82690d45 0x13844fa80770e1e 0x89c0f789e90416) (w 0x14dc2f9866902aa 0x5560e389ed0046 0x130c2ca8153192d 0x31c6b441538dd6)) (q (w 0xfea0aac15513e6 0x35120f7c5470a9a 0x1e3c3f786c910e2 0x2c72105c72119aa) (w 0x1dac0ed42278f96 0xaba121c7311d92 0x16fc2e083b90542 0xabc01482a0852f))))))) (q (q (q (q (q (q (w 0xed42e2847d07f2 0x34214bc2970ae2 0x203449d811900ea 0x24040c0805b10ce) (w 0x1dbc23e8c1507f2 0x27cc31d85710b72 0x27dc3a987030602 0x1414151429d81d2)) (q (w 0xce401482f307f2 0x170c15782a10466 0x39041b583a68467 0xa7411983b50772) (w 0x1bbc25c84c702e6 0x90c3ed82970dd2 0x1c3c3c580230a6e 0x1dc4ef8617018e))) (q (q (w 0x1cc40aa89e51d92 0x2e1a119cd9313ea 0x62c121c5b51392 0x3fc47c89831276) (w 0x277c3c583a71106 0x5cc26389f300ee 0xa5e3b587310dde 0xfa44c1816d1275)) (q (w 0xa7603b89df0622 0x127c0a581f10065 0x75c49d810b0566 0xa5c004829d1116) (w 0x5cc0ed876b0fb6 0x14dc37886ef098e 0x1e2c0e389ed0046 0x27cc03b89df0e1e)))) (q (q (q (w 0x5544f28ec9018e 0x8cc6c989f50e62 0x260c0be82428067 0x24ec1f588f901fe) (w 0xa743ed83dd1116 0x131c0b981db0ed6 0x71c4f680230a6e 0x1dc4ef86170f16)) (q (w 0x279476480c713e6 0x364c4fa873102aa 0x150c4f4414b8066 0x34ac1da8983012a) (w 0x25629b857f1682 0x3bbc716802916f1 0x5f61dc86170e1e 0x171466d80291c55))) (q (q (w 0xe941dc87e302fa 0x52c24d8499012a 0x1c3c06386170066 0x5544f28d9313ea) (w 0x8e01185371346 0x1c3c30b8d87014d 0xa60118d9313ea 0x1eec0ad40339752)) (q (w 0x27a401189f9038e 0xa44f28d690066 0x9bc0cc81f28047 0x3ba427489f3122e) (w 0xa603b89df004e 0x5a2011c023021d 0x21a019c027080e 0x38843304095861e))))) (q (q (q (q (w 0x3642063c6690d96 0x361c4f489b90496 0x52e49d8eeb13ce 0xfdc24d80670749) (w 0x179c43284b9139e 0x2f5448b82590a46 0x241c4338aed0b16 0x163c2c98963121e)) (q (w 0x277c76489dd0b0a 0x1dc30b87311116 0x27cc33484e513ea 0x1dac38187530296) (w 0x27b401185071346 0x27a477589e70202 0xd8c49d89b91b0e 0x185c398802a80cf))) (q (q (w 0x19c4fb8d910297 0x361c4f48eeb13ce 0x3a82033c93b1372 0x19c4fc8d910c2e) (w 0x24ec6c389e91372 0x148c720406786c6 0x361c4f480230a52 0x185c11d82e282ab)) (q (w 0x5540c484e513ea 0x361c4f489b91346 0x19c49d8eeb13ce 0x109c68b887e82ab) (w 0xa74698881b1392 0x27dc2c2819311e6 0x277c4f980a705c6 0x185c398814b1d92)))) (q (q (q (w 0x27d403b870f103a 0x19c0aa89611b26 0x4044f680231276 0x361c4f48eeb13ce) (w 0x3d8c6c840239372 0x14a46ff40679276 0x35c18882f91302 0x9c22b861d0fa2)) (q (w 0x27ac38384e513ea 0x6244ef893b0046 0x27dc6c389e9090e 0x3642033c9f900ce) (w 0x260c2ad81a31dd2 0x361c4f4893b00ce 0x336c33f81a080cf 0x14a42918e41014f))) (q (q (w 0x19c2ac87bf0b2a 0x268c6c389e9090e 0x18943a081cc80cf 0x179c66d82570f3a) (w 0x8c4d185290a46 0x4062ac818900ce 0x24ec08081e30b29 0x78c46241018ab2)) (q (w 0x156408082a31a8e 0x36bc39b80671276 0x9c6c841019276 0x14dc19e815593da) (w 0x27cc25b802313d6 0x35cc2f5822282b7 0x5a64f9802313d6 0xd044f681f506fd)))))) (q (q (q (q (q (w 0x27246c889e1004e 0x2a8428b815b09d2 0x1e845b184f71ab2 0x27a449d83e50e0e) (w 0x5a40c489df1b0e 0x27cc01189eb0c7a 0x4044fc875300ce 0x18d429b802882b7)) (q (w 0x9c4b189ed13ba 0x13940bf89f504a6 0x23d44338b0100ea 0x27cc49d815b1202) (w 0x277c6c389e900ce 0x27e44fb87530312 0x1340aa40298202 0x27bc4fb80290a0e))) (q (q (w 0x12dc01189eb0e0e 0x19c4f9893b07ca 0x6244ef810113f2 0x14dc580805e8053) (w 0xa8c03a859510ba 0x1f1c55989ed02fe 0x27cc49d84b7004e 0x6244ef810113f2)) (q (w 0xa4295806702d2 0x24ec6c88d8713d2 0x1b2467587868053 0xccc3c2405f8ea2) (w 0xa44dc40678f96 0x40c4fc4029821e 0x1c1c4f7851b009a 0xa44b0802313d6)))) (q (q (q (w 0x277c01389ed1dd6 0x24ec1f289f300ee 0x14dc2ad8a54809b 0x279c01189eb0e0e) (w 0xa44b0830f1dd6 0x21746938be280eb 0x41c4c18da5069e 0x1d42ca8453098a)) (q (w 0xa8c3348721061e 0x1f1c55989f91116 0x268c02689f708a2 0x27b401189eb0e0e) (w 0x3bac4f389f3004e 0x258449d819301a2 0x13603b89df0052 0xfb433688751cf1))) (q (q (w 0x10dc07480350a76 0x16542298513098a 0x1ca40c983e50b42 0x110c08e40758cd2) (w 0x104440f89d302c6 0x243c13680ed1c4e 0x1e544c18e4103be 0x156c2ab84671af2)) (q (w 0x2acc15180750a6e 0x19a411e89f70f8e 0x268c4f789f911f2 0x8c4f5870713c2) (w 0x5a44f9802713da 0x24ec0c98eeb13ce 0x1dc4ef802912c2 0x8c036804d13ba))))) (q (q (q (q (w 0x11e02380770e82 0xcea026c02901a1 0x27dc12c851b0c7a 0x13426d89e90056) (w 0x11c4f286e50c4e 0x8c4f589f302d2 0x279c398802912c2 0x1dc01389ed1dd6)) (q (w 0x350442184d4808f 0x222425a86d30d96 0x9844f440759082 0x34602389b91b0e) (w 0x16ac0228b071275 0x1d4c73982a51cee 0x3444fc8721081a 0x241c1d48a5b00b6))) (q (q (w 0x1d442f8807116a 0x115c3e8851b0882 0x27a402689f704b2 0x26e46c3861d1ec6) (w 0x27b44ef85a1008e 0x27844f7802700ee 0x258401189eb0e0e 0x205c77589e70052)) (q (w 0x1ed419285bc8047 0x148428940298ab2 0x11e2938b5e808b 0x1c29386850859) (w 0x2b6a026c02918f2 0x2d52068cf6309ca 0x5c2078013001a 0x1cdc2ac8ae70d5e)))) (q (q (q (w 0x1f3c0a4848701a2 0x1de00e807681a3 0x1341f284e515b6 0x1f3c15a814901a2) (w 0x5ac45f8bdc81a3 0x40e26c85728203 0x36c2068c0d10202 0x1342438ae70d5e)) (q (w 0x1363e785590292 0x256c026821d0899 0x255a026c2b501a2 0x1ab477b40d180ee) (w 0xcdc4ab41018292 0x8c484801d16de 0x19a42e587250f26 0x34439a8dfc821f))) (q (q (w 0x165422984c501d2 0x24e4392810f0a6e 0xddc1f2824d0b96 0xa8c799893506ae) (w 0x1c2c02687cf0292 0x114c66640d183da 0x14dc36685950576 0x21545808d790f1e)) (q (w 0x1c943a188ef11ca 0x255c37e87350cd2 0x24d41ab80d113f6 0xddc12682a31e66) (w 0x52449c804d07ca 0x3462e587cf03da 0x10c41408af71951 0x121c3e781490c42))))))))) (q (q (q (q (q (q (q (q (w 0x161c261410f84ee 0x1e043c286e10dd6 0x3440878022823b 0x972068c1ed1272) (w 0xc0419480e91716 0x43e37e87851622 0x10ac0aace190045 0x36c423e8527021e)) (q (w 0x9c1e8822912ae 0x69c1ab80d1129e 0x4040d589331a16 0x15d415a81ed0292) (w 0x34602687250f9e 0x10ac23e83d102a9 0x12404982628203 0x1d84412822100aa))) (q (q (w 0xe441c9838b0f06 0x6b43e786250e1a 0x32a41f88207017a 0x10ac099882d056a) (w 0x1f3c625847d0a4e 0x1343c583fd0d1a 0x12632d81010caa 0xb6a02ac4e51335)) (q (w 0x1bc00c80c301c6 0x1e42049c04d0f16 0x2ac41ab8c8f17f2 0x265205ec725162e) (w 0x22cc58089b515f2 0x1d0c47788e510aa 0xfe42f480bd0dfa 0x1d443b081370126)))) (q (q (q (w 0x13439285750dda 0x196c416814901a2 0x93462581ab0856 0x40429b83770caa) (w 0x12425e84c10786 0x1f3c23e85270b2a 0x2652049c3e5003a 0x22cc5808de3136a)) (q (w 0x1d0c47788e510aa 0x2f639286fd14c6 0x328c2f58cf5191d 0x2c5c5588abd06ae) (w 0x24c1ba828d017a 0x1343928575003a 0x196c625882d01a2 0xddc1f28655049a))) (q (q (w 0x11f429385950a6e 0x1241e181010f9e 0x52404440498046 0x81c03940898f9e) (w 0x641e0800f07e2 0xf2c65487cf058a 0x382049c08908e6 0x378c02a40098012)) (q (w 0x16c08c880515d2 0xb6c30d80d707ee 0xfc42dd83f680ab 0x3c0a5805500e6) (w 0x60400480190126 0x1ab41628f3301d2 0x2241e58473160a 0x1e2c3e782b50092))))) (q (q (q (q (w 0x472007c0d1009a 0x155c3568d5d0722 0x6600787cf0796 0x149c62583910f09) (w 0x1f3c00780190112 0x342007c04d0f16 0x5aa00cc00f0206 0xf94007801900ee)) (q (w 0x6616d8022801f 0x1260ab800f0259 0x122026c2e10045 0x3e026800f1e4a) (w 0x3a02ac05913c9 0x36d2007c04909ca 0x2122024c849004e 0x11c401140598aa2))) (q (q (w 0x8da03bc70d00e7 0x1bfc2e440898512 0x24e15a80bf051a 0x2f6395818701f1) (w 0x30e3c08c870f05 0x2ba45808e9b1799 0x8a068c3550e4a 0xb3c60e40e185a2)) (q (w 0x3e633488b31602 0x8a080c4dd1295 0x181c2fe41038c2a 0x47643284c4821f) (w 0x4ce4a685f9128d 0x13a209bc31102e1 0x252c2f389470ab2 0x2064636843708be)))) (q (q (q (w 0x9bc13489111072 0x250c564869f0d3a 0x32ca0a5c69712a2 0x1be46f341558eaa) (w 0x56e0f4802282af 0x28820b1c5ef09f9 0xf441cc416989a2 0x5f616c802282d7)) (q (w 0x4ba0bfc64d0045 0x138c0118949003a 0x36403a412f9292 0x1534045816480eb) (w 0x62640f890e82cb 0x8a0d0cca50f21 0x188401141a78c12 0x71e0e78022835b))) (q (q (w 0x8a0e6c6190045 0x79c01141cf83a2 0x75e595802283a3 0x13520edc01d0045) (w 0x188c01141e38ea6 0x64633e819083cf 0x7a62b585650bf5 0x258c0f6c44506b9)) (q (w 0x104a0f9c6cd181e 0x61c49a41f59602 0x75449942078326 0x62c4a541d5840e) (w 0x252a103cbb31326 0x249210ec1971dae 0x252a111c9110336 0x255a0cec199033a)))))) (q (q (q (q (q (w 0x255a114c99b0316 0x17ea119c97b0326 0x3b9c66d81e908b6 0x11a0f4cbc9137e) (w 0x1d7464540478f96 0x3047b189c2847b 0x94e4af83a08487 0x1cf42ca85590d29)) (q (w 0x27443e88f630c3a 0xf041fe842904a6 0xe8425b8a11042e 0x270a129c0c1090e) (w 0x30449c8253103a 0x29ac3ad82538742 0xe8449c80c1103a 0x9663df8e1484af))) (q (q (w 0x94e1298257077d 0x302104c2090045 0xf940ed42578206 0x18443878c11077a) (w 0x231c26889d10182 0xfda0edc3a104a6 0xf8c2ce8287013e 0x10ac15f801d0d76)) (q (w 0x121c30e83fd0852 0x76c1df83c107ca 0x13444e880270fa2 0x3d040608253118e) (w 0x761d082170422 0x7446e8e990741 0x27e30f8022803b 0x1ee45ec41db91ae)))) (q (q (q (w 0x90c3ad42178e5a 0x2742121c9391136 0x226c06082431efe 0x90e44d848b0046) (w 0x3047698f6311c1 0xffc44d840b091a 0x3cda129c243080a 0x138c12942618e6e)) (q (w 0x13c0ba425391b6 0x5d624382a2809f 0x2e82121c0150485 0x1c340da426389be) (w 0x8563dd8214836b 0x88a13bc56b07b1 0x1c7c57d419d833a 0x2360cf808c8447))) (q (q (w 0xc82143c7371405 0x3b8449b42978e6e 0xa8629485dc853b 0x19a151c70d0a49) (w 0x1c0c0aa40678a56 0xabe0138e0282ab 0x1ce2162c7011129 0x1c2c12e42d18f7e)) (q (w 0xb4e39b82fe84bb 0x14f216bc73705ad 0x367c25942d98772 0xb860c58daa85b7) (w 0xd2171c67518c5 0x18ac32540358e4a 0xbee38d887a85e7 0x23a217fc71b1411))))) (q (q (q (q (w 0x1cdc08643218e36 0x4ee06d813a821b 0x2272098c1870261 0xc440ec43258ce2) (w 0xca61888f1e83b3 0x1b20bdc56702f5 0x1df42c8406d8e82 0x17e35f805e866f)) (q (w 0x91219cc71b0e99 0x1b840a942458e52 0x1d618d807482a7 0x22f219ec7051b45) (w 0x9ec01143438e36 0x9f613e802284f7 0x8a0e5c1cb0045 0x180c01142818502))) (q (q (w 0xd5630d8022869b 0x8a1acc60f0045 0x80c01142838506 0x9d613a80228407) (w 0x8a139c2730045 0x1a4011407180e2 0x74e0e9802280d3 0x8a037c06f0045)) (q (w 0x80401141fd83fa 0x806390838e8047 0x269a1adc7050819 0x5d41f7435d8c56) (w 0xdd60be88d286d7 0x224c1b584df0bf5 0xffc1d1801d09d6 0x236c12b84050816)))) (q (q (q (w 0x102c40e8f3084af 0x30453583ff080a 0xdac204425784ae 0x236c1ff84050816) (w 0xe8c44980c1035a 0x1c3c4e1437f803a 0x40c12b81b90b8a 0x236c1d3801d0182)) (q (w 0x225c6f883748373 0x236c1298f41057e 0x8444dd825884af 0xd6c1d18d971146) (w 0x296c44b83ef0406 0xafc12b87d1090e 0x137c27188dd1126 0x6e47538a6b013e))) (q (q (w 0x1dac00e80c11e82 0x231a00ec8db04a6 0x6e646d801d09a6 0x3a9c101ca6b02fe) (w 0xa4c12381f28423 0x258c16282bb056e 0x33b20f9c7530692 0x40c35a4253890e)) (q (w 0x28ec7b18a3884af 0xade12682bf1496 0xd6e13e82750441 0x3f441080030391) (w 0xc0c18687e90fca 0x78415482ab1ca2 0x1ca415c80050576 0x1c2c3fb8855051a))))))) (q (q (q (q (q (q (w 0x6fc51582aa8007 0x7740f082091066 0x23dc132826d0606 0x1fdc6f583811a92) (w 0x63c385886710aa 0x3f61a3828d0e52 0x381a0e4c4610a81 0x18f41d942b98622)) (q (w 0x24044368e4f0c86 0x30145f187f71a1e 0x1c14188828d0572 0xdc65cb837086eb) (w 0xe3e0e983b91d01 0xaea02cc55700b1 0x3cb21c8c3490e4a 0x840c0859b1b3e))) (q (q (w 0x5cc0ff8d5d01d2 0xd040da8dcf0a6e 0x1c9404f8def0dba 0x5ce3e88731004e) (w 0xbe219802f0b8d 0x14dc36487b70989 0x88c19c878f01d2 0x22cc477885506ae)) (q (w 0x1bfc3a188e51602 0x18e20dac6690e36 0xb5449f4223861a 0x145469182108673) (w 0x18042d187cd089e 0xe4e1e8873b198a 0x3921ccc4e51295 0x336c68d40e5868e)))) (q (q (q (w 0x2bec19f817b0bf6 0x20fc1308ae91a2e 0x381c26580ff00e2 0x60408b8207033a) (w 0xc44074872d137e 0x2a9c0268a3d02fe 0x288c39481e71642 0x9c54e894b02fa)) (q (w 0x1920bdc399154a 0xaf408c89b103c2 0x1fec574880b10be 0xdc441f884716ba) (w 0x98400d80d71be2 0xd1c4c984cb01fe 0x1ee4551817b110a 0x3a41f28a9f137e))) (q (q (w 0x13451e83110e0a 0x1ca40f38b21154e 0x288c1468027153a 0x2a944a5817f02fa) (w 0xcfc65d40658732 0x2ba477f8afb1326 0x1d3c36c8df1107e 0x28f4511872900ca)) (q (w 0x2a9c026817d02fe 0x2a7439681e71642 0x252c1cc8aa5004e 0x15a4262406581d2) (w 0x21a44df8cdb0bf6 0x1bc034820282f7 0x9862648b5b0936 0x345c5ae807f1249))))) (q (q (q (q (w 0xc4424d82031be2 0x81c076806a80ff 0x2bfc15ec56d1326 0x2c84553894b00fe) (w 0x2a940138a9d0e52 0x2ba477f407f82f6 0xaf40ff4371907e 0xf4c03f8aa30f72)) (q (w 0x2a9c394817b04c2 0x5f40bf8b211446 0x1940268a3d03ce 0x2a940138a9d0e5a) (w 0x28f2032c94b0732 0x81c035407f809a 0x252c0328b7e80d7 0x1bfc1c34065911a))) (q (q (w 0xc3c06c851b02f7 0xaf6132820881b3 0x2a921c3c92903ed 0xe864a584e502fe) (w 0x1fd41ba801f028d 0x146c1878ee3108e 0x2a9c28d80750bfe 0xbf455181e71642)) (q (w 0x1c2c53b8971153e 0x196428285fa86eb 0x46c16b856d04fa 0x1fd46a181451326) (w 0x1ca441f884715d2 0x5f45118ee3051a 0xf455187b90c3a 0x2a9c2988a9b0a36)))) (q (q (q (w 0x1b74386870f191a 0x64c18783750db2 0x25c454f89bf14ae 0x2a7453b8e831296) (w 0xe8403f870b004e 0x3b6c2718aa51512 0x196032894b09ca 0x1fe272807f1549)) (q (w 0x2d0426280ff11b9 0x2c0406387f886eb 0x252a063c7211166 0x184c158407f80fe) (w 0x334422442b1876a 0x7ca1d1cb011af2 0x239442a8aed1602 0xe0a0f9c8ef11ce))) (q (q (w 0x3a41c84383862e 0xd24106894a874f 0xa3403f80651552 0x6fc10443b58742) (w 0x301c1dfc1dd077b 0x99442a87f7179e 0x35e43ca81e7121e 0xf66334828d0692)) (q (w 0x9940ee81e70779 0x1fdc67f8bcf180e 0xef6146886710aa 0xdd4263849b169d) (w 0x35344c980e90036 0x295c77f8bf11906 0x1c944a58a9f137e 0x1fc0328aa90692)))))) (q (q (q (q (q (w 0x2a7439883a1051a 0x41e44375804e 0x17542f5843f0492 0x19a410481dd0aa6) (w 0x79c1468c07037e 0x2d7442e8cff04ca 0x1b241ba884d15d2 0xef445d890f183a)) (q (w 0x21d441083d90a6e 0x2a8c2108e510fca 0xc341818aa71ec6 0x252c54f83b50622) (w 0x2aa41a484b707ca 0xe84146807f00ca 0x9265528027153a 0x96c2f581e91535))) (q (q (w 0x2aa40ee81f70aa6 0x2a7415a807f00ca 0x2914336820a84b7 0x1a3c0f48a9b0bd6) (w 0x6fc12d820904e6 0xaa41558b4106f6 0x35e435f86c90a6e 0x2a8c3348223183a)) (q (w 0x243c15c8aa71ec6 0x2d7445c88d110ba 0x21344288ae910aa 0x67410e8afb03ce) (w 0x9240898117040e 0x2a7c5528027153a 0x1c9425b83e51296 0x1fc0328aa90692)))) (q (q (q (w 0x252c27283a1051a 0x44e1cc8aa50bfe 0x2a9208bc1e707f1 0x2da43c741e982fa) (w 0x7a626c81e8840f 0x252c5bf81131119 0x21c08888848227 0x29da088c28d0692)) (q (w 0x44c4a584e300d2 0x1c8408885fe843b 0x1945548027153a 0x1fc0898071033a) (w 0x138c53b817f0e16 0x4464a584e5154a 0x1e54574853701e9 0x19a42c5834910ba))) (q (q (w 0x5f45518a2304de 0x4441888aa71ec6 0x2374492819d0936 0x2a74037807102fe) (w 0x2a9453b80270e62 0x8744a584e509c6 0x44c03f80651552 0x1c46148a7681eb)) (q (w 0x44607a8a890226 0x3c4552802102fd 0x1c8c4a5819d09b2 0x2aa408880f51512) (w 0x2a9a010c07f00ca 0x8607a802114a2 0x3d454481e91295 0x3bc2010c0211446))))) (q (q (q (q (w 0x7042d8407f8612 0x192461987050c92 0xb0a088c7050632 0x8f43bf83670846) (w 0x44e1a2875d0caa 0x7a600580110485 0x3a1a0e5c1cb0411 0x3aba0d3c1a703a2)) (q (w 0xbc4061421d835a 0x842061c36f1e02 0x8f60068013002e 0x29ba121c5270a42) (w 0x9d434a42498aae 0x96e0d6821d0d62 0xcdc161c2cb1be9 0x1dac0f48103039e))) (q (q (w 0x155c33d810e83d3 0x194c13e86ba8597 0x1b5c50342f18206 0x5c00981b886cf) (w 0x16a43d48763001a 0x6e2006c7370ab2 0x4e00a800b0022 0x8f200bc31b04b9)) (q (w 0x10bc11e41b9989e 0x97635684f50b3a 0x2e8c13f838b0019 0x360d680130ab2) (w 0xfea13fc4dd00c9 0x784049436f8a96 0x24e38e88f7068e 0x284c42d8745011d)))) (q (q (q (w 0xa9c11e43758f6a 0x1d8c24c86de8717 0x2c00882108733 0x90c5dc400b802a) (w 0x5613788148023 0xe3c1dc80c50679 0x25341bf835500de 0x256409b8d311036)) (q (w 0x4c1f28955127e 0x5d42ed433d95da 0xe86573824286ff 0xa42958e9106e9) (w 0x36ec07d800486eb 0x33406d84af0126 0x4dc14689c5178a 0xdd44ac833d0622))) (q (q (w 0x239c43388550fee 0x255438e874311de 0x1bfc4a8894f0e6a 0x24e2728559096e) (w 0x99429485230e95 0x1bfc0bd88e3079a 0x38fa07dc3110a0e 0x15bc066885f03c2)) (q (w 0xcfc14680e51936 0xb5c63a893f126a 0x304c2f682f105a2 0x256438e831101f6) (w 0x141c1d08181129e 0x6b43df8b1d0b36 0x1bfc3c58093090e 0x9fc2ac87370026)))))))) (q (q (q (q (q (w 0x250427289430512 0x1394505401389ca 0xe3a009c0130127 0xf140de40fb86aa) (w 0x44c2d2823d0ac6 0xd1457387b307be 0x338a09bc73706e6 0x384003417b875e)) (q (w 0x148c432433d8512 0x1c427481a907ee 0xe3a1bac00b0912 0x382c12781f100de) (w 0xdd448887ed126a 0x24fa0f8c3550d2e 0x1edc1fb438f81c2 0x190c24480711592))) (q (q (w 0x55436089110d92 0x25ac0db830b063a 0x7c4502851b062e 0x219c4ac894306aa) (w 0x22cc4738aed11de 0x7c637e874311ca 0xc5418b814b1409 0x2a840bd84ad0d82)) (q (w 0x18f42d080bb09ee 0x23444a781f1129a 0x239c476836115da 0x1bf4144838f0e86) (w 0x1a5c19e89590ab2 0x253a05dc01304fe 0x2ee27280bb0e3a 0xaf20a5c0130385)))) (q (q (q (w 0x190c36041dd83ba 0x5565be815510f2 0x2ee05d84e50295 0x4c14481370679) (w 0x53c50241378016 0x8bc49a81570566 0x31d416b8369067e 0x73c1b182f11d4a)) (q (w 0x121c0d6800b0e6e 0x1efc0c28559163a 0x281463b8d008297 0xf4c23f829d01d2) (w 0x2534539879d0b42 0x2c744a785070296 0x25540d684870f7e 0x239442a8aed1166))) (q (q (w 0x1cdc3a188ef11ce 0x1c7c15a89590ab2 0xa240098137071e 0x29c11e414b9282) (w 0x2c7400585290a46 0x52a053c5590f7e 0x9fc37e80bb09ca 0x1cd205dc4d11e5e)) (q (w 0x2cc159414b89ca 0x14cc117849510d2 0x3a9416b8c7506d2 0x1cdc0e7836305e2) (w 0x1efc58e80a7090e 0x139460940b38ab2 0x4c0a580e10166 0xa2400580bb0bd2))))) (q (q (q (q (w 0x4e049827f026e 0x24ca059c5630479 0x139447389590882 0x298c427871f0e86) (w 0x10bc374842903ae 0x6ac2ca81230a66 0xa1c0c2821902ea 0x3cbc39b80070ab2)) (q (w 0xa2413f87c309a2 0x4a05dc6fd0026 0x4c00c80bb05aa 0x3600681848177) (w 0x1f04144827f0126 0x4c00c80130176 0x126c05183a48027 0xf440b58c61139e))) (q (q (w 0xd6479780a39a8e 0x134400580130512 0x120c11e401384fe 0x28e1ac80a28177) (w 0x1ecc089848f0479 0x9ec055413795ce 0x42040c19f0102 0x284a008c5590f6a)) (q (w 0xa42047c7b5011e 0x21a408e40ab9456 0xa645d7411d8ab2 0xa5424b87f88297) (w 0x31e47ac8010829f 0x44c05940118e6e 0x1cdc3d98cb915ce 0x55e0b189468167)))) (w 0x1efc5eb812b0715 0x8f2095c5590e6e 0x1efc2d487a90ec6 0xb1c5590e6e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4828255632321293287687482596838969228377964568),(2,767558490841733636093177479189),(3,631425893449107672498221686966),(4,100066162565253),(5,163),(6,633902378027459205013391810613),(7,139103321989175),(8,77078356151935925486895254),(9,2089081),(10,111225344864159682557124625),(11,1387177408398270493),(12,1581108),(14,968354193227153461),(16,1835104),(17,1351817),(18,596749970605233053198351302801),(19,2040039),(20,77078356133921527313391817),(21,1139547611433074913),(22,138555177050236),(23,73752924623204367513788549),(24,23928558387878532827359213299402252312),(25,1121520016971981000),(26,13245334262553636167702),(27,38388006967725399397015572),(30,170160459558582872646378062095479849877529),(31,9002853371271070253108),(32,4685909879624235917343),(34,9335065932723051700289),(35,1139543211977056444),(36,981897982155620454),(37,2576175535504918568270860653076505),(38,2040001),(39,113262516691087),(40,4612235486722340921369),(41,8486484176836352336015),(42,136904298790984),(43,2535588436701712204813492971274257),(44,9150598493086072537208),(47,7221164290312465483973489165377604),(49,67103315957858958371430554),(50,17114595424),(51,9335137998564702265396),(52,13490004103),(53,4543650978053673942453825480941590),(54,77078208559970587239850176),(55,13490004101),(56,13490069641),(57,1121530463808921815),(58,37783211921950815801483293),(59,1139547611097473239),(61,262466260059102798556430442500),(62,1085494519158644788),(63,11363757363134139375636),(64,7674624744820420255880),(66,130302598054029),(67,314471831225602389870454767636),(68,2031816),(70,7564070381167729320071),(71,77078356133924276428005536),(72,567611759503734256304188129306130849841196),(73,1753209),(74,314471831225579870771396976660),(75,2576138397908276721660621614391334),(79,16712081641),(80,53199193144132843315757192),(81,9408879932815282086050),(83,9408924968811555791005),(85,540419576301309976502357814615926976331780),(86,38388006967746290789048373),(87,131954818023521),(89,77078356138419627368923188),(90,7342691439533838475398),(91,1148541614467227795),(93,1085491219885859022),(94,3210026233041367851037),(95,1491011),(96,131951194325124),(97,348491185633614272747026809440881677287582),(99,562187348275293266236191923118097965006898),(100,2150190453584585946951140925186069),(101,11437373174605322559519),(104,15237582629110666403887),(105,37783433354932895636430868),(108,37783396506504934417932317),(110,86321663205428),(111,86321663090740),(112,1499188),(113,10470203445),(114,287221736372633977464543240212),(115,1071984270166769830),(117,314474553079777608646191734809),(119,309519165776233375327597371445),(122,15034146912),(124,124826276857169123924754470),(125,76171182104311844110925957),(126,4828427140117550644139781243108011603847979039),(128,15033376792),(129,16175145189),(132,4706076166052303528145285402607748),(134,77380661398322226696741064),(135,8892402627247810994377),(136,37783433336941040000999469),(137,633902378470275652668515172404),(139,1121510669915029640),(142,631417430045902527381019795606),(143,1080973869248602137),(145,42540468503563585849316579985233526940),(147,56826413324834500674486412),(149,1148557009375469783),(150,13422764056),(151,16711860310),(152,38387859353240412939870237),(153,1026930674324283416),(154,9445881507353287975057),(155,631425893670518148125462642740),(156,77380107905922524633079953),(157,3837377684773578096645),(159,708130115659372115451963482134),(160,2576175538829649066693219569819701),(161,14093884491596093177907),(164,1153060607929049303),(165,74357940935341591244529716),(166,1139537164662710374),(167,124826092412252981700255763),(168,1085494519158989007),(169,5192918373956085552022920720212168),(170,980563363679079550956335546428),(171,13134982559787215790104),(173,15503646887),(177,9408924968811555815614),(178,708140088780875086135868735505),(180,117659958976566),(182,314474553079777614144219635737),(184,126035128889807458127020085),(185,945861454538645612339241951287),(186,123709689569481),(187,77078208559968936361459869),(188,549710363109187388973622886534),(189,107598678099291036441133133),(190,2039991),(191,2039860),(194,9445881507353758081184),(196,3137823),(200,8892371093252916764838),(203,85768417058849),(206,123154966519841),(208,2576168112700127722386565512773654),(211,1108018014988288175),(214,16175145161),(216,1842008535035191302),(217,9335137996365679403184),(218,4361032538129263103672664084357151),(219,1711436586065338397),(220,77380144799409572540940448),(221,8560329705974398378119),(222,76473634987712128990503090),(225,4295393304),(226,1315079681447600132),(227,11074052148),(228,106389641527147772424486943),(229,8560081978854546145413),(230,16712016101),(231,15369281588),(232,15503581351),(233,15369281669),(234,86871888109601),(236,15385147566805177770004),(237,139104932995287),(238,1044925282630639655),(241,1711437685778194461),(242,130568674500338612504674366),(243,16712016073),(244,633901773564567415396318699572),(245,109964048203801),(246,33854018585813373099032620),(247,123315119551120690450546719),(249,62642445476904501538289544504690532374),(250,4605276767710550536411412497807127082120495134),(251,1035927981531652230),(252,37783101282021518969380881),(253,1108007568553533587),(254,1368201),(255,9445854489604754432150),(256,63473212974265539158703144723340951583),(257,80273342496888),(258,1693419988264484965),(259,314473646569911869106960072736),(260,1044931881714614408),(261,34897343597547565584627032955580259486736526458924),(262,19647332235247982129446937),(263,70126220946838673094656133),(264,9798992004),(265,131954818023449),(266,1148554810285105371),(267,1148554810352271589),(269,7221260810945623479514783197593604),(270,9445818463005617758384),(271,14093884494345342033979),(272,102266259734690),(273,11806425149670294986797),(275,9335137992517187502281),(276,1116979577060073505),(278,111225344864159680141066285),(279,77380144830929270763659426),(280,123157516566553),(281,1116978477548445729),(282,13909417049207180025878),(283,16644636792),(284,138554371768461),(285,70125999540869394259697826),(286,14631420108),(287,17047289982),(288,172884214037719771400932070998304895778876),(289,139103322218702),(290,1052364497245899770231578312751),(292,9445818456959310553295),(293,9187577559522687508681),(294,131948912115776),(295,594279228867341117484577095732),(296,7933050311282644934790),(297,72846340961486832418758792),(298,9150598476589773553692),(299,8892402629997059768496),(300,9408924968811891450064),(301,5192925804921273132636621099344073),(302,77379997225455333127299232),(304,609136624958968043875427598456),(305,1638497),(309,11806479192864682352657),(313,11879702673),(314,16174686383),(315,118211392823431),(316,123615100138413450204356614),(318,16174686381),(320,16174817457),(321,16174686353),(322,9187564039927376830671),(324,1638521),(331,1148544363515273416),(333,12013690932),(334,8302030241950000717958),(335,138555176222816),(336,1013431975707648145),(337,9408979025201693687970),(338,1387141674136010772),(339,1139543211977195725),(342,136905774579798),(343,77380661420850671200747726),(344,1085493418036633736),(345,9002857882567748780084),(347,9187037056639573753920),(348,11363757335096324431892),(351,136902150586440),(352,38388006945207401125765145),(353,77380587593332633128894628),(354,14020088513049668362285),(355,631425893449107672498221686967),(357,8892371098751414689993),(358,633900261816934025358023565432),(359,13208422760010325221414),(360,77077913344504263832076450),(361,9408807865324699771039),(362,1581239),(363,77380661380299578292846751),(364,8892362087702929145989),(365,77380587521269540593410208),(366,15089999660526313381934),(367,15385147558008749203476),(368,11806208971389683359769),(369,38387896246749454301323311),(370,136352328237109),(371,2576175541247758991868556340953154),(372,589390163516779758046256718972248668733462),(374,8338387735762541395992),(375,130870721258093759498174490),(376,1153054011127627949),(377,277331515718263861816842534956),(378,4686035980413466705949),(379,9482729959504903151766),(380,42540448221151261597998151962686226633),(381,38388007003782237519675484),(382,1148554810553671881),(383,38388007003777839204311069),(399,307041168527758110209454997532),(400,38388007003782237519675452),(401,4612194981816908029997),(402,314474553079813667132507963450),(404,314474553079606475708776751124),(405,1711436585126035507),(406,9408961001457536655543),(407,851275997957562420),(408,77380587593326032367927348),(409,139100905775156),(410,1139514621251829917),(411,5132046386948660105942762339450932),(412,12952453144),(413,2535568626940816239306471794769940),(416,16712114228),(417,40047212550011432054132979680590397472),(418,16980549684),(421,1441187618040832017),(422,15638257893),(424,1720444884026351671),(426,15638241481),(428,15638257865),(429,132503634845858),(430,34894767858756870447681648983888226573354873077804),(431,314474552784620701765276704800),(432,3416421),(433,16443547700),(434,42208019294978109047797618029327982612),(435,1153061708783010014),(436,557138004968402315688916795444),(437,8560302679977648242884),(438,968361341596360756),(439,2292174755704676234238833057022001),(440,93393873289595715106103321),(441,77078356138419625489850420),(442,70125999572398989697589393),(444,1153060607525888052),(447,68010194902618253036880031),(449,38388006981236198278955037),(451,74357424376962981458985127),(452,9335178533710127669300),(454,86864975609877),(456,11437553318590417354774),(457,76775645023141755612635282),(458,126450682732565),(459,62871706577752443885592712),(460,9408852907918982635677),(461,1010274529158647972564272996414),(462,38387195225417763256680495),(463,13208949690512576405571),(465,1022603457747123634779745738814),(466,950348591616016516),(467,11437661439067005837362),(470,8194407950801318875095517702299680),(473,11953940561512800755716),(477,117660629598233),(479,1044931879700324389),(480,125358017388676),(482,633902378470167539337678536756),(483,77078208564472535988822173),(486,10469416981),(487,671110015247155224),(490,131948911960085),(491,900825484429361177),(493,9335097462319832735945),(494,8560320698774203703348),(497,1035945575865442438),(499,9445872508950931791924),(505,314468810017930061362114166815),(512,2251609938311388875172779078991902),(523,314473646274561299195126587417),(524,14020088513050675093573),(528,314470925933212746498435309600),(530,140204444623077),(534,131956026753228),(538,9445746396616157946057),(540,279807698323392388059113979921),(541,136904297742360),(542,100059182440469),(544,229256563433501),(548,124826276857169123924820030),(549,1153061706769506511),(553,76472860120872193237770402),(554,8892344071655152689311),(556,131402243891334),(570,17046683745),(571,62569327548896197049720968),(584,61964717119177838510112915),(586,1108009218089869447),(590,1015895),(591,8302025743298309906577),(595,8301940153461960220805),(604,9076811512392852299977),(605,76775645023141755612676297),(607,14362869824),(610,122060220711062),(613,1148536115969646727),(627,37783285587324972227100694),(628,8302034753246343700625),(632,1040449725517078678),(633,7932955736241568268447),(636,5192923331156999191128259740041336),(637,9003096601389707141321),(639,37480722248663321169739820),(641,2576153250165031468994611160416276),(662,287221736446438968159098896404),(663,1387144423317872665),(668,119688342092277903713206338),(674,2576128491667288936085707345477676),(676,136903559659584),(681,314470925970277376929588224038),(686,2576175539736011313429877187059736),(687,324019846857874686618774038955427132399939728898719765),(695,309520675531379683284700413984),(701,8523395679379462021252),(705,4686036011203080978492),(708,1148548762098712766),(709,96718751551107551914565649),(722,15436906723),(726,911158025127196121707256872997),(729,21103786600415720133422095515993243679),(731,107598678058756989990314020),(737,1062977070777794724),(744,122060220711091),(749,8302025743298779676831),(752,13208440776058035019846),(766,8781695141207789461705),(767,136904230830134),(788,8892371100951109099721),(791,292173496529775496914872295446),(795,4686036011203080994878),(800,32040297616812779986280454),(811,1013431426018943109),(812,77380144830927622167199917),(814,16644636697),(815,886458763716739102561779728391),(822,108203030288100962167349295),(825,314474552710676099483480530992),(827,38387674912839417496821815),(828,14362787894),(841,4685968436315331944470),(854,9445746393866841956512),(864,1711436585126035516),(871,1148550411634614491),(879,9224385467181551575197),(922,1080990362527146008),(926,633901471333153050184327495877),(931,933444573054567718107344601165),(932,14905541226988472623148),(943,72543150154257864512987270),(946,963856087936049173),(953,14093884491595690663998),(970,38387453479834795660148768),(971,38388006882151508784439321),(972,9445872500154502996125),(974,8560316192426267582662),(976,14020097521898996146268),(998,76775645059170552631640265),(1001,1121513963281711128),(1007,11437553313091718209561),(1008,1787965337157812228),(1010,1751958533056086060),(1011,1823994134176776196),(1013,73753035317191153861034117),(1014,299616552525263421529078882321),(1015,1769972931565568044),(1018,3514653),(1019,3547445),(1022,77380144799410672321093833),(1023,3481873),(1028,3449113),(1032,4612235524106072006685),(1033,3318043),(1036,262470492037476332793191841836),(1037,122060220588179),(1038,1121528813736173783),(1039,3547423),(1041,3252517),(1044,876598),(1048,2515281263158786803703400460992540),(1049,1783483730447679532),(1050,14942340130748496445506),(1051,1819512527466643500),(1053,126035018231857714196570165),(1056,15790975927630359339028),(1057,3121461),(1060,1117012568181407864),(1061,2924855),(1066,3547447),(1067,127243944051482240049889330),(1068,515042602433362833698198765704),(1069,1148557008301646014),(1074,4564091872093458728512109260570781),(1075,3547457),(1078,3318085),(1081,111225344864161882050388047),(1083,130568490055422470280331314),(1086,3318109),(1090,292173496603584993957834391574),(1091,3449173),(1092,3514709),(1104,933445177517486532621052477519),(1108,1387141674270367769),(1109,3449189),(1113,3383655),(1119,2072663),(1121,11843381719552337100862),(1124,11806488233050628382752),(1128,3481969),(1131,1139547611097530583),(1132,206716307161192),(1133,80273342496792),(1135,32039153918684608174850087),(1141,314473344264642967556124311583),(1145,4611978781543446609949),(1153,314470926191642825358326612016),(1167,67132261031769992436841700808414363654),(1182,2352920464969080453205648971374612),(1201,14093884496544365289527),(1214,633893310309017318998435569688),(1216,2576153250165031459983562138394644),(1232,1148550411231920335),(1240,11806425149670160539665),(1250,4464580473187998277652),(1255,8560302679977648242821),(1258,9445746390018416697501),(1261,131955757547545),(1265,314473344264642967556929617951),(1280,1117003217701371920),(1290,11363685274753373151252),(1291,940927521831035346569444827156),(1301,1787965339506745350),(1324,2454463750954141672437497559515153),(1325,8892375602350102446216),(1327,299616552193046385068060434461),(1337,77078319244940828349309135),(1346,109963377033241),(1355,1044945627757191249),(1360,14020088509751603241019),(1372,11363649248705133256724),(1378,8892371098751414640836),(1382,9335137994716411928752),(1392,77379554427031419408850968),(1393,14093884498194169839678),(1395,1148557009375387855),(1396,3383607),(1398,3416445),(1399,7564052382712138514580),(1402,589388667587609923115991503005209543770133),(1408,3383679),(1410,1013428127551529110),(1421,2150173131189928875084353894891550),(1422,9445818456959444811977),(1424,140204713124072),(1427,3416405),(1430,4295409688),(1431,8053587992),(1438,14093884498194169970750),(1440,999917328266420359),(1442,9408852905719019782279),(1444,2629943),(1447,7933005284632488460420),(1451,287228385649131817761157406740),(1453,1044947826982305928),(1454,3416373),(1456,9445872508949925167261),(1457,114852565098911132782436397),(1458,1080989263015518232),(1464,14093884494344268242975),(1480,11400650854583918886972),(1481,309521886338902304169849552916),(1482,136902620020790),(1484,14362091606),(1485,14094708658021262041135),(1490,8302034746649542385821),(1494,314474553190408538990710325280),(1496,16710549528),(1497,86867928686625),(1499,11806488200064138469401),(1503,623995533130310267332200071364),(1508,1139531116677685405),(1511,11437553318590417379366),(1514,14020097521899197399100),(1516,1153058410315186405),(1519,8855464076159572877366),(1523,139651399532569),(1524,1400652473152479257),(1526,309521886338974364513270726688),(1533,8855464086055177527368),(1536,314473646274736963220564008998),(1538,37783212016539602115731488),(1539,1387137825643986969),(1540,11437553318590417354790),(1542,76473450466227645402628272),(1545,1035953266741813272),(1547,37781330218939061262123040),(1549,14020088513050473570349),(1550,14093884496544566927422),(1554,19647332212727234408218646),(1558,14093884496544566927454),(1562,1040455223410835663),(1564,1108003719121903763),(1565,118210789040275),(1566,9150553435095270719608),(1570,314470321470415540720478142508),(1581,73753035317191151377784965),(1582,9150490364358582894712),(1587,1148541614467727510),(1591,11474167580812160262173),(1595,767600205018338591858888204310),(1596,1148557009174143191),(1599,7564052382712339865754),(1601,11437512784544503373843),(1606,1148536116574019785),(1607,59487983381331663684235822655876169829),(1614,136902083084340),(1620,8744801651410163278022),(1622,14020088509750529458235),(1623,9150553421901131186296),(1624,14093884496544902029359),(1626,1040453574143393993),(1630,107598678076773038438522948),(1631,314472437607126708736328433696),(1634,1071983720276877513),(1636,292173496529775496914805170198),(1641,1108007568553697430),(1644,8523395679379461947524),(1645,8043748802220925706402),(1648,74961592138865116760277112),(1650,15237582613718174720022),(1654,8560329699926614810760),(1656,314474553190408538990576066592),(1659,13245293703768039637030),(1661,122408425186410819356295234),(1662,14130737419306097909779),(1663,11806488200064608370720),(1667,11474018942780788867080),(1668,1022576255735541137062188507191),(1677,8560221605838304977032),(1678,8560316181430479683716),(1681,1044949476249747589),(1682,8560316185279173566662),(1685,122060220211335),(1686,1040455223410417811),(1688,999917328266616967),(1689,72241878047169870420320452),(1690,68916446482413364322566276),(1691,37783470270965980770877486),(1692,77380661420849022000029855),(1693,1148554810553671912),(1697,93696104744499372198453273),(1699,1040455223679312073),(1700,11437445232199360462895),(1701,111225344864158031679070225),(1702,3456759802610970293228846808983953707041439748),(1706,11437274089914821238809),(1708,14020088513050138124341),(1710,134705074331846),(1717,9445872513900143747292),(1720,15827828883382608625684),(1724,14093884491596093440062),(1725,115457101755155197662339103),(1728,9003096605238333579428),(1739,77380144848956865694474416),(1742,107598678099293235598630948),(1743,9445818456959444656288),(1746,11806488200064943775769),(1752,119860593524760),(1755,9445881516150320652447),(1763,8302025743298712903840),(1764,8781695141208057897161),(1767,14093884498192558989367),(1768,114852638899398225093468189),(1773,32702415028987521927355516848328005818250493804588),(1776,16643792920),(1777,11437553313092724842521),(1781,11806353092075787255839),(1783,9187577559523157352663),(1784,11363757335096324431897),(1786,9335137996365948010660),(1787,11806208975238779346969),(1789,9408960997608909955229),(1790,299617157098853691636656283670),(1794,9187564039926100779041),(1795,11363757332347545362452),(1797,1013428127148531847),(1799,8302034745000006516893),(1805,8117288054694580748349),(1807,1153060608063275196),(1809,1139535514053419196),(1816,136903559659574),(1819,11806488200064943783967),(1826,8117414157133615939717),(1827,314471831225602389870454898708),(1831,14020088505352482988085),(1832,14905446628856040955950),(1838,1013398437381013534),(1841,11437661439067005837365),(1845,11363649248705133297709),(1847,115457101795695841719599151),(1851,51177428023221085793878941840464576518),(1853,628947897750361596845895303334),(1854,136349911810069),(1860,9150598491985956544632),(1866,3023169),(1870,16643981399),(1872,1148554810553598177),(1874,1085493418036633764),(1878,309517049787010571166598676524),(1882,85770296336408),(1883,11806425167262682431505),(1886,314470018906806646047871598609),(1887,9335169517714511872120),(1889,115457101755155197461012511),(1892,1153058410315161801),(1896,8560329707621518287023),(1901,1835095),(1902,13577871053491706396720),(1905,1387144423049437213),(1907,9335083938325132976273),(1913,8560302670631463428232),(1914,314471832996512338944708681748),(1917,8301899612812734611484),(1919,93696104744499372399779865),(1920,864796144030818462),(1923,4686036011203685048382),(1927,77380661420849020725026967),(1936,4612235516959112183837),(1937,4686036011203483729982),(1938,136352864600089),(1939,14362935382),(1948,114852565098911132782657613),(1959,9371959419221404950654),(1967,1108009218089869462),(1968,9187564039927511089359),(1969,1139547611097391305),(1976,314474553190408538990575878175),(1977,11843381704155617222678),(1978,314474553190408538988696821789),(1980,21104030014093996422269793254708199468),(1991,77078208559972786263220425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8220b5c3091959 0x8420ebc1cf0206 0x2c409041f181fe 0x4860e985c28163) (w 0x14b210cc17d12ad 0x3a5400a427b851e 0x137c4ab40159d6e 0x24d2143c17d04ff)) (q (w 0xa4600582a30ada 0x256a058c0b102cd 0x255c4a381e71642 0x215a0b3c4db09be) (w 0x13fc32085a100be 0xe445e7869d0086 0x21541b088d104d2 0x241c484890b1206))) (q (q (w 0x20d43b9866f121e 0x21c13d83ad0602 0x12842be85771dea 0x1dac28384af095a) (w 0x1c3428785090e16 0x10e3928349051a 0xdec3fb8af50551 0x19a46bc8903121e)) (q (w 0x10c2c08579129e 0xa341a4872512a2 0x1c2c25b8027127e 0x59c26f8957017e) (w 0x137c4aa4043850e 0x12021c04300bf 0xd2402083811692 0xefc15540418e4a)))) (q (q (q (w 0x99442a87f7179e 0x10c0ed827e82cf 0x1c2c02080868087 0x1e5425781668083) (w 0x33ec3b9866f121e 0x14243858e511032 0xc341a4828d0a1e 0x17a446b41678606)) (q (w 0xa5626f894e850f 0x251a14cc0270be6 0xa1c057829909be 0x2442057c04304fe) (w 0x59c137829980e2 0x25442bb839d0f2a 0x1041a4828d0bd2 0xa5425b84df0cd2))) (q (q (w 0x137c49f4167804e 0x2c8402f847502ce 0x17a4057817d017e 0x17e021827f050e) (w 0xe746bc8003121d 0xa341a4894f0bd6 0x25544a8817d127e 0x63c2bc829112b6)) (q (w 0x9c143805f0336 0x141c25b804304fe 0x336c68d842c8007 0x17cc4a340438016) (w 0x1af4664405f929e 0xc3c14680e501da 0x3b431740af819e 0x66e0be896482cf))))) (q (q (q (q (w 0x144413fc4df12b1 0x159411e40038006 0x1cc478781fe850f 0xa460a68a9c83ff) (w 0xca151c5590545 0x2ec155c7d10ffa 0x112c0a982ae8177 0x8542ac859502ea)) (q (w 0x398c1d141538f76 0x1f9a157c34915d2 0x243c48f88551906 0xe746bc81e1107e) (w 0xd242a982af0276 0x17ac2d08721051a 0x5ec43e851e857b 0x77c41f88a7123e))) (q (q (w 0x1c2c2a982af03c2 0x3d2185c5eb0b42 0x84c4aa431d8006 0x25342718a78867b) (w 0xe2e271805486f7 0x251c6a582af1195 0xdec1c58911127e 0x1cc401585e90cd2)) (q (w 0x8fc00582a286f7 0x7340f3833d06f6 0x1f1c015813902fa 0x141c14881db063a) (w 0x4e639880270006 0x17fa0fac1f5107d 0x9c54e829f015a 0xcf646183808547)))) (q (q (q (w 0xdee23d84850479 0x253c4ca80d71301 0x2c041ae438b8e16 0xd7642e86450d8e) (w 0xcf41a4834f130d 0xc443a9838b0e42 0x1ca45f48efe8717 0x256c560899f1466)) (q (w 0x167429b81810716 0x120c12c859513aa 0x1f44155823d02fa 0xe2e1888027050a) (w 0x28b41a481f51151 0x2fc1888ac312aa 0x7340e987ea83eb 0x1ba45ef838f8e1e))) (q (q (w 0x7424c86df00ae 0x13a470581751236 0x2b449f843d150a 0x1c2c25b872103ea) (w 0x1cc40fd815d0716 0x68c0be855b0b2e 0x289c06b803683eb 0x5f40fa894f1576)) (q (w 0x8020fac38b004e 0x217c5808b5d142a 0xb046d2827b10ba 0x25544cc818b069e) (w 0xc443858a6507aa 0x24fc0b68986873b 0xc441ce80ad02fa 0x9ec31e835c82db)))))) (q (q (q (q (q (w 0xd3c1608da5041a 0x2aec4ca80d70316 0x7d40b68a5d129e 0xc4438580270ea6) (w 0x1224019416d8716 0x217c4d889311e9e 0x165c51988a916ba 0x68c56b895b02fa)) (q (w 0xe2c1888dfb0ab6 0x54e013815283eb 0x3941aec17d1465 0x256c4cf80d70316) (w 0xe2c0b681f502a6 0xae20b6c3110e16 0x241c3fb883b0952 0x5b418e41f5921e))) (q (q (w 0x4e414f850b0a2e 0x2ea09cc0030a0e 0x15640a985951ec2 0x13bc18540bb8f76) (w 0x25dc4b28973057a 0x2a120a9c0bf12ea 0x54c1878193010e 0x3b8a0a9c70b0426)) (q (w 0x24cc49f82af107e 0xf340a9894f12aa 0x17a40e681e7047e 0xa7c01581db02fa) (w 0x3d405d8731004e 0x7d40b941538a0e 0x25cc0be85a112ca 0x9c4ba8721103a)))) (q (q (q (w 0x2ec28d897f0ea6 0x2b40cd416d8a0e 0x25d44bf816d12f2 0x3d405d81530a36) (w 0x4e401380030a0e 0xd6c10e8f2481eb 0x21245b08655064e 0x2c3e581490492)) (q (w 0x3c920a9c9570273 0x68c5e4859702ea 0x316c104416d8ab6 0x39ec1018ed103a6) (w 0x1c4c1a685a30376 0x2220c9c15b0e7e 0x6a41cb419b81ea 0x9941378a01125a))) (q (q (w 0x154402c879502ea 0x107c35041bb8a6e 0x15344688831082a 0x2edc3ca886309de) (w 0x6ec274892d04de 0x29a45638aa50a0e 0x388a0fac34f027a 0x372402c81d1066a)) (q (w 0xd642fe80e706d6 0x19a455e83d11a8e 0x8a40cd81f50cce 0x1dac4ab816d1336) (w 0xc552815315a6 0x16600580f50a0e 0x2240a9c4870bb5 0x141c0018aa50346))))) (q (q (q (q (w 0x43c541419b81ea 0x8ac6228abd09c6 0x2d7459e82a50cce 0x217442f86c71602) (w 0x369413d820d0a6e 0x8a41b2834f0582 0x1c2c534819b1336 0xc443c5895701ae)) (q (w 0x16456c85170a16 0xb34044410f81ea 0x1f640018aa50346 0xddc07a8059021e) (w 0x2c0459e419b8f16 0x83442e83250d8e 0xd3c1608da504f6 0x2b4c0cd899b0452))) (q (q (w 0x2b64188850b021e 0x35c3858a6900b2 0x22202cc0f512ae 0x141c1cc81a306fe) (w 0x3d4552805915b6 0x29c044410f8006 0x66c01480888337 0xc552805915b6)) (q (w 0x4820fac0f50a0e 0x18ec1aa81218772 0x80c01e80571562 0x34c455e881b125a) (w 0x28bc04480a309d2 0x7d456c831101ca 0x266c114819b15a6 0x16456d8559021e)))) (q (q (q (w 0x141c4ab870b01ae 0x29a45638003154a 0x1b7a02bc00b01ea 0x16624c8f5f0dc2) (w 0xd3c4c086bd197d 0x156c56d899b021f 0x8cc18785370ab2 0x7d64bd8957019e)) (q (w 0x15c101c51b12f5 0x92411e420981ea 0x84e3e582a70292 0x84c10ec51b15b1) (w 0x2a9402b81f512f6 0x8ae28380f50006 0x2ac211fc37f0cb9 0x1bc2f08039005e))) (q (q (w 0x2d3c66d8abd076e 0x138c0df8a8307a2 0x217c4598b5d054a 0x69449689b110ba) (w 0xf0c36e86ef047e 0x206c26284c71ebe 0x21c517873f020e 0x8cc18780e30e16)) (q (w 0x7d44bd8957019e 0x64c558402f8016 0x307440c8abd1572 0x14bc36386cd1cde) (w 0x2d7440d8519041a 0x28bc277854d1602 0x2bc087885d10be 0xbc4cd834f1b4a))))))) (q (q (q (q (q (q (w 0x8cc1878a69158e 0x7d44bd8957019e 0x141c0018aa500ae 0x3d41158ad30f16) (w 0x21c1048ad8810f 0xa4792408781ea 0x8ac0438adb043a 0xc552850712ae)) (q (w 0xe07a805712f6 0x120c11e86cf052d 0x15e12c89a1090e 0x21e51e84df1281) (w 0x21a050c2730141 0x3d600180af809a 0x381c03f83191031 0x234476e407f8e0a))) (q (q (w 0x255c26f8aa48327 0x28ba07ac0f50413 0x8ae007821d85aa 0x2924115820315b1) (w 0x2efa101c0f50006 0x1b643748caf0772 0xdfc24c86df00b2 0x3c9411fc3551c1e)) (q (w 0x6ac11585071336 0x1fa12cc0031492 0x21545ae890f1cde 0x378c1ab854d109a) (w 0x1fe3a987250f2e 0x2b1c12c8273843a 0x142c06b8ad314d2 0x8ac56c8adb0a2e)))) (q (q (q (w 0x255c10180031492 0xc04069425981ea 0x18c6578a2f1c8a 0x383c1bf875f00b2) (w 0x138c5418e0b1b8e 0x6ac3a985071336 0x2b64558863d01ae 0x2b4c0018a490456)) (q (w 0x29a4563825904e6 0x145c28580d715a6 0x2b644ab8adb0406 0x3d40018a490456) (w 0x156c139899a80c7 0x35c285851700c6 0x2b6c4ab8a69158e 0x29241158ad915a6))) (q (q (w 0x1662031c0f50006 0x15643e182030356 0xc524850700c6 0x153440c406381ea) (w 0x80e3388f7881a7 0x121c2ce851b04a9 0x1f5c1158ad90a0e 0xc5248063046e)) (q (w 0x956026806381ea 0xa7c01581e703d5 0x15d44b3851b04b3 0x962139c9410e62) (w 0x9544a087310aea 0x96600180f500c6 0x126428286e9071d 0xdfc0fd8129003a))))) (q (q (q (q (w 0x3ac72e89891c16 0x2934398817d1432 0x4a60138a410176 0x31c58d88cb10e5) (w 0x12dc14680eb0282 0x16843a987050cd2 0x28620a0c63d0bd6 0x28fc0a0829782fa)) (q (w 0x142c28b81eb0252 0x28d452187310aea 0x293452380271482 0xa5a0a0c5070176) (w 0x5042ad898901d6 0x2904523827304b2 0xc12a8a4d1282 0x3d403180bb004e))) (q (q (w 0x20ec42641418a0e 0x5f450c8de30942 0x1d4c0138a410e42 0x26242d08077005a) (w 0x29344a08a41147e 0x120c2ca855b04aa 0xa143e882ab047a 0x9c05d8141103a)) (q (w 0xc28380f500c6 0x1ca43368dda8007 0x1c145c88e0680c7 0x2ee03781ca80ef) (w 0x3d6188870519e1 0x21220a0c0770439 0xfe202ccb0500b2 0xd5411f83b90b1e)))) (q (q (q (w 0x164657806f059a 0x35320e5c55b1c1e 0x83a0f5c5a1029e 0x7ac55e83d106b2) (w 0x240447a885501a2 0x6c0e58ab10f42 0x156c7078059195e 0x2b4c3828a69158e)) (q (w 0x1dc18c83090e4a 0x1444bd800301ae 0x1d4c4ab8209051a 0x2bb479c405995b2) (w 0x378c2a3884d00fe 0x6ac02c899b0f2e 0xc146805112f6 0x2b4c3828a69158e))) (q (q (w 0x2b643a9895701ae 0x8f202cc2090456 0x87203fcb051ebe 0x8dc5248adb00b2) (w 0xc6c3a8814080b3 0x6140d5897b0246 0x1cdc2ac87c30146 0x35c1158ad90006)) (q (w 0x34600589570412 0x16207dc06f01f5 0x16611b8a4901a2 0xcd2068c00b0441) (w 0x2c19741238016 0x72e00583a48283 0x336a0f5c00b06e5 0x2c66c421d8016)))))) (q (q (q (q (q (w 0x2d600580b48443 0x8ea11fc00b0661 0x2c2bd423b8016 0x8be005822e84ab) (w 0x42212cc00b10c9 0x2c16841098016 0xa1600582d684e7 0xcda152c00b08a5)) (q (w 0x2c5a742a78016 0x44e00581128557 0x28a15ec00b06b5 0x2c09b40a38016) (w 0x476005811c826f 0x2ca008c00b0021 0x1d4c790400b8016 0x28bc006828d15b6))) (q (q (w 0x25ec31d822b15b2 0x6b46cb825d0356 0x8dc24387d70502 0xb541048a4900b2) (w 0xd24106400d9492 0x25ec187823312ae 0x21202cc28d001a 0xe41fc85c30912)) (q (w 0xd5403783b903a6 0xf6c3778ce08073 0x1cfc61e807f03ea 0x2161048237001a) (w 0x16456d80a3000d 0x1661048237145e 0x38c1aa80390109 0x2062042c209046e)))) (q (q (q (w 0x39bc55c84b5075e 0x1b4c5808b5d164e 0x151c2a686c70d9a 0x9ec106885d10be) (w 0x1c2c1a78da5021e 0x2c1475f40b381ae 0x2cc4cd802f020e 0x255c5348ac70006)) (q (w 0xc3c1198209046e 0x2ac4569800d12f6 0xb1a017c059010a 0x1640178adb0146) (w 0x24f2017c209046e 0x2141328a2f0692 0x255c06b870b159a 0x2b6c006823312f6))) (q (q (w 0x82411b802f0256 0x6cc10e8c0c80b3 0x1e72042c7cb0292 0x156c11380b3854a) (w 0x1640428283035e 0x1f2c24381ad09f2 0x8dc0068377005e 0x107403d402f8412)) (q (w 0x5140a382eb003e 0x9a442f87f50702 0x1d4220884104de 0x2b1c5698c0511e6) (w 0x7e56c830f0e16 0x28bc0df8ea50211 0xc3a980f51726 0x255c06b870b001a))))) (q (q (q (q (w 0x1661048237090e 0x266c15c872906e1 0xbc41398285145e 0x2af402c8adb0f7e) (w 0xc3c07186290072 0x7c0d6848715b2 0x35c4bd8233005e 0xc00689570412)) (q (w 0x7f452d4039846e 0x266c14583a909e6 0x14403a8a2f067e 0x1d4c07a8bad1ee2) (w 0x6b456c830f0e16 0x25ec119802f003e 0x344ab820901ae 0xb92028c2370006))) (q (q (w 0x1ee006805986ee 0x84403f82c90175 0x9cc40d827d0cb2 0x15c3ce83d300f6) (w 0x2b6c39b85590f7e 0x121c0d6803900a2 0x25ec119802f003e 0x8dc06b800d0006)) (q (w 0x64a00fc9570412 0xfe42e1886308ba 0x1bc1dc81d3070a 0x206c496821104de) (w 0x19a40dd84e91a62 0x8ec3e68cc5157a 0xd3c114835500b2 0x255c569816d1336)))) (q (q (q (w 0x7c295802915b6 0xbe00682370412 0x234460385ad0969 0x217c4318b5d164e) (w 0x81c1c286cd0d96 0x6ec274892d04de 0xd6455e86690e42 0x35c38580030bd2)) (q (w 0x7c4ab8209046e 0x323c54b4039801a 0x14633485eb0d46 0x2af402cc3d1041d) (w 0x218c45988d100a2 0x844137838510ba 0x13a4698881b125a 0xf440ad80e680a3))) (q (q (w 0x6ec3338669157a 0x2ac403d803900a2 0x266c114834f005e 0x14ac0148adb02da) (w 0x82411b8957001a 0x3ba014cad3003e 0xf2c55883f10752 0xdd455e8e8906aa)) (q (w 0x1f642ac80a309d2 0x28040d48489059a 0xb7c42f89b1125a 0x2b4c0148ad90622) (w 0x35c00683770006 0x7c4ab8209046e 0x255c29581388053 0xbe014801f0412)))))))) (q (q (q (q (q (q (q (w 0x3a244cd81a302a5 0x28bc433823b1b4a 0x1d4c5ea80771202 0x2b6c0178ad90622) (w 0x7c01481ad014e 0x35c385800d0006 0x364ab8209046e 0x7e0c785430b65)) (q (w 0xa607b80f30fc1 0x284091812701a1 0x79429c839a805f 0x215451581b1121e) (w 0xd242a9800503c2 0x7345ec40398e42 0x2444295897c80a3 0x232c7718d4b1266))) (q (q (w 0x253449f82af107e 0x1f1c33481cd0432 0x256c02f80330056 0x138c4a7894b1282) (w 0x98c398804d004e 0x138c4aa4033801a 0x97c0b780c280bf 0x23c42d8c790022)) (q (w 0x1440be80210eba 0x13402f80330f62 0x3439880270e1a 0x2b449f401184c6) (w 0x256c0be8b2f0067 0xa7c01384e3129e 0x17c00682630022 0x1c3c750802080f7)))) (q (q (q (w 0xeac077408f839a 0x144026894d1282 0x138c4a7894b0f76 0x1ec02f8731004e) (w 0x340018011053e 0x15453b401184c6 0x46131800d0022 0x5e0f18843002d)) (q (w 0x16843d080c711e9 0x273a02ac7530bd6 0x7ec29180c1043a 0x156c7058e0f0252) (w 0x262477d8a3f12ce 0xa340758055002e 0xa7c0138a410e0a 0x79c398802b0aea))) (q (q (w 0x25045268297009a 0xa5202ac0af009a 0x25202fc00d004e 0x1ee1e68933032e) (w 0x2560388ee70085 0x12d4350841b1031 0x2c9c4688245000a 0x1d6429f8ae91602)) (q (w 0x217442f88630d96 0xc3418182070f2a 0x104137846f1d6e 0x2f2404a819d1222) (w 0x1c2c26f895100f6 0xa3400184b702ba 0x19a439482b5017e 0x3400881e70692))))) (q (q (q (q (w 0x11bc14c80fc800b 0x24d46bd801f121e 0x2fc0f384df12a2 0x2d463f401f856a) (w 0x45c040802f0602 0x12040418b5b1cee 0x10c0cf8039011a 0x229c488817b00e2)) (q (w 0x540f081df107e 0x168404b8bc9055e 0x25444a6807b0bd6 0x574002870b09be) (w 0x12dc3348349003e 0x4400681e70006 0x17c23a82b5017e 0xc006801100aa))) (q (q (w 0x12c55540058042 0x564a78ac1157e 0x5423a80ad04fd 0xa8c5544015804e) (w 0x143ed8ec9002a 0x4402a83770e62 0x24fa002c003001a 0x34002817d0462)) (q (w 0x2b41ca8328800b 0x1c477940158692 0x12d449883a9003f 0x222442f86cb1362) (w 0x35c4238b5d00ee 0x1c1400a895b1152 0x5f448d40158622 0x1b4c25a83a9003e)))) (q (q (q (w 0x219c4d880d70552 0x23ec44389010fee 0xa7c188870517aa 0xbe0f3802b0aea) (w 0xd7201cc3e50875 0xa7c00a8039005e 0x15400285750056 0x79c39880270006)) (q (w 0x2a8a002c011001a 0x1400ac95509be 0x1dc0be8a2c805f 0xa7c188875307aa) (w 0x93401785750056 0x1cc4001800515ae 0x4400681e707ca 0x79c7c78086800b))) (q (q (w 0x340088005009a 0x3e3c26f8064805f 0x15b40fd404183ce 0x173434d8deb126a) (w 0x8c1fa83c30556 0xea41d985c30036 0x19ac41b84b510da 0x190c32286c90d96)) (q (w 0x5ac3b88d370c76 0x22244808d491c9e 0x1fdc42f884d116a 0xf9415c82df1082) (w 0x254415a80bf051a 0x169c18887050e52 0x132c0fd88da8037 0x7240aa40238ada)))))) (q (q (q (q (q (w 0x30142af88a51202 0xc4438282b5017e 0xe3403580291766 0x31406d80fb0046) (w 0x1cc425b85a70036 0x252c4a882b5017e 0x79c59089591f1e 0x9c020894f0e52)) (q (w 0x12ac68488328037 0x197c3fb82b90156 0x22d448088f51a92 0x5c409d8e4f109a) (w 0x168431e80ef0646 0xc4400d894d0bd6 0x253c4ac87290e0a 0x2c84013804112a2))) (q (q (w 0xad405f828d03ce 0x440028003005e 0x1045d8401b801a 0x3400880050036) (w 0x79c0028f8f002a 0x72a002c00d0022 0x138c4a040118936 0x56006804d1472)) (q (w 0x8200dc10d1a75 0x2e52011c81d04c6 0x24043fb8df109c6 0x2f9c188870517aa) (w 0xa613181db053e 0x23d449f8b0102e5 0xb41888bd502fa 0x1c24131894b0056)))) (q (q (q (w 0x27c014895b129a 0x3400180230e62 0x6a00ac015000a 0x27c01087b9004e) (w 0x34002801504c6 0x378c02d8d06802b 0x60477d8a5b01da 0x974215828d1e42)) (q (w 0x5f412d8a190c76 0x293425b82b70ea6 0x3d8c3e882f9090e 0x35c013861d103a) (w 0x12e434b83e5057e 0x28f4398824b0dba 0x541f282bf09be 0x6e00680050d2e))) (q (q (w 0xbe421784b904b5 0x1f442ad85950dba 0x9c243824b103a 0x8e30e8f630e62) (w 0x10ac1c5801f035d 0x12e412d825d085e 0x1f4401186dd05f2 0x84243824b103a)) (q (w 0x1cc401384df053e 0xf9415f861d1ec6 0x1400a801b0d2e 0x15745d8401b801a) (w 0x25644ad8705096e 0xf9415f89411ec6 0x381457140298d2e 0x8c49a834f1ee2))))) (q (q (q (q (w 0x23d458080291296 0x1d4c38283110ee2 0x25044ad89590e42 0x9c001801b129e) (w 0x541f282bf1ec6 0xe00680050d2e 0xe1c00e827d0175 0x132c69c81ff03f6)) (q (w 0x1cc401382850ada 0x1b7436c861d0f72 0x216400f401b85fa 0x13c78080710506) (w 0xcb463387a9035e 0x29c2438559030a 0x1a5c1f282bf0e62 0x323436c861d0f72))) (q (q (w 0x7600d82fd0dba 0x74011c4df0041 0x3400280150006 0x7043ab88368053) (w 0x3dc3f3887703be 0x12942b78af5182e 0xd1c44280cd01b6 0x250c146872901ca)) (q (w 0xae2d08311031e 0x25340158219127d 0x25444a7894112b2 0x7401489351296) (w 0xbf410b86f70036 0x3d8c30e82bf0006 0x9c25b801507ca 0xe0028697001a)))) (q (q (q (w 0xc002c4d31529 0x5616a8a48801b 0x7a006c00d12ad 0x19d475e401b835a) (w 0x1f843f388330e92 0x393a00ec05d00c2 0xa657681d9095e 0xae382851b00e9)) (q (w 0x2e62016c6671679 0x5f4006402f8006 0x84266802e8083 0x340018548805f) (w 0x10c02683d68087 0xdec09a4043801a 0x10e0218b2e8097 0x13e0068003025d))) (q (q (w 0x135c53d4055893a 0x35640288bfa80bf 0x1cb43dd856118ee 0x2a1c4c78ae91202) (w 0x2b405e883f0fee 0x135c50f80f11c0e 0x9c027805500be 0x33c187802f001a)) (q (w 0x47c549405f8086 0x17e020800300be 0x32032c027129d 0x1ae00185750fa6) (w 0x2442019c03300c9 0x1444a681f90096 0x24d439687bb042a 0xcc49f80bd12b6))))))) (q (q (q (q (q (q (w 0x10c017800d00d6 0x10ec001805f1292 0x10402f802f001a 0x10ea019c05f12aa) (w 0x13451d804189a6 0xcc1f2800d0006 0xdc54c4043805e 0xde00187651442)) (q (w 0x15d401b808f00d9 0x154017800d0066 0xe201bc04306ee 0xbc006803709a6) (w 0x134c4aa40338066 0x5f400180331526 0x133c0204033801a 0xbc006800312de))) (q (q (w 0x1a410840338066 0x1341dd403780de 0xe65978003001a 0x2a2a020c0031e4d) (w 0x5dc0288181007a 0xcc54c82ad0f76 0x2a3c52980550e0a 0xc4a48027151a)) (q (w 0xbc00680410072 0xcc0568e308067 0x340138003151a 0x134c019c0550072) (w 0xf4267843a807b 0xce006802f0066 0x2554019800313b5 0x1ba46fa40338066)))) (q (q (q (w 0x134c027403d9ad6 0xa448389628083 0x365c35c863b0cce 0x1d4c4a38265090e) (w 0x24fc24e84cf0ce6 0x256c01787d102fa 0x25244a18027129e 0x27c01c80030082)) (q (w 0x2522014c00d0066 0xbe0208003099e 0x34cc42383a91ae1 0xf3475a83670572) (w 0xe401383c70ac2 0xbf4212894d0e12 0x121c2498b2112b2 0xa43dc861d1db6))) (q (q (w 0x251c0018949001a 0x10e0198041005e 0x32a4515803b07c5 0x9941338d971066) (w 0x6040d4837d1222 0x21745708e6b0eae 0x2ba41e68b5d1076 0x32c1a38b57109a)) (q (w 0x250c1468043126a 0x1684384872712a2 0x124c013894f129a 0x121c01c89590622) (w 0x25243dc8edb14e6 0x187459084250006 0x34020802f128e 0x1045d880290066))))) (q (q (q (q (w 0x8941164003801a 0xa626e8002801b 0x2b2c4b1800f1485 0x18c43168829159e) (w 0xd4c0af82ee805f 0x23bc184828f16e2 0xc38d88e51602 0x3c4ac40338ea6)) (q (w 0x138400140398672 0x1062a8823c8077 0xb0a021c0131551 0xa444ba404b8206) (w 0x4c55a404d957e 0x1c42448cec809f 0x30ec1c9405186b2 0x17e0098a9880ab))) (q (q (w 0xdfa017c02f153d 0xa032c1a31792 0x273c12a406b89ca 0x1be696839280db) (w 0x1d620c86471979 0xc31e85f505fd 0xe7c1f98c2c80ef 0x2bb44598b011836)) (q (w 0x1d0c47388e50e8e 0x1a5c33485f11e0e 0x1d4c001871b0dfe 0x1561e8805480f7) (w 0x41c39f8ea500fd 0x16ac49f81bf129a 0x364408802b1726 0x1bfc49983cd1d6a)))) (q (q (q (w 0x4c4ad87530e36 0xec4a384551282 0x7c2015c00300d6 0x148c10e84c51a46) (w 0xac0d18ba502a6 0x251c243855b1c16 0x3dc2015c03b00d6 0x24fc16a894103aa)) (q (w 0x1bfc4998eb51022 0x1ac49a87530006 0x6341af893e8103 0x1c401b89111876) (w 0x253c12083d104a6 0x24d41a789511286 0xec4a381ad0056 0xc009895b12aa))) (q (q (w 0xcc622408380d6 0x1d0c79185170a16 0x17b4088858313c6 0x250c37f80830b42) (w 0x24d41a787530e36 0xec4a381ad0056 0xc009895b12aa 0x285c179403380d6)) (q (w 0x12bc2a68b5d15da 0xcf442f841f0a16 0x1bfc71b8bed1ee2 0xd3c00187530e36) (w 0xac42ab80408107 0x1060d6807106ea 0x104488818d0105 0x24d44a18033129a)))))) (q (q (q (q (q (w 0x25540d6802b0102 0x4c4ad803b128e 0x2b82019c06b0006 0x20e3eb81ab0d5a) (w 0xac04080331282 0x6b4001801312b6 0x1ac4a38955090e 0x20c499402b8076)) (q (w 0xac188831b1282 0x255401d8947090e 0xa44a5402b80d6 0x2524035802b0053) (w 0x8ec49f402b80d6 0xf341098e470486 0x256c37f87990ab6 0x9943e580030026))) (q (q (w 0xec0358947010a 0x140c29b82da8067 0x251c37f83cd035e 0x250449a834f0076) (w 0x1ac001801312b6 0x924023823c8103 0x1f2c0a4852b0246 0xc3c01980808107)) (q (w 0x9d414180831266 0x1f2c042894104ca 0xec4a381ad0072 0xa2019c06b12b2) (w 0x2554015803300d6 0x1cd2015c06b1292 0x3644a6893f00aa 0x256c38d8077002e)))) (q (q (q (w 0x251c34b80030026 0xc2019c06b0076 0x176c24f87350302 0x1314293847d07a2) (w 0x1c6c083873f00fe 0x1a5c001801312b6 0x156c01d806b128e 0x1cd40378b648063)) (q (w 0xc44a040558026 0x24fc22089590072 0x1543a189c511ce 0xec4a386ff079a) (w 0xc009895b0e36 0xa403589330d2e 0xa6035802b1292 0xc3c4a080390201))) (q (q (w 0x24cc00180290636 0x5c596402980d6 0xc009895b0066 0x1ac4a489330056) (w 0x3942d182ec802f 0x1cd42f88b65061e 0xe44a081d50262 0x4c4ad86ff002e)) (q (w 0x24cc01586970006 0x1ac1e68029126a 0x1ac00181010076 0x41c39f807e802f) (w 0x351c1e8806c8053 0x5e2018c55b06b2 0x842019c12501fe 0xd541ba80330242))))) (q (q (q (q (w 0xb9c31d863d129a 0x239415789410072 0x25444a186ff0e86 0x1a5c02a8e0b0e36) (w 0x68c7078029127e 0x253c334855b002e 0xac01d89470062 0xc4a4801312b6)) (q (w 0xc035810100d6 0xd5c5b28dfc8053 0x30d449f80e90976 0xdc24d8c3b09e2) (w 0x351c1e8817519da 0x256c38d86ff06b2 0xac34b80030026 0xec4a38029126a))) (q (q (w 0x2442019c06b1292 0x14dc46f84e90696 0x88c761844901f2 0x219c580834f043e) (w 0x23bc472852b1282 0x6d43a189590072 0x253c39a866900f6 0x251c4a886ff0066)) (q (w 0x4c4ad871b0076 0xac34b80031292 0x1ac0148935002e 0x5e03580030202) (w 0xe00b84d10005 0x12e200bc01312b5 0x1cec25d83930936 0xae001814a8053)))) (q (q (q (w 0xe8a00cc0030031 0xd24472823501d2 0xc07040338cd2 0xee001817e8073) (w 0x40c01e405592ae 0xf600181cf0f96 0x24fa035cc6f1aa9 0xe4517406d8072)) (q (w 0x1de15583f680df 0xd8c1ee80110de9 0x137c6f040118006 0x206001817f00f7) (w 0x8445a08277050d 0xc1b184fb07ba 0x90c23c81e88107 0x2044a587cb007a))) (q (q (w 0xc15940878006 0x23e001829a811b 0xd0204ac0030389 0xc1a240978006) (w 0x2860018362813f 0x70a055c0030665 0xc0a040ad8006 0x2d6001836c815f)) (q (w 0xc7a05ec00303d5 0xc1bc40c18006 0x3160018c9c8187 0xf12063c0030711) (w 0xc1e740cb8006 0x33e00183dc819b 0x8fa06bc00307cd 0xc10d40d98006))))))))) (q (q (q (q (q (q (q (w 0x1f6001807c81b7 0x37a06ec00301b9 0xc1b440df8006 0xfe001803e81c3) (w 0x93a071c003054d 0xc0e740e58006 0x19e001806681cf 0x44a075c003038d)) (q (w 0xc00540ef8006 0x3c600181368017 0x2552001c00303ad 0x592043c959010e) (w 0x7bc409808b0162 0x63416e88371d5a 0x145c18a83070696 0x1a41fb408b8a16))) (q (q (w 0x37c06680dd0556 0x20c0704069827a 0xb62041c6f1011e 0x54c01b82110a46) (w 0x63449a80b51c16 0x23418083430302 0x1a401f82bd0106 0x1042438ea51222)) (q (w 0x255c009895b01ce 0x2044a580a11bde 0x7dc00140698206 0x24447058071004a) (w 0x9940c0819503aa 0x3ad418b82f519e2 0x121c75280691266 0x1c0c2e583490512)))) (q (q (q (w 0x255c009895b01ce 0x2044a580a11bde 0xe05680870206 0xc4a484d100a9) (w 0x204010400392aa 0xc1c18a81ec8027 0x8612086371e46 0x146c18b818719e1)) (q (w 0x18a414440258e06 0x9c4ab84d11292 0x25540098003129e 0x90c23c80e28007) (w 0x39c3e5803d0096 0x139400140278206 0x20740138ad9007b 0x624045404b8026))) (q (q (w 0x66413583810402 0x78413c40698a2e 0x320c3ef81ef0232 0x21845748ce51012) (w 0x3b4273806910ba 0x12bc2cb81a31336 0xd2439485070a2e 0x21e0cc813d158e)) (q (w 0x37c06e8c5d00ed 0x2c04016825680ef 0xe045f6885d0c76 0xfc04682bd0602) (w 0x20c496819900ee 0x2842438ea50082 0x1c0c3a9810301ce 0x13941a48089103a))))) (q (q (q (q (w 0x2074001804b0e52 0x8cc1c1402d8026 0x1c0c016803f92f6 0x4c40e800309ca) (w 0x20740cd402d8096 0x42c05b808c8083 0x20c0b78495045e 0x367c03f853302c6)) (q (w 0x197402b84871d4a 0x40c073881d0142 0x156439b87bf004e 0xb42728adb0082) (w 0x9e009881d0006 0x344328802b0091 0x54439d81a71b02 0x28455e85a300fa))) (q (q (w 0xc01384e501ce 0x842013c013103a 0x1c0c01f402b81be 0xf401d8004805b) (w 0x2922001c003004e 0xc01e80278032 0x12fa01fc013103a 0xe001803f0032)) (q (w 0x2b4a01fc52b00c9 0xc01e80418076 0x28bc272893f0007 0x2045118a2d103a) (w 0xe00186790006 0x253c39a80330e85 0x1c940018697015a 0xa4044403d8dfa)))) (q (q (q (w 0xc34b803d0053 0x1543a080130f16 0x1261a48f06807b 0x32025c4e50079) (w 0x1084105885111a2 0x1b342a68d4302ce 0xd243928c1d1af2 0x19a407680350316)) (q (w 0x2ba41d383a2801b 0x11dc02240658692 0x24b4132849f034a 0x8cc2c58cff1402) (w 0x1160078a49007e 0x14641d48e7d0969 0xdbc00f83750182 0x162c170892d04da))) (q (q (w 0x21345748b2710ba 0x15346a181670842 0x1b3435f87590a6e 0x1c941a88c1d1af2) (w 0x1a4c0c58349158e 0x3c524866901da 0x28040ee407d95b2 0x21542c582e11aaa)) (q (w 0x292403e890f10ce 0x26a03ecad9001e 0x27203fc463088e 0x1fc58d807908d2) (w 0x127c496826f022a 0xe440748b050486 0x30746bc86cd0eb2 0x218c5748b010ffe)))))) (q (q (q (q (q (w 0x1144bd823310ba 0xd2403e899b007e 0x12dc56c800f1492 0x162c496400f958e) (w 0x243c16688670352 0xd2460e87d9005a 0x1dac3c5869706ee 0x2af400780270ea6)) (q (w 0x20405f83550096 0x4c01d80e70006 0x12c11b400f807a 0xec014803b001e) (w 0x4c3c580030d2e 0xa614f8ad8801f 0x30043668cf7059d 0x3c049403d8e4a))) (q (q (w 0x3c0028055007f 0x2a92002c03b007e 0x5c4ab400f8086 0x39406f80fa807f) (w 0x4740d1899a8087 0x462025c0e901da 0x20dc06487e700c2 0xaec64186cd16c6)) (q (w 0x7845748aed1012 0x217442f886103be 0x9bc3818385184a 0x1e6394819909ce) (w 0x1e41a380431335 0x2fc1ba892d0096 0x2af42ac8355158e 0xc34b80070052)))) (q (q (q (w 0x2040028adb0146 0x1bac37780108087 0xd545a28c6719a6 0x6da008c5590e6e) (w 0x221442f86cd15da 0x10e203ec3171bee 0x24b422e863b0cce 0x7c1fc85c30b12)) (q (w 0x32bc01b83b9019e 0xcfc1a3899b03f6 0x25ec119831700fa 0x1cdc1aa80e70086) (w 0x1a5c00380290ab2 0x2af439480810006 0x2b6c00880e90146 0x13945418027000a))) (q (q (w 0x1401f8081001e 0xc02f8a948007 0x134474e4003800a 0x255c27080038006) (w 0xe01d800309c6 0x161a381870709 0x28ba008c003127d 0x44001803b09ca)) (q (w 0x1c9451740038072 0x1c046e840118e36 0x20641338206803f 0x10e0e88190807f) (w 0x41404680dd0055 0x24ca015c4c50ba2 0x7e001894d003e 0x17e00184e51299))))) (q (q (q (q (w 0x121c0d680b31639 0x35a03ec0030f96 0x1f415e85570486 0xec558407f810a) (w 0x216001894c8107 0x84469283cb0cad 0x68c05a8ba502a6 0x22e0018e0b090e)) (q (w 0x2ac4039c09700e5 0x2a2c557801300be 0x1364042405f8006 0xc041805f010b) (w 0x17b437d807480bf 0x10d40ab814c80eb 0x1b8431d823d034e 0x30c5b080d91c3e))) (q (q (w 0x14ac05580c700ce 0x5240dc40678f96 0x9c404c81af0f96 0xc1402387ef107a) (w 0x297c5cd83010626 0x219c1bb815d000a 0x239458088ef10aa 0xd844aa80671266)) (q (w 0x1c6c37d874311ce 0x16009805f12b2 0x24d42ad807d0511 0x2c040178955000a) (w 0x15d43c5874311ca 0x17c37d871b0026 0x1e7406c400592b2 0x1f2c24383d10086)))) (q (q (q (w 0x17a44aa81331826 0xc4ac8013000a 0x2062002c06d1292 0x11142a3802100ea) (w 0x23ac79186371962 0x23945808361069e 0xb1447788671192 0x1bec3a188e715da)) (q (w 0x8602f87530e36 0xaec03a82930401 0x2154010816103e6 0x2bb4162836111de) (w 0x373c1a4875311ce 0x1bec3a188e51602 0x7a010c71b00be 0x6b4045401f9d6a))) (q (q (w 0x14dc01089350512 0x25244a180131b9e 0x2394580895112aa 0x1d0c4738aed003e) (w 0x1438d805f0df6 0xc04577401f80da 0x14dc012833d1266 0x13c465a893f0172)) (q (w 0x30ec61c834f031a 0x36c449a89110936 0xf440188071006e 0xb2c5628d470e76) (w 0x17a40998c1304a6 0x1d4c38d8013003e 0xc4aa8949000a 0x25540398956800b))))))) (q (q (q (q (q (q (w 0x2b400980051292 0x1fa00fc4e5000b 0xec79281ad0f96 0x7c00285750052) (w 0x31452440218026 0xbe01d8a94804b 0x562010c01f0042 0x2fb40d083010236)) (q (w 0x2c7431d82390a6e 0xbe41fe852904b6 0x121c3a9876b0f16 0xde00181ad0026) (w 0x349413080af0921 0x94c562804318ba 0x1dc39d805907a2 0x10e00181ad090e))) (q (q (w 0x11e3b686470401 0x201c4028aed1602 0x36a02cc7010ea6 0x1f9c1d4814f114e) (w 0x16c02e806114b6 0x1760d682b5017e 0x32406d884b0fbd 0x17408c84b101aa)) (q (w 0x20dc419882300b2 0x24b40438f71062a 0xad405f870106ea 0x6b41a48487158e) (w 0x10c55e82e30b42 0x139c3a98013005a 0x8a4392899b01da 0x68408d8e1a80bb)))) (q (q (q (w 0x14dc2c2858d067a 0xdc02e80618026 0x1c044cd822901da 0x121c03b83490e4a) (w 0x4c0168043035a 0x156c045405d8ea6 0x4c01681ad00ba 0x2bb4487804680bb)) (q (w 0x8846958250808f 0x1740134067996a 0x1400f805f1e4a 0x91c069405d8042) (w 0xcf428e850d0c92 0x1ae5f6806b082e 0x1bc009807300b9 0x146c7ba405d803e))) (q (q (w 0x17200ac0150e02 0x80202ec01300e6 0x217c5808aed058a 0xdd4496806910ba) (w 0x1dc55e803700c2 0x1c043a984870086 0xd5c09e8a69158e 0x28bc00880ed09ce)) (q (w 0x17c04480130a2e 0x844cd805d0bd2 0x1a6002801f0452 0x766e78cfd0039) (w 0x2407582f70119 0x2600180e10782 0x242088c45007d 0x165c00e854d0a8e))))) (q (q (q (q (w 0xfdc1e983cb053a 0x4c273805b07f2 0x1d4c1ab80ed00c2 0x213442a80468013) (w 0x2408c80c90fbe 0x1640308375125a 0x10c03b8abd006e 0x29a45638753090e)) (q (w 0x3b427383570026 0xc5418080111336 0x28bc380822919e2 0x1a402f85e90112) (w 0x1400f805d0042 0x7c00c8a490072 0x156c04580888013 0x1742f480130012))) (q (q (w 0x3dd4273806a8013 0x60c3808753062e 0x28bc013835701da 0x29a44bd899b0022) (w 0x266c0c18015158e 0x1434200401592f6 0x33c420b833d0a3a 0x15d411983170692)) (q (w 0x29a456387530026 0xe4517801112f6 0x540ae80191492 0x1c0400f80050012) (w 0x37ba002c05f0042 0x1742f48005012e 0x1600f802f0026 0x16002801f0081)))) (q (q (q (w 0x12004c95709a2 0x1601d800909a6 0xcc48880510099 0x17d437d87430fda) (w 0x25244a68957127e 0x4400280130aea 0x1444a740098006 0x1d0c52c80331222)) (q (w 0x255c49f85f50df6 0x140098949129a 0x61c1a780030022 0x4b44ab40098012) (w 0x2649a8009002b 0x8140198031129d 0x25244a689570bea 0x2400880050026))) (q (q (w 0x2649f80150006 0x19c418383150121 0xb9c19088e71142 0x1bec31e85f511b2) (w 0x144a6895112ae 0x243a980111286 0x2601d80390006 0x4fc25a401589ca)) (q (w 0x18c06483a90a9a 0x207c1748b2707e2 0x243c4838c8f0cee 0x122413680350d26) (w 0xb840768da5001a 0x266c114892d1402 0x2b1c00480450b16 0x1c1c1f285750052)))))) (q (q (q (q (q (w 0x77c55885a10026 0x141a48669007a 0x50c032400d8006 0x14006885d1602) (w 0x3dcc2c5400d8692 0x3b40338a010a6e 0x273c4cd8d1d003b 0xf446a3803106b2)) (q (w 0x14009800d157a 0x5451780bf0012 0x540048f250006 0x266c00e83f6801b) (w 0x351c0188175139e 0x17dc55e8a8307a2 0x4c00685e90bd6 0x28bc5588009000a))) (q (q (w 0xb32006c003002a 0x1f64009802d0352 0xddc00286970ed6 0x162c49680890f16) (w 0x2a841014013800a 0x2bb459e8b630f42 0x1d4c42e885f1602 0x4c002863d0e02)) (q (w 0x2ac45638a2f0692 0x2fc008800d002a 0xec01c80030012 0x4bc00a8a948013) (w 0x208404a40098012 0x1394056400d8fca 0x2401240118012 0x1274004c0110032)))) (q (q (q (w 0x43208c088023 0x16dc2d7800d0da2 0x21541b08aed0832 0x239c31686710a8a) (w 0x18dc183831511de 0xbec19087431e46 0x24391863d0bea 0x1402486f90ea6)) (q (w 0x2404283490022 0x2425b80bf02d2 0x136400440018072 0x602a8001015a) (w 0x600084d30011 0x160018e0f1a69 0x4001804f1561 0x400b80548013))) (q (q (w 0x8f406581bc8023 0x1ecc57380ef0f46 0x1cdc04f80f10016 0x4e27280108017) (w 0x2c003c0070045 0x2b6c2e585a506ee 0xc0008a9515b2 0x2c05e80068017)) (q (w 0x2b6456d80110b96 0x2240008013152a 0x1e0098ad9117e 0x2a4002852300a5) (w 0x6a424482a109d2 0x9944968a01094e 0x2fc1a382e100f2 0x12c2ac85cb158e))))) (q (q (q (q (w 0x29c5698011145e 0x2a5456d807b001e 0x1600080070026 0x357416980af0055) (w 0x383c12c823d01d6 0x29c0d1839901ca 0x141c195400b8ab2 0x2ba457684e91a86)) (q (w 0x1e442e885f125a 0x2c4cd8347000a 0x15640258ad30c7a 0x2fc03d800f014e) (w 0x1ca454a8adb158e 0x1c0088013145e 0x292002c0010012 0x1cf435d84590472))) (q (q (w 0x6bc038801b0506 0x2e0018487035a 0xaac13e81f70175 0x2c0fd82851b6e) (w 0x15c3ce818507a6 0x1cdc0d687bf090e 0x3672001c0030ab2 0x22ac684866d001a)) (q (w 0x128c47a88fb1166 0x301419d86c10762 0xc56985eb0c7a 0xc5c28d84df001e) (w 0x144bd82331cfa 0x1dac2d085cb06ee 0x4400480070e02 0x1ca454a8adb158e)))) (q (q (w 0x3c940008013145e 0x1344001c0110026 0xe400184d300aa 0x3c051865c8007) (w 0xc55e8adb0102 0x40098011152a 0x426980108003 0x4c01340018076)) (w 0x3b0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h42 h44 h64 h76 h92 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1029 92),Z4037,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u101 Z1891 101),Z2676⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨Z1226,Z4110,Z1226,Z1226⟩,Z2050,Z2841⟩,⟨⟨Z554,Z3879,Z554,Z554⟩,Z1500,(R u101 Z2317 101),(R u57 Z2951 57)⟩,⟨⟨Z777,Z3962,Z777,Z777⟩,(R (R Z1629 u28 28) u64 64),Z2450,Z3206⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4055,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1932 101),Z2692⟩,⟨⟨Z400,Z3762,Z400,Z400⟩,⟨Z1288,Z4136,Z1288,Z1288⟩,(R u44 (R u42 Z2118 42) 44),(R Z2883 u64 64)⟩,⟨⟨(R Z643 u5 5),Z3906,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1530,Z2358,(R u57 Z3010 57)⟩,⟨⟨Z806,(R Z3981 u20 20),Z806,Z806⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3252⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1133 21),Z4072,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1970 37),Z2766⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1369 92),Z4153,(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2214,(R u57 Z2918 57)⟩,⟨⟨Z684,(R Z3925 u76 76),Z684,Z684⟩,Z1554,Z2391,Z3052⟩,⟨⟨Z901,Z4001,Z901,Z901⟩,(R Z1763 u106 106),Z2589,Z3299⟩⟩,⟨⟨⟨Z152,Z3616,Z152,Z152⟩,⟨(R u85 Z1171 85),Z4092,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2019,Z2802⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3841,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u92 Z1438 92),(R u44 (R u42 Z2237 42) 44),(R u121 Z2935 121)⟩,⟨⟨Z731,(R Z3943 u20 20),Z731,Z731⟩,Z1588,Z2418,(R u121 Z3138 121)⟩,⟨⟨Z956,(R Z4020 u20 20),Z956,Z956⟩,Z1814,Z2643,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z4042,Z1038,Z1038⟩,(R u101 Z1896 101),Z2680⟩,⟨⟨Z308,Z3713,Z308,Z308⟩,⟨Z1230,Z4124,Z1230,Z1230⟩,Z2055,Z2851⟩,⟨⟨Z558,Z3883,Z558,Z558⟩,Z1507,(R u42 Z2330 42),(R u57 Z2955 57)⟩,⟨⟨Z782,Z3966,Z782,Z782⟩,(R u92 Z1637 92),Z2469,Z3210⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1081 21),Z4059,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1936 101),Z2700⟩,⟨⟨Z404,Z3776,Z404,Z404⟩,⟨(R Z1311 u28 28),Z4140,(R Z1311 u28 28),(R Z1311 u28 28)⟩,(R u42 Z2124 42),Z2888⟩,⟨⟨Z648,Z3913,Z648,Z648⟩,Z1539,Z2370,(R u57 Z3014 57)⟩,⟨⟨Z818,Z3985,Z818,Z818⟩,Z1712,Z2554,Z3260⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1143 21),Z4076,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1974 37),Z2771⟩,⟨⟨(R u42 Z463 42),Z3825,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u92 Z1375 92),Z4157,(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R Z2220 u108 108),(R u57 Z2923 57)⟩,⟨⟨Z698,(R Z3930 u76 76),Z698,Z698⟩,Z1560,Z2399,(R u92 Z3091 92)⟩,⟨⟨(R Z906 u20 20),Z4008,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1787,Z2593,Z3303⟩⟩,⟨⟨⟨Z177,Z3620,Z177,Z177⟩,⟨Z1191,Z4097,Z1191,Z1191⟩,Z2027,Z2811⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,(R u21 Z1452 21),(R u44 Z2242 44),(R u121 Z2939 121)⟩,⟨⟨Z751,Z3947,Z751,Z751⟩,Z1597,Z2425,Z3155⟩,⟨⟨Z971,(R Z4025 u20 20),Z971,Z971⟩,Z1848,Z2647,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1061 85),Z4046,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1905,Z2684⟩,⟨⟨Z335,Z3724,Z335,Z335⟩,⟨(R u57 Z1245 57),Z4128,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2064,Z2855⟩,⟨⟨(R u44 Z569 44),(R Z3895 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,Z1513,(R u42 Z2341 42),(R u121 Z2976 121)⟩,⟨⟨Z788,Z3971,Z788,Z788⟩,(R u92 Z1644 92),Z2476,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1106 85),Z4063,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z417 1),Z3783,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u92 Z1328 92),Z4145,(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R u44 (R u42 Z2132 42) 44),Z2906⟩,⟨⟨Z660,Z3917,Z660,Z660⟩,Z1544,(R Z2378 u106 106),(R u121 Z3028 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3991,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u42 Z1732 42),Z2563,Z3291⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1157 85),Z4080,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1995 101),Z2791⟩,⟨⟨(R u42 Z472 42),Z3829,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u92 Z1422 92),Z4161,(R u92 Z1422 92),(R u92 Z1422 92)⟩,(R u44 (R u42 Z2226 42) 44),(R u57 Z2927 57)⟩,⟨⟨Z718,(R Z3934 u76 76),Z718,Z718⟩,Z1566,Z2409,Z3105⟩,⟨⟨Z924,Z4012,Z924,Z924⟩,Z1799,Z2618,Z3307⟩⟩,⟨⟨⟨Z186,Z3644,Z186,Z186⟩,⟨(R Z1205 u20 20),Z4101,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2033,Z2815⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,(R u85 Z1475 85),(R u37 Z2296 37),(R u121 Z2943 121)⟩,⟨⟨Z761,Z3952,Z761,Z761⟩,Z1601,Z2429,(R Z3181 u64 64)⟩,⟨⟨Z982,(R Z4029 u20 20),Z982,Z982⟩,(R Z1866 u108 108),Z2652,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3456,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1066 85),Z4050,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1910 37),Z2688⟩,⟨⟨Z353,Z3752,Z353,Z353⟩,⟨(R u121 Z1268 121),Z4132,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2102 121),Z2863⟩,⟨⟨(R Z586 u28 28),Z3901,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1518,(R u42 Z2347 42),Z2999⟩,⟨⟨Z794,Z3977,Z794,Z794⟩,(R u37 (R u1 Z1666 1) 37),(R Z2484 u108 108),Z3239⟩⟩,⟨⟨⟨Z87,Z3525,Z87,Z87⟩,⟨(R u85 Z1112 85),Z4067,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3789,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1363 u28 28),Z4149,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u44 Z2177 44),Z2910⟩,⟨⟨(R Z669 u69 69),(R Z3921 u76 76),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1548,Z2385,(R u121 Z3038 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3997,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1754,Z2573,Z3295⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1167 85),Z4086,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z2000 101),Z2795⟩,⟨⟨(R u42 Z478 42),Z3835,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u92 Z1429 92),Z4165,(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R u44 Z2233 44),(R u121 Z2931 121)⟩,⟨⟨Z722,(R Z3938 u76 76),Z722,Z722⟩,Z1573,Z2414,(R u57 Z3117 57)⟩,⟨⟨Z930,Z4016,Z930,Z930⟩,Z1809,Z2630,Z3312⟩⟩,⟨⟨⟨Z262,Z3665,Z262,Z262⟩,⟨Z1218,Z4106,Z1218,Z1218⟩,Z2045,Z2837⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,(R u85 Z1488 85),(R u101 Z2310 101),(R u57 Z2947 57)⟩,⟨⟨Z772,Z3957,Z772,Z772⟩,Z1608,Z2439,Z3193⟩,⟨⟨(R u92 Z1017 92),(R Z4033 u20 20),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R Z1870 u108 108),Z2661,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 Z1032 92),Z4038,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u101 Z1892 101),Z2677⟩,⟨⟨Z288,Z3690,Z288,Z288⟩,⟨Z1227,Z4111,Z1227,Z1227⟩,Z2051,Z2842⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,Z1501,(R u101 Z2320 101),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z778,(R Z3963 u20 20),Z778,Z778⟩,(R Z1630 u64 64),(R Z2459 u64 64),Z3207⟩⟩,⟨⟨⟨Z61,Z3491,Z61,Z61⟩,⟨(R u21 Z1077 21),Z4056,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1933 101),Z2693⟩,⟨⟨Z401,Z3763,Z401,Z401⟩,⟨Z1293,Z4137,Z1293,Z1293⟩,(R u44 (R u42 Z2119 42) 44),(R Z2884 u64 64)⟩,⟨⟨(R Z644 u5 5),Z3908,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1532,Z2359,(R u57 Z3011 57)⟩,⟨⟨Z807,(R Z3982 u20 20),Z807,Z807⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3257⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1140 21),Z4073,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1971 37),Z2767⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨(R u92 Z1370 92),Z4154,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R Z2217 u108 108),(R u57 Z2919 57)⟩,⟨⟨Z687,(R Z3926 u76 76),Z687,Z687⟩,Z1557,Z2392,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z903,Z4002,Z903,Z903⟩,Z1765,Z2590,Z3300⟩⟩,⟨⟨⟨Z156,Z3617,Z156,Z156⟩,⟨Z1180,Z4093,Z1180,Z1180⟩,Z2021,Z2803⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3854,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u92 (R Z1441 u76 76) 92),(R u44 (R u42 Z2238 42) 44),(R u121 Z2936 121)⟩,⟨⟨Z747,Z3944,Z747,Z747⟩,Z1589,Z2420,(R u121 Z3143 121)⟩,⟨⟨(R Z957 u20 20),(R Z4021 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1817,Z2644,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1044 21),Z4043,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1898 101),Z2681⟩,⟨⟨Z309,Z3715,Z309,Z309⟩,⟨Z1235,Z4125,Z1235,Z1235⟩,Z2057,Z2852⟩,⟨⟨(R Z559 u76 76),Z3884,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1510,(R u42 Z2335 42),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z783,Z3967,Z783,Z783⟩,(R u92 Z1638 92),Z2470,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1083 21),Z4060,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z3778,Z405,Z405⟩,⟨(R Z1312 u28 28),Z4141,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u42 Z2126 42),Z2893⟩,⟨⟨Z651,Z3914,Z651,Z651⟩,Z1541,Z2371,(R u57 Z3015 57)⟩,⟨⟨Z819,Z3986,Z819,Z819⟩,(R u42 Z1726 42),Z2557,Z3261⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1145 21),Z4077,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u101 Z1985 101),Z2776⟩,⟨⟨Z465,Z3826,Z465,Z465⟩,⟨Z1384,Z4158,Z1384,Z1384⟩,(R Z2221 u108 108),(R u57 Z2924 57)⟩,⟨⟨Z700,(R Z3931 u76 76),Z700,Z700⟩,Z1561,Z2401,(R u92 Z3093 92)⟩,⟨⟨Z921,Z4009,Z921,Z921⟩,Z1796,Z2594,Z3304⟩⟩,⟨⟨⟨Z179,Z3632,Z179,Z179⟩,⟨Z1196,Z4098,Z1196,Z1196⟩,Z2028,Z2812⟩,⟨⟨Z515,Z3861,Z515,Z515⟩,(R u21 Z1461 21),(R u44 Z2243 44),(R u121 Z2940 121)⟩,⟨⟨Z752,Z3948,Z752,Z752⟩,Z1598,Z2426,Z3158⟩,⟨⟨Z972,(R Z4026 u20 20),Z972,Z972⟩,Z1850,Z2648,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3447,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1062 85),Z4047,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1906 37),Z2685⟩,⟨⟨(R Z348 u69 69),Z3735,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 Z1248 57),Z4129,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 (R u42 Z2067 42) 57),Z2856⟩,⟨⟨(R u44 Z572 44),Z3896,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1514,(R u42 Z2342 42),(R u121 Z2977 121)⟩,⟨⟨Z789,Z3972,Z789,Z789⟩,(R u92 Z1649 92),Z2477,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1107 85),Z4064,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3784,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1339,Z4146,Z1339,Z1339⟩,(R u42 Z2135 42),Z2907⟩,⟨⟨(R Z665 u69 69),(R Z3918 u76 76),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,(R Z2380 u106 106),(R u121 Z3029 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3992,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1735,Z2565,Z3292⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1158 85),Z4083,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1996 101),Z2792⟩,⟨⟨Z473,Z3830,Z473,Z473⟩,⟨(R u92 Z1424 92),Z4162,(R u92 Z1424 92),(R u92 Z1424 92)⟩,(R u44 (R u42 Z2227 42) 44),(R u57 Z2928 57)⟩,⟨⟨Z719,(R Z3935 u76 76),Z719,Z719⟩,Z1569,Z2411,(R u57 Z3106 57)⟩,⟨⟨Z925,Z4013,Z925,Z925⟩,Z1800,Z2619,Z3308⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3645,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1214,Z4102,Z1214,Z1214⟩,Z2042,Z2823⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,(R u85 Z1481 85),Z2299,(R u121 Z2944 121)⟩,⟨⟨Z762,Z3953,Z762,Z762⟩,Z1602,Z2432,(R Z3182 u64 64)⟩,⟨⟨Z983,(R Z4030 u20 20),Z983,Z983⟩,Z1867,Z2653,Z3333⟩⟩⟩,⟨⟨⟨⟨Z35,Z3460,Z35,Z35⟩,⟨(R u85 Z1068 85),Z4051,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1911 37),Z2689⟩,⟨⟨Z378,Z3756,Z378,Z378⟩,⟨(R u121 Z1271 121),Z4133,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2106 121),Z2872⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,Z1519,(R u42 Z2348 42),(R u57 Z3000 57)⟩,⟨⟨Z796,Z3978,Z796,Z796⟩,(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3240⟩⟩,⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨Z1129,Z4069,Z1129,Z1129⟩,(R u37 Z1960 37),Z2753⟩,⟨⟨(R u65 Z446 65),Z3792,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1364 u28 28),Z4150,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2196,Z2911⟩,⟨⟨(R Z670 u69 69),(R (R Z3922 u20 20) u76 76),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1549,Z2388,(R u121 Z3039 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3998,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1757,Z2579,Z3296⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R u85 Z1168 85),Z4087,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2009,Z2796⟩,⟨⟨(R u42 Z479 42),Z3837,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u92 Z1431 92),Z4166,(R u92 Z1431 92),(R u92 Z1431 92)⟩,(R u44 (R u42 Z2234 42) 44),(R u121 Z2932 121)⟩,⟨⟨Z723,(R Z3939 u76 76),Z723,Z723⟩,Z1583,Z2415,(R u57 Z3118 57)⟩,⟨⟨Z934,(R Z4017 u20 20),Z934,Z934⟩,Z1810,Z2639,Z3314⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3666,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1220,Z4107,Z1220,Z1220⟩,Z2046,Z2838⟩,⟨⟨Z532,Z3876,Z532,Z532⟩,(R u85 Z1490 85),(R u101 Z2311 101),(R u57 Z2948 57)⟩,⟨⟨Z773,Z3958,Z773,Z773⟩,Z1620,(R u44 Z2440 44),Z3200⟩,⟨⟨(R u92 Z1020 92),Z4034,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2672 u20 20),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3432,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u92 Z1033 92),Z4040,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u101 Z1894 101),Z2678⟩,⟨⟨(R Z297 u69 69),Z3708,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1228,Z4112,Z1228,Z1228⟩,Z2052,Z2849⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,Z1503,Z2325,(R u57 Z2953 57)⟩,⟨⟨Z779,Z3964,Z779,Z779⟩,(R (R Z1631 u28 28) u64 64),Z2464,Z3208⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1078 21),Z4057,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1934 101),Z2695⟩,⟨⟨Z402,Z3764,Z402,Z402⟩,⟨(R Z1309 u28 28),Z4138,(R Z1309 u28 28),(R Z1309 u28 28)⟩,(R u44 (R u42 Z2121 42) 44),(R Z2885 u64 64)⟩,⟨⟨Z645,Z3909,Z645,Z645⟩,Z1533,Z2365,(R u57 Z3012 57)⟩,⟨⟨Z812,Z3983,Z812,Z812⟩,(R u101 (R u65 Z1703 65) 101),Z2537,Z3258⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3568,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1141 21),Z4074,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1972 37),Z2768⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨(R u92 Z1372 92),Z4155,(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R Z2218 u108 108),(R u57 Z2921 57)⟩,⟨⟨Z694,(R Z3927 u76 76),Z694,Z694⟩,Z1558,Z2394,(R u92 Z3085 92)⟩,⟨⟨(R Z904 u20 20),Z4004,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1782,Z2591,Z3301⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3618,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1182,Z4095,Z1182,Z1182⟩,Z2023,Z2804⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3858,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u92 (R Z1443 u76 76) 92),(R u44 (R u42 Z2239 42) 44),(R u121 Z2937 121)⟩,⟨⟨Z748,Z3945,Z748,Z748⟩,Z1592,Z2421,(R u121 Z3144 121)⟩,⟨⟨(R Z959 u20 20),(R Z4022 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1818,Z2645,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4044,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1901 101),Z2682⟩,⟨⟨Z331,Z3719,Z331,Z331⟩,⟨(R u57 Z1239 57),Z4126,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2060,Z2853⟩,⟨⟨(R Z562 u76 76),Z3885,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1511,Z2339,(R u121 Z2973 121)⟩,⟨⟨Z785,Z3968,Z785,Z785⟩,(R u92 Z1639 92),Z2471,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1085 21),Z4061,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3780,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1314 u28 28),Z4143,(R Z1314 u28 28),(R Z1314 u28 28)⟩,(R u44 (R u42 Z2128 42) 44),Z2897⟩,⟨⟨Z654,Z3915,Z654,Z654⟩,Z1542,Z2375,(R u121 Z3026 121)⟩,⟨⟨Z823,Z3987,Z823,Z823⟩,(R u42 Z1727 42),Z2560,Z3262⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z4078,Z1154,Z1154⟩,(R u101 Z1986 101),Z2778⟩,⟨⟨(R u42 Z469 42),Z3827,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1393,Z4159,Z1393,Z1393⟩,(R u44 (R u42 Z2224 42) 44),(R u57 Z2925 57)⟩,⟨⟨Z709,(R Z3932 u76 76),Z709,Z709⟩,Z1562,Z2402,(R u92 Z3096 92)⟩,⟨⟨Z922,Z4010,Z922,Z922⟩,Z1797,Z2615,Z3305⟩⟩,⟨⟨⟨Z180,Z3639,Z180,Z180⟩,⟨Z1197,Z4099,Z1197,Z1197⟩,Z2030,Z2813⟩,⟨⟨Z518,Z3862,Z518,Z518⟩,(R u21 Z1467 21),Z2276,(R u121 Z2941 121)⟩,⟨⟨Z753,Z3949,Z753,Z753⟩,Z1599,Z2427,(R Z3179 u64 64)⟩,⟨⟨Z980,(R Z4027 u20 20),Z980,Z980⟩,Z1851,Z2649,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1064 85),Z4048,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1907 37),Z2686⟩,⟨⟨(R Z349 u69 69),Z3746,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 Z1251 57),Z4130,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u57 (R u42 Z2070 42) 57),Z2858⟩,⟨⟨(R u44 Z574 44),Z3899,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1515,Z2345,(R u121 Z2979 121)⟩,⟨⟨Z791,Z3974,Z791,Z791⟩,(R u92 Z1651 92),(R Z2482 u108 108),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1109 85),Z4065,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1957,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3786,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z4147,Z1341,Z1341⟩,(R u42 Z2142 42),Z2908⟩,⟨⟨(R Z666 u69 69),(R Z3919 u76 76),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,(R Z2381 u106 106),(R u121 Z3036 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z3993,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1750,Z2566,Z3293⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1159 85),Z4084,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1997 101),Z2793⟩,⟨⟨(R u42 Z474 42),Z3832,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u92 Z1425 92),Z4163,(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R u44 Z2230 44),(R u57 Z2929 57)⟩,⟨⟨Z720,(R Z3936 u76 76),Z720,Z720⟩,Z1571,Z2412,(R u57 Z3111 57)⟩,⟨⟨Z927,Z4014,Z927,Z927⟩,Z1801,Z2620,Z3309⟩⟩,⟨⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z1215,Z4104,Z1215,Z1215⟩,Z2043,Z2824⟩,⟨⟨Z528,Z3873,Z528,Z528⟩,(R u85 Z1482 85),(R u101 Z2304 101),(R u121 Z2945 121)⟩,⟨⟨Z767,Z3954,Z767,Z767⟩,Z1604,Z2435,Z3183⟩,⟨⟨Z986,(R Z4031 u20 20),Z986,Z986⟩,(R Z1868 u108 108),Z2658,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1069 85),Z4052,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1912 37),Z2690⟩,⟨⟨Z379,Z3758,Z379,Z379⟩,⟨(R u121 Z1274 121),Z4134,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2109 121),(R Z2880 u64 64)⟩,⟨⟨Z621,Z3904,Z621,Z621⟩,Z1520,Z2349,(R u57 Z3001 57)⟩,⟨⟨Z797,Z3979,Z797,Z797⟩,(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3242⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1130 21),Z4070,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1961 37),Z2764⟩,⟨⟨(R u65 Z447 65),Z3797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1365 u28 28),Z4151,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2207,(R u57 Z2914 57)⟩,⟨⟨Z671,(R Z3923 u76 76),Z671,Z671⟩,Z1552,Z2389,(R u121 Z3040 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3999,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1760 u106 106),Z2586,Z3297⟩⟩,⟨⟨⟨Z146,Z3614,Z146,Z146⟩,⟨(R u85 Z1169 85),Z4089,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2011,Z2797⟩,⟨⟨Z491,Z3839,Z491,Z491⟩,⟨(R u92 Z1433 92),Z4167,(R u92 Z1433 92),(R u92 Z1433 92)⟩,(R u44 (R u42 Z2235 42) 44),(R u121 Z2933 121)⟩,⟨⟨Z724,Z3940,Z724,Z724⟩,Z1585,Z2416,(R u121 Z3132 121)⟩,⟨⟨Z936,(R Z4018 u20 20),Z936,Z936⟩,Z1811,Z2641,Z3317⟩⟩,⟨⟨⟨Z284,Z3668,Z284,Z284⟩,⟨Z1221,Z4108,Z1221,Z1221⟩,Z2048,Z2839⟩,⟨⟨Z534,Z3877,Z534,Z534⟩,(R u85 Z1493 85),(R u101 Z2313 101),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z774,Z3959,Z774,Z774⟩,(R Z1627 u28 28),(R u44 Z2446 44),Z3204⟩,⟨⟨(R u92 Z1023 92),Z4035,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u101 Z1889 101),Z2674,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1035 92),Z4041,(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u101 Z1895 101),Z2679⟩,⟨⟨(R Z298 u69 69),Z3710,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1229,Z4113,Z1229,Z1229⟩,Z2054,Z2850⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,Z1504,Z2329,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z780,Z3965,Z780,Z780⟩,(R (R Z1632 u28 28) u64 64),Z2465,Z3209⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1080 21),Z4058,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1935 101),Z2696⟩,⟨⟨Z403,Z3775,Z403,Z403⟩,⟨(R Z1310 u28 28),Z4139,(R Z1310 u28 28),(R Z1310 u28 28)⟩,(R u42 Z2122 42),Z2887⟩,⟨⟨Z647,Z3911,Z647,Z647⟩,Z1536,Z2369,(R u57 Z3013 57)⟩,⟨⟨Z813,Z3984,Z813,Z813⟩,(R u101 (R u65 Z1704 65) 101),Z2541,Z3259⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3569,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1142 21),Z4075,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1973 37),Z2770⟩,⟨⟨Z462,Z3823,Z462,Z462⟩,⟨(R u92 Z1373 92),Z4156,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R Z2219 u108 108),(R u57 Z2922 57)⟩,⟨⟨Z697,(R Z3928 u76 76),Z697,Z697⟩,Z1559,Z2398,(R u92 Z3087 92)⟩,⟨⟨(R Z905 u20 20),Z4007,(R Z905 u20 20),(R Z905 u20 20)⟩,Z1785,Z2592,Z3302⟩⟩,⟨⟨⟨Z174,Z3619,Z174,Z174⟩,⟨Z1190,Z4096,Z1190,Z1190⟩,Z2025,Z2806⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3859,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u21 Z1449 21),(R u44 Z2241 44),(R u121 Z2938 121)⟩,⟨⟨Z749,Z3946,Z749,Z749⟩,Z1595,Z2424,(R u121 Z3150 121)⟩,⟨⟨Z969,(R Z4024 u20 20),Z969,Z969⟩,Z1845,Z2646,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1060 85),Z4045,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2683⟩,⟨⟨Z334,Z3722,Z334,Z334⟩,⟨(R u57 Z1242 57),Z4127,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2061,Z2854⟩,⟨⟨(R Z563 u76 76),Z3886,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1512,(R u42 Z2340 42),(R u121 Z2974 121)⟩,⟨⟨Z787,Z3969,Z787,Z787⟩,(R u92 Z1643 92),Z2475,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1104 85),Z4062,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3782,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1325 92),Z4144,(R u92 Z1325 92),(R u92 Z1325 92)⟩,(R u44 (R u42 Z2130 42) 44),Z2901⟩,⟨⟨Z657,Z3916,Z657,Z657⟩,Z1543,(R Z2377 u106 106),(R u121 Z3027 121)⟩,⟨⟨(R Z824 u76 76),Z3988,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u42 Z1729 42),Z2562,Z3263⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1156 85),Z4079,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1987 101),Z2790⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨(R u92 Z1421 92),Z4160,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u44 (R u42 Z2225 42) 44),(R u57 Z2926 57)⟩,⟨⟨Z710,(R Z3933 u76 76),Z710,Z710⟩,Z1563,Z2404,(R Z3099 u108 108)⟩,⟨⟨Z923,Z4011,Z923,Z923⟩,Z1798,Z2616,Z3306⟩⟩,⟨⟨⟨Z183,Z3642,Z183,Z183⟩,⟨Z1202,Z4100,Z1202,Z1202⟩,Z2031,Z2814⟩,⟨⟨Z520,Z3864,Z520,Z520⟩,Z1470,(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨⟨Z756,Z3951,Z756,Z756⟩,Z1600,Z2428,(R Z3180 u64 64)⟩,⟨⟨Z981,(R Z4028 u20 20),Z981,Z981⟩,(R Z1865 u108 108),Z2650,Z3329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3454,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1065 85),Z4049,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1908 37),Z2687⟩,⟨⟨(R Z352 u69 69),Z3747,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 Z1265 121),Z4131,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 (R u42 Z2074 42) 57),Z2859⟩,⟨⟨(R u44 Z578 44),(R Z3900 u20 20),(R u44 Z578 44),(R u44 Z578 44)⟩,Z1516,(R u42 Z2346 42),(R u121 Z2981 121)⟩,⟨⟨Z793,Z3976,Z793,Z793⟩,Z1659,(R Z2483 u108 108),Z3237⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1111 85),Z4066,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1958,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3787,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1362 u28 28),Z4148,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2170,Z2909⟩,⟨⟨(R Z668 u69 69),(R Z3920 u76 76),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1547,Z2382,(R u121 Z3037 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z3994,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1751,Z2567,Z3294⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1166 85),Z4085,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1998 101),Z2794⟩,⟨⟨(R u42 Z475 42),Z3833,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u92 Z1427 92),Z4164,(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R u44 Z2232 44),(R u121 Z2930 121)⟩,⟨⟨Z721,(R Z3937 u76 76),Z721,Z721⟩,Z1572,Z2413,(R u57 Z3112 57)⟩,⟨⟨Z929,Z4015,Z929,Z929⟩,Z1808,Z2626,Z3310⟩⟩,⟨⟨⟨Z261,Z3663,Z261,Z261⟩,⟨Z1217,Z4105,Z1217,Z1217⟩,Z2044,Z2829⟩,⟨⟨Z529,Z3874,Z529,Z529⟩,(R u85 Z1487 85),(R u101 Z2307 101),Z2946⟩,⟨⟨Z771,Z3955,Z771,Z771⟩,Z1606,(R u44 Z2436 44),(R Z3184 u64 64)⟩,⟨⟨Z988,(R Z4032 u20 20),Z988,Z988⟩,(R Z1869 u108 108),Z2659,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1073 85),Z4053,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1913 37),Z2691⟩,⟨⟨Z396,Z3759,Z396,Z396⟩,⟨(R u121 Z1277 121),Z4135,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2112 u106 106),(R Z2881 u64 64)⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,Z1525,Z2353,(R u57 Z3003 57)⟩,⟨⟨Z805,Z3980,Z805,Z805⟩,(R u37 (R u1 Z1678 1) 37),Z2488,Z3245⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1131 21),Z4071,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1969 37),Z2765⟩,⟨⟨(R u65 Z449 65),Z3799,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1366 u28 28),Z4152,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2211,(R u57 Z2915 57)⟩,⟨⟨Z681,(R Z3924 u76 76),Z681,Z681⟩,Z1553,Z2390,(R u121 Z3041 121)⟩,⟨⟨Z883,Z4000,Z883,Z883⟩,(R Z1762 u106 106),Z2588,Z3298⟩⟩,⟨⟨⟨Z150,Z3615,Z150,Z150⟩,⟨(R u85 Z1170 85),Z4090,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2017,Z2799⟩,⟨⟨Z502,Z3840,Z502,Z502⟩,(R u92 Z1435 92),(R u44 (R u42 Z2236 42) 44),(R u121 Z2934 121)⟩,⟨⟨Z728,Z3942,Z728,Z728⟩,Z1586,Z2417,(R u121 Z3137 121)⟩,⟨⟨Z954,(R Z4019 u20 20),Z954,Z954⟩,Z1813,Z2642,Z3318⟩⟩,⟨⟨⟨Z285,Z3670,Z285,Z285⟩,⟨Z1223,Z4109,Z1223,Z1223⟩,Z2049,Z2840⟩,⟨⟨Z551,Z3878,Z551,Z551⟩,Z1496,(R u101 Z2316 101),(R u57 Z2950 57)⟩,⟨⟨Z775,Z3960,Z775,Z775⟩,(R (R Z1628 u28 28) u64 64),(R u44 Z2448 44),Z3205⟩,⟨⟨(R u92 Z1026 92),Z4036,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u101 Z1890 101),Z2675,Z3395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
