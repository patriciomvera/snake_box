import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2686332 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3691405331) (lf 136903762043081) (lf 3178845)) (node (lf 927828394321764486) (lf 139100906021045) (lf 57731273252903) (lf 138548666662936)) (node (lf 32437673631771) (lf 47833655336967) (lf 2056419) (lf 16912810108)) (node (lf 10773348923200854310916) (lf 123709085573265) (lf 7584096321) (lf 136354475212896))) (node (node (lf 10000343173) (lf 846776247694688404) (lf 1126021967331868826) (lf 3482023)) (node (lf 7748434236364146507923) (lf 4228309023) (lf 66527500755017) (lf 13087522846)) (node (lf 103914654638235) (lf 57729259986953) (lf 8121147447) (lf 117659958689846)) (node (lf 127004935774343) (lf 51132995625029) (lf 3473689) (lf 127004935774343))) (node (node (lf 10134560903) (lf 16711688375) (lf 123710025162911) (lf 3441023)) (node (lf 6641530511650192507012) (lf 869299194305052832) (lf 1117020816129196200) (lf 13422362659)) (node (lf 1318945) (lf 1679555) (lf 136905708339416) (lf 12885778496)) (node (lf 10994736881380318609442) (lf 103367511432038939215052822) (lf 3473717) (lf 10994736881380318609442))) (node (node (lf 110512261111941) (lf 4228358203) (lf 57731139264549) (lf 10939990040)) (node (lf 47832446984199) (lf 97926681079912863791333380) (lf 7584211047) (lf 16912449571)) (node (lf 123705863938193) (lf 1695823) (lf 1024121) (lf 126457259802696)) (node (lf 4228243495) (lf 66526426882133) (lf 3490121) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 6863008549520194945170) (lf 136903762026697) (lf 3195235)) (node (lf 7674638247921714299016) (lf 139101174472861) (lf 108203214755541699262988326) (lf 98966515908636)) (node (lf 102815008792731) (lf 127007486189767) (lf 1126035161941164210) (lf 109963242962996)) (node (lf 125905424130181) (lf 941365585509941392) (lf 3227907) (lf 15301738596))) (node (node (lf 13221601413) (lf 11437512784544503578646) (lf 68725718556701) (lf 3539315)) (node (lf 46731190542357) (lf 106115691372703) (lf 66528037642313) (lf 125354929586206)) (node (lf 846763051944411276) (lf 99135754527527676485861384) (lf 7986798679) (lf 12214689846)) (node (lf 8486322021408760414342) (lf 102762974708232082422267924) (lf 3490079) (lf 8486322021408760414342))) (node (node (lf 13745036271623) (lf 12953493657) (lf 6510321697) (lf 10939924496)) (node (lf 7822230220957885309060) (lf 811075) (lf 1941739) (lf 14362001443)) (node (lf 35736342749209) (lf 1794243) (lf 1135045110511911098) (lf 138551351017536)) (node (lf 1532067) (lf 122609976631495) (lf 3408183) (lf 1532067))) (node (node (lf 7379454317793767399556) (lf 12685107355) (lf 107598678076773038304280644) (lf 105563317338136)) (node (lf 118208171532423) (lf 117111478853765) (lf 131407344681134) (lf 1376323)) (node (lf 7084274890716363292816) (lf 14027448519) (lf 991345) (lf 117661971955796)) (node (lf 12819226791) (lf 66526426882073) (lf 3293515) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 11363464594523139899412) (lf 136904298930329) (lf 3539301)) (node (lf 10134659219) (lf 7084401006900703232156) (lf 9076843046387410583718) (lf 123155772080156)) (node (lf 120409073868947) (lf 127007083520135) (lf 8389566549) (lf 12080472116)) (node (lf 8412490009117514285188) (lf 5839151123) (lf 3350935) (lf 917611))) (node (node (lf 7231862348606289805445) (lf 12819292327) (lf 6376087639) (lf 3449251)) (node (lf 46732801122309) (lf 1581121) (lf 136904835915945) (lf 1376419)) (node (lf 86441664369572614550798358) (lf 128107132035269) (lf 16712130775) (lf 12885450816)) (node (lf 11342766217) (lf 972894631594852500) (lf 3309863) (lf 11342766217))) (node (node (lf 40133852274697) (lf 16711590041) (lf 123709957996704) (lf 109960827043856)) (node (lf 47830433718291) (lf 1859779) (lf 1941613) (lf 15435874339)) (node (lf 88521357631641) (lf 6241755205) (lf 139105000063164) (lf 1597547)) (node (lf 12685025453) (lf 8191327264458147414166) (lf 3350935) (lf 12685025453))) (node (node (lf 918828892453732493) (lf 1548349) (lf 130307766132933) (lf 117657945423896)) (node (lf 7896026202252887867526) (lf 125908377182341) (lf 974899) (lf 14362673238)) (node (lf 811043) (lf 14966972615) (lf 925761) (lf 136353669906516)) (node (lf 106114751783081) (lf 66526963769369) (lf 3473749) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 11363716799950764670996) (lf 8255152219) (lf 3457383)) (node (lf 10403111059) (lf 34638576148511) (lf 66527500755045) (lf 11275583518)) (node (lf 981886983952621714) (lf 7896134315035445444742) (lf 7852433461) (lf 105565330604086)) (node (lf 10846928735012479320070) (lf 14698602707) (lf 3326217) (lf 16913358972))) (node (node (lf 4764803079) (lf 12282405033) (lf 6376054815) (lf 3219847)) (node (lf 117108257235077) (lf 12953575585) (lf 128108474212521) (lf 12215148598)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 16577650871) (lf 117660629778496)) (node (lf 15637749925) (lf 52232641372183) (lf 3260715) (lf 15637749925))) (node (node (lf 110511187370119) (lf 16711491737) (lf 106993846205060452603936802) (lf 136349106503696)) (node (lf 47830433718279) (lf 55531042054213) (lf 139104127590573) (lf 917539)) (node (lf 123705863954585) (lf 15906480325) (lf 1007711) (lf 16644595832)) (node (lf 15906218149) (lf 9076798001593970114710) (lf 3227975) (lf 15906218149))) (node (node (lf 96216999387271) (lf 33538661785629) (lf 1044961022799544484) (lf 10201423896)) (node (lf 10330573015638421454856) (lf 1630279) (lf 111830139851395718072385586) (lf 1376363)) (node (lf 1859747) (lf 14966972559) (lf 8389599297) (lf 14362214486)) (node (lf 106114751733905) (lf 136903762043093) (lf 3408215) (lf 106114751733905))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 123709622493385) (lf 3277149)) (node (lf 927837191354310790) (lf 139100906021021) (lf 56631493189671) (lf 86871887822876)) (node (lf 50029859676187) (lf 56630687883271) (lf 2056403) (lf 100067638165556)) (node (lf 99517413531813) (lf 123709085556937) (lf 3162371) (lf 138553498501216))) (node (node (lf 13221568645) (lf 1499191) (lf 51133398294557) (lf 3359091)) (node (lf 1220629) (lf 106115691405495) (lf 66528037642341) (lf 109961766567966)) (node (lf 103914654638229) (lf 99135754527527676485877828) (lf 974951) (lf 123157516910646)) (node (lf 127005875364007) (lf 102762974726248130400632900) (lf 3490073) (lf 127005875364007))) (node (node (lf 11208417415) (lf 12282306713) (lf 123710025097375) (lf 3539327)) (node (lf 7822122132367603810436) (lf 565315) (lf 893035) (lf 13423108168)) (node (lf 18144022470681) (lf 1794253) (lf 2056315) (lf 15772155968)) (node (lf 1433773) (lf 122610110881991) (lf 3506485) (lf 1433773))) (node (node (lf 110512261243017) (lf 4094124083) (lf 55531981545509) (lf 11275534360)) (node (lf 118207768879239) (lf 117111747322053) (lf 62129856897103) (lf 12080971828)) (node (lf 123708011454621) (lf 5436465223) (lf 1024113) (lf 13422649416)) (node (lf 7449468967) (lf 48934106603545) (lf 3162443) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 1482805) (lf 119311307448473) (lf 3375461)) (node (lf 7674638256168252850312) (lf 139100905971885) (lf 108203214782563847118569510) (lf 105563585773596)) (node (lf 120407194837147) (lf 113812943986823) (lf 8121131109) (lf 116560312827956)) (node (lf 125906229502117) (lf 5839167571) (lf 3252619) (lf 136354743648356))) (node (node (lf 11074183301) (lf 11437512780695877238806) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 46730922074117) (lf 106115691307167) (lf 136904835916005) (lf 10604118046)) (node (lf 846764701413179532) (lf 114912455614661) (lf 7986798647) (lf 12214730806)) (node (lf 8486322024707295297670) (lf 102762974726248130400518164) (lf 3178789) (lf 8486322024707295297670))) (node (node (lf 40133852209159) (lf 16711688373) (lf 123710025179297) (lf 11275468816)) (node (lf 1237015) (lf 1614019) (lf 1958123) (lf 14362632278)) (node (lf 18143888220177) (lf 1053962173398220994) (lf 2072701) (lf 14228676692)) (node (lf 1053944579064430754) (lf 122609976533143) (lf 3506487) (lf 1053944579064430754))) (node (node (lf 95118293049477) (lf 12550824091) (lf 107598678076773038304280612) (lf 13087473688)) (node (lf 118209782210711) (lf 125907571875973) (lf 958547) (lf 1597608)) (node (lf 303139) (lf 14966989007) (lf 991329) (lf 126458065109076)) (node (lf 16040452263) (lf 66526426865737) (lf 3342667) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 11363716799950764785700) (lf 9150562459341049888920) (lf 3359079)) (node (lf 10403094675) (lf 1564735) (lf 9076870067985174806694) (lf 10469900316)) (node (lf 837756402579759250) (lf 127008023109831) (lf 8389566517) (lf 12080513076)) (node (lf 1368103) (lf 14430150867) (lf 3416479) (lf 1925232))) (node (node (lf 1105927) (lf 12282290327) (lf 52232909938719) (lf 3506553)) (node (lf 117108257235091) (lf 35738356260897) (lf 128108608430249) (lf 12080021539)) (node (lf 86441664369572614550765582) (lf 8560262142083443769540) (lf 16712130743) (lf 13087801408)) (node (lf 15637749927) (lf 117112082825364) (lf 3162411) (lf 15637749927))) (node (node (lf 9740205138888510980100) (lf 12953395353) (lf 1013431976446263456) (lf 9664552976)) (node (lf 30238650343447) (lf 1613893) (lf 62129722662989) (lf 15436374118)) (node (lf 106113677910173) (lf 7315628109) (lf 16980590780) (lf 917571)) (node (lf 15906250925) (lf 9076798002144061571222) (lf 3178821) (lf 15906250925))) (node (node (lf 918828892453707908) (lf 68723570860085) (lf 130307497435301) (lf 123155503644696)) (node (lf 1253401) (lf 7822338331541218279556) (lf 811091) (lf 15033761888)) (node (lf 1351843) (lf 16040714439) (lf 794689) (lf 123159664394326)) (node (lf 106114751783057) (lf 66526426767385) (lf 3490133) (lf 106114751783057)))) (node (node (node (lf 2483101701) (lf 12685058213) (lf 6376087635) (lf 3539303)) (node (lf 14161207443) (lf 4228341815) (lf 57731273498697) (lf 98966650126366)) (node (lf 1286173) (lf 8486430125394151096454) (lf 2023543) (lf 13087719478)) (node (lf 10847144907794593103878) (lf 14430134419) (lf 3490067) (lf 16643981424))) (node (node (lf 2617434119) (lf 16711606453) (lf 123710025195735) (lf 3416479)) (node (lf 117110136316053) (lf 12953559217) (lf 136904835670185) (lf 12885426211)) (node (lf 8191210140627843104910) (lf 8560262142083443753096) (lf 2039929) (lf 123158187999296)) (node (lf 15637815465) (lf 103366625961301253300994070) (lf 3309867) (lf 15637815465))) (node (node (lf 110512261111943) (lf 864791196094234776) (lf 15504023779) (lf 85772107743256)) (node (lf 47832447000599) (lf 46734143692805) (lf 139104127393965) (lf 1335408)) (node (lf 123705863954577) (lf 13758931085) (lf 778303) (lf 116561655005256)) (node (lf 12684992653) (lf 1777753) (lf 3375433) (lf 12684992653))) (node (node (lf 96217938927759) (lf 68723570810925) (lf 1062975421309026468) (lf 15771828248)) (node (lf 10330573015638421438472) (lf 47834058006599) (lf 2056439) (lf 1925288)) (node (lf 1351717) (lf 1712209) (lf 8389533761) (lf 136353804124246)) (node (lf 864788446912544912) (lf 123709622509769) (lf 3473751) (lf 864788446912544912))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 136904298930389) (lf 3318163)) (node (lf 114910844690577) (lf 139101174472885) (lf 108203214782563847118798918) (lf 10940022812)) (node (lf 10404369013426501156891) (lf 98531217785703672605851654) (lf 2056371) (lf 105565196386356)) (node (lf 125905692598437) (lf 123709085556881) (lf 3187075) (lf 126459138850916))) (node (node (lf 10000375941) (lf 11437260579116744491030) (lf 53332555767837) (lf 3391859)) (node (lf 46730922074131) (lf 106115691405471) (lf 62129454227529) (lf 117658348077086)) (node (lf 846764701413228692) (lf 99135754527523827993837576) (lf 974935) (lf 125356540198966)) (node (lf 127005875298439) (lf 102762089264516544363790356) (lf 3522841) (lf 127005875298439))) (node (node (lf 13355901063) (lf 16711606441) (lf 1004422578034032798) (lf 85771570872336)) (node (lf 7822230220957885309074) (lf 581699) (lf 876643) (lf 14227767331)) (node (lf 18144022470673) (lf 1695939) (lf 16980599003) (lf 12885819456)) (node (lf 1532077) (lf 119311441649815) (lf 3522869) (lf 1532077))) (node (node (lf 7379454317793297612932) (lf 4228341787) (lf 57731139018789) (lf 98966247473176)) (node (lf 118208171532435) (lf 125907840344261) (lf 131407143362735) (lf 12215189558)) (node (lf 123708011454617) (lf 7449747535) (lf 1024097) (lf 13422690376)) (node (lf 11879702695) (lf 66526426882121) (lf 3244363) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 29140480991253) (lf 136904298930377) (lf 3391845)) (node (lf 7674638256168252833928) (lf 139100905971869) (lf 9076870068535266394310) (lf 13087506460)) (node (lf 120407194820755) (lf 127008023060679) (lf 8121131093) (lf 123157382692916)) (node (lf 125906229436549) (lf 6107603027) (lf 3293443) (lf 15435956326))) (node (node (lf 13221666949) (lf 11437512784544503480342) (lf 1826911) (lf 3375481)) (node (lf 46732801155093) (lf 864796144299262110) (lf 128108608659625) (lf 136350046027806)) (node (lf 1302559) (lf 119310502125765) (lf 7986667575) (lf 136351656640566)) (node (lf 11342766245) (lf 118761551708356) (lf 3227941) (lf 11342766245))) (node (node (lf 13745036271621) (lf 12148088985) (lf 123709958062288) (lf 105562780467216)) (node (lf 17044108140563) (lf 1630403) (lf 1925347) (lf 15033172003)) (node (lf 53328528777241) (lf 1679437) (lf 139105067180221) (lf 14362894422)) (node (lf 4094009381) (lf 135804653068439) (lf 3522871) (lf 4094009381))) (node (node (lf 112710479093893) (lf 16845856923) (lf 107598678058756990325784612) (lf 109961363914776)) (node (lf 118209782145159) (lf 125908377247941) (lf 958515) (lf 13423149128)) (node (lf 319523) (lf 16040730831) (lf 991297) (lf 15772319828)) (node (lf 16040583343) (lf 48933972287513) (lf 3375445) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 11363716799950764785684) (lf 1794139) (lf 3408231)) (node (lf 12013707411) (lf 35738356211743) (lf 1908841) (lf 136349911810076)) (node (lf 981886983952629915) (lf 127007486173319) (lf 7852564565) (lf 136351522422836)) (node (lf 56628540203047) (lf 14698586323) (lf 3547567) (lf 16643981419))) (node (node (lf 1543577607) (lf 9076653868811560468630) (lf 6376054863) (lf 3539321)) (node (lf 117108525670547) (lf 12953575613) (lf 136904835899593) (lf 12080930868)) (node (lf 88521357615255) (lf 7969930299079227113608) (lf 16577781975) (lf 109964048269376)) (node (lf 11879653541) (lf 118761551593620) (lf 3195179) (lf 11879653541))) (node (node (lf 84122371432583) (lf 16711688361) (lf 123709555343520) (lf 15771762704)) (node (lf 47830836387863) (lf 46734412161093) (lf 110016824881924623630434348) (lf 1335403)) (node (lf 123705863954589) (lf 14027432133) (lf 139105000063164) (lf 1597552)) (node (lf 12684992677) (lf 9076770979996205891734) (lf 3227973) (lf 12684992677))) (node (node (lf 25840603766799) (lf 35738221977629) (lf 1062977070778040516) (lf 125354526933016)) (node (lf 10330573015638421454868) (lf 8412634141899923931268) (lf 811059) (lf 15302197348)) (node (lf 1368227) (lf 13893165199) (lf 8389599345) (lf 125358687682646)) (node (lf 106114751766697) (lf 123709622509781) (lf 3539285) (lf 106114751766697)))) (node (node (node (lf 4630585349) (lf 12685058197) (lf 16846151899) (lf 3178861)) (node (lf 12013756563) (lf 34638307647519) (lf 66528037642343) (lf 100066161770526)) (node (lf 51131384602653) (lf 1646665) (lf 991351) (lf 109963377180726)) (node (lf 127005338443943) (lf 8043744303020015894674) (lf 3375385) (lf 16912449648))) (node (node (lf 4764917767) (lf 12953510057) (lf 123710025195679) (lf 3359103)) (node (lf 117108525670533) (lf 12953559201) (lf 1117020816129425608) (lf 12886237248)) (node (lf 8191210140627843072142) (lf 12175328519692063703106) (lf 13872496543863466164312) (lf 125357211287616)) (node (lf 15637749897) (lf 103367511432038939215151126) (lf 3375413) (lf 15637749897))) (node (node (lf 92918464454789) (lf 1116998272919437464) (lf 8634112179769926238370) (lf 86871619387416)) (node (lf 47832446984211) (lf 55531042086981) (lf 1067481769849749676) (lf 16643981347)) (node (lf 123708011454623) (lf 15906480269) (lf 8255168575) (lf 117661166649416)) (node (lf 15906349229) (lf 53332287348821) (lf 3408201) (lf 15906349229))) (node (node (lf 113810124955783) (lf 95509714830349899919622172) (lf 1892455) (lf 10201464856)) (node (lf 10805780631) (lf 56630151028807) (lf 2023651) (lf 1376368)) (node (lf 55528894341157) (lf 62127843385361) (lf 8121098337) (lf 126458870415456)) (node (lf 1466419) (lf 136904298930391) (lf 3490135) (lf 1466419))))) (node (node (node (node (lf 1335429) (lf 12550856883) (lf 123709622493337) (lf 3514795)) (node (lf 6493974569610265067656) (lf 139101174472877) (lf 108203214782563847118798886) (lf 11275567132)) (node (lf 87421711769747) (lf 118211393167559) (lf 1859795) (lf 13087703092)) (node (lf 99517145063557) (lf 123709085524113) (lf 3195139) (lf 15301697636))) (node (node (lf 11074117765) (lf 11437512784544503578662) (lf 51132995575837) (lf 3506547)) (node (lf 29139004497941) (lf 106115691372719) (lf 66527500738633) (lf 123155906297886)) (node (lf 846764701413228684) (lf 99135754527527676485877768) (lf 974903) (lf 126456051843126)) (node (lf 6715398561535624495238) (lf 102762974726248130400632852) (lf 3326235) (lf 6715398561535624495238))) (node (node (lf 1122313) (lf 12953493673) (lf 1843297) (lf 86871082516496)) (node (lf 7822230218758660702340) (lf 680003) (lf 1007723) (lf 14228414548)) (node (lf 18144022437905) (lf 1794255) (lf 16980598971) (lf 136352327729216)) (node (lf 1532079) (lf 135804250415255) (lf 3359031) (lf 1532079))) (node (node (lf 7379454317793767399558) (lf 12819341499) (lf 59930162274341) (lf 100065759117336)) (node (lf 118209782145171) (lf 125908377215173) (lf 131407344877774) (lf 12886278208)) (node (lf 123708011454609) (lf 6375989319) (lf 1024065) (lf 136352864600136)) (node (lf 16040468655) (lf 48934106505241) (lf 3260747) (lf 16040468655)))) (node (node (node (lf 1597575) (lf 33538661720085) (lf 123709622395033) (lf 3457381)) (node (lf 82814444134824463330082835) (lf 139100905906333) (lf 9076870068535266394278) (lf 109961632350236)) (node (lf 120409073901723) (lf 118210990497927) (lf 8121131061) (lf 126455917625396)) (node (lf 6641602578041397330052) (lf 5704933395) (lf 3326211) (lf 136354877866086))) (node (node (lf 13221798021) (lf 12282388647) (lf 6510338135) (lf 3408249)) (node (lf 46732801187861) (lf 860289795624386718) (lf 136904835915977) (lf 1376291)) (node (lf 52231030448159) (lf 128107132035271) (lf 16712130791) (lf 138550679928886)) (node (lf 11879653543) (lf 118761551708308) (lf 3211559) (lf 11879653543))) (node (node (lf 40133852209157) (lf 16711590057) (lf 123709958062240) (lf 13087408144)) (node (lf 30238247673875) (lf 1728707) (lf 2056427) (lf 15301640227)) (node (lf 53328528744465) (lf 6241787981) (lf 16980590828) (lf 15436636262)) (node (lf 7315234853) (lf 9076798002144061571270) (lf 3277117) (lf 7315234853))) (node (node (lf 918828891648401540) (lf 9224227824150620029082) (lf 130307766132963) (lf 116558433779736)) (node (lf 6715326495144419672198) (lf 125907840311429) (lf 974931) (lf 14228455508)) (node (lf 417827) (lf 14027448463) (lf 925793) (lf 14227996756)) (node (lf 8781505959783715618958) (lf 66526426865689) (lf 3391829) (lf 8781505959783715618958)))) (node (node (node (lf 1089541) (lf 11363716796102272647188) (lf 6376104027) (lf 3424615)) (node (lf 14161191059) (lf 4362592311) (lf 62129454243941) (lf 10940039198)) (node (lf 981886983818403986) (lf 127008023044231) (lf 7852564533) (lf 138550545711156)) (node (lf 56628540137479) (lf 14295916691) (lf 3383707) (lf 16644923512))) (node (node (lf 2617319431) (lf 12953510069) (lf 52232641437727) (lf 3187075)) (node (lf 117110136283283) (lf 12953575601) (lf 136904835899561) (lf 12214255651)) (node (lf 122606352326811) (lf 8560262138234951729288) (lf 16577781943) (lf 116561118134336)) (node (lf 11342749833) (lf 1761367) (lf 3244331) (lf 11342749833))) (node (node (lf 92918464454791) (lf 16711688345) (lf 6913040483) (lf 9664593936)) (node (lf 30238247673863) (lf 55530505183301) (lf 139104127590605) (lf 1925283)) (node (lf 106113677910169) (lf 15906513101) (lf 16980476092) (lf 16643981379)) (node (lf 11611185293) (lf 9076798002144061472918) (lf 3260741) (lf 11611185293))) (node (node (lf 43432789811215) (lf 68723839311925) (lf 1062977070778040484) (lf 126454038577176)) (node (lf 10330573011789929414664) (lf 8412670172895966150788) (lf 679987) (lf 15436415078)) (node (lf 1466531) (lf 16040845519) (lf 8389599329) (lf 126458199326806)) (node (lf 106114751766673) (lf 119311441764553) (lf 3359063) (lf 106114751766673)))) (node (node (node (lf 4630814725) (lf 12148056213) (lf 14698569883) (lf 3285391)) (node (lf 14161240211) (lf 4228309039) (lf 62129454243913) (lf 105563719991326)) (node (lf 88521223397525) (lf 40136939708425) (lf 8121147479) (lf 116560447045686)) (node (lf 127005875314855) (lf 1744981) (lf 3408153) (lf 138555109113976))) (node (node (lf 4765048839) (lf 12953510041) (lf 123710025162959) (lf 3383707)) (node (lf 117110136283269) (lf 12953460897) (lf 1049465172316979368) (lf 1597603)) (node (lf 8191210140077751713934) (lf 1695949) (lf 16712130777) (lf 126456722931776)) (node (lf 8560081976655523119240) (lf 103367511405016791359471638) (lf 3391797) (lf 8560081976655523119240))) (node (node (lf 110511187370117) (lf 1116992775226982552) (lf 1876069) (lf 10200834072)) (node (lf 47832447049751) (lf 55531042021381) (lf 1135037413930401964) (lf 16644333688)) (node (lf 123705863938201) (lf 1062963875027648652) (lf 14093861976347205419070) (lf 125357748158536)) (node (lf 15906218125) (lf 48934106603593) (lf 3457353) (lf 15906218125))) (node (node (lf 113811198828687) (lf 139101174472891) (lf 57731273482279) (lf 136349643374616)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 2023635) (lf 16644374648)) (node (lf 55528894275589) (lf 123709085573321) (lf 8121098305) (lf 15033303136)) (node (lf 3691421747) (lf 123709622509721) (lf 3539287) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e86393849d0e55 0x18323d1c38b0779 0x13bc1dd460d8c76 0x165c2fb83bb8782) (w 0x2b410a43c18b3a 0x17da277c1ff0a32 0x1e9e2ed87a58c7e 0x16743d4c63f0b8d)) (q (w 0x1eae0ff80f50452 0x16ac0c047ad815a 0x1ebe00085830b0a 0x1ec606d83e301e9) (w 0x47e08f80930225 0xd2a3d9c7a50b39 0xef23dac443087a 0xeba3dbc4f109ee))) (q (q (w 0x8a23dcc54f0a06 0x1ef606f87bb83fe 0xf5a0dbc1b70441 0xc1c1e8c3d109fe) (w 0x96437343d7887e 0x92437347bf8e8e 0xaac0e5424d849a 0x2ec1d742a5854a)) (q (w 0x1f0412887708f83 0x1c5412c86e28f83 0x17dc31f85ec8f87 0x1ab40ae87468f8b) (w 0x95c3df47c78f02 0x1f2412986fe8f93 0x55c35347bf8f7e 0x1f141d4415782ca)))) (q (q (q (w 0x165c31184f88f93 0x14bc25785408c47 0x186431085fa8f97 0x18663d485bc8bf7) (w 0x17ba3e6c4f308d9 0x12dc39e45ef8c76 0x11d23e7c6e70e8e 0x90c38c47d18972)) (q (w 0x94c37247d38dce 0xf523e9c7d3047e 0x95433f47d5861a 0x1f5e3df86630cd2) (w 0x93433182470cd1 0xb8e17183ac8fb3 0x72a3edc30f07a1 0x94c34c41f583ea))) (q (q (w 0x7fc10b47dd8d3e 0x86427682108fbf 0x1c1412986e28423 0x18142f44219849a) (w 0x9360e0833d0b76 0xeaa276c2850aa5 0x154a1d2c3a509d6 0x18ec31743ab84e2)) (q (w 0xa342a947e18b7e 0x1f962a381ca8fc7 0x523f3c63b0b7d 0x170a3acc6df0eb2) (w 0x85c3f4c5f30c0e 0x18842f847eb8752 0x15cc3eb47ed8c1e 0x17ce30385f28fdf))))) (q (q (q (q (w 0x1ce23f5c5190fd5 0x1a9a3f8c77302ca 0x155a0a8c15f02a2 0x18fc30946a789a2) (w 0x1fce2a284208c27 0xea23fac5710f35 0x16ec0e047f789ee 0x8a42c985c88b77)) (q (w 0x143c3ef81ff0b7e 0x1a8400a45938a42 0xc243ae46978d2e 0x14bc2a046a18626) (w 0x1fee12c86f08ff3 0x15023fec2e708f1 0x18ac2c444098812 0x11e40ec84de8fff))) (q (q (w 0xa2c0e5480188ea 0x1ffc2f2428b8502 0x17923ffc33d0002 0x135c23a48038c56) (w 0x201e26b8476900b 0x202629381ff044d 0xa0e141828f0395 0x282147c5910b1d)) (q (w 0x13cc2344205840a 0x164610385088b1f 0x172c2fec6070bf9 0x202614b88089017) (w 0x1cd2406c5450a11 0x1bc2407c73d05b2 0xfe42a0481184aa 0x205640583ba9027)))) (q (q (q (w 0x69a3dec52d0f79 0x8aa0d3c1e5035e 0x181c2f0480b9016 0x16962ca85a48bc3) (w 0x2344c0a90d11 0xb022c4c58b0b12 0x3d20f2c1e903ca 0x16542e641e98196)) (q (w 0x173605687de8b17 0x7022cac5950b89 0x179419e45b78b6e 0x16fc31d859e8b8b) (w 0x179630685dc8b7f 0x205e28c80ad042d 0x149c06982a10f59 0x9542b987449033))) (q (q (w 0x177e31085de9037 0x2b4344481d8b42 0x82604e82088d13 0x192a40dc56f1035) (w 0x136423b481f80a2 0x11e416983a89043 0x20962b786fc9047 0x17bc2cf481b9036)) (q (w 0x16142c18000904f 0x16163d285bc8b07 0x36c3d887b3077d 0xefa414c38b0a5a) (w 0x209c07a482b9016 0x5bc40b482d874e 0x42c1a5482f82d6 0x69e0ba81a69063)))))) (q (q (q (q (q (w 0x89611684f10449 0x792116c0d50d39 0x1b9a0a9c28902a6 0x160437344f1849e) (w 0x20ce17884788d3b 0x165e2cb85c70455 0x20aa2e3c2f10769 0xe4c1e9482b8a5a)) (q (w 0x9b41358508906b 0x20de30c821484db 0x4f409c83751061 0x11da09cc2cd0f6a) (w 0x182a1bac47906b2 0xf8c414460b8c7e 0xefc27984848c7f 0x404081824c8f6b))) (q (q (w 0x40e305863c8203 0xab2318c6310c81 0x1242156c1c3038a 0x18f629784ab08b6) (w 0xf3a320c43f079d 0xf52414c3990876 0x20c629c80e70736 0x112e1ec844b07a9)) (q (w 0x1f163d187c5074d 0x203c41cc5150751 0xdcc274483b8e7a 0x1e9e3d38324907b) (w 0x115241fc45b091d 0x1fb423448418706 0x185e31886168fdb 0x113a318c44108a5)))) (q (q (q (w 0x1d408048438876 0x4061bd845480eb 0x7ba307c6210c1d 0x1e94316462180f6) (w 0x20d61fa8834908b 0x211e3bc82ff0ec9 0xefc236860b0bed 0x17de22b82ff05b2)) (q (w 0x1152305c37d0651 0xa3c000484986ae 0x212e21d83d0851f 0x213617f84570911) (w 0x21322a8c5430aa1 0xf9c3b3484d8a52 0x2146216844e909f 0x214e143827f0395))) (q (q (w 0x1f1242ac45b0919 0x13843c747c58716 0x2166238854e90af 0xb8419e88030ba9) (w 0x153c280847a8bab 0x9c0eb81909007 0x5d40d4485b82e6 0x152626785488353)) (q (w 0xc6a273c4cb09cd 0xb4422e431b859a 0xc66166831888bb 0xbda1cec2cf0739) (w 0xb2c17942f78596 0xbd616582f485e7 0x6aa1ebc3fb07ad 0x132c27441ab82ea))))) (q (q (q (q (w 0x137626484dc89d3 0x64226fc4c909bd 0x5cc0c7419182e6 0x204e2988812831f) (w 0x20f2104c26b0411 0x130c26a426b8996 0x6660b681988997 0xb820cdc16d0335)) (q (w 0xb1418242e18586 0xc162628458858b 0x1f7a0c0c16b0301 0x14642e644598a1e) (w 0x173624d884c89ab 0x17da09cc1550271 0x5ac3d745f78a52 0x16362c680008f5f))) (q (q (w 0x23a000c5870001 0x16cc0e0408f8b36 0x166e2da81c08b0f 0xcf20e0c5b90381) (w 0x179c19e45b38bc6 0x16e62f4833c8b6b 0xc1219ec5eb0679 0x189427c43058c12)) (q (w 0x179e31484f88bc7 0x178a27cc62709f1 0x181c2d145e38c76 0x16a630385a88b47) (w 0x161a047c607011d 0x18dc2d945878c6e 0x631c80008b67 0xc122cdc6390b35)))) (q (q (q (w 0x18ac2d643058c72 0x176631585d88b5b 0x7022ebc61f0bad 0x187c2da41c18c3e) (w 0x1636302858c8b6b 0x169a2dcc6050b71 0x17442cc45a78ba2 0xd161a280148b33)) (q (w 0x52167c2cf0029 0x1d4400a42cb8596 0xb3616680148ba3 0x52168c2d10029) (w 0xd2400a43418682 0x17a637580148693 0x522f5c74b0029 0x1d5400a46058e66))) (q (q (w 0x18263a680148c0f 0x5230fc71b0029 0x19ac00a46258e9e 0x18a638380148c4f) (w 0x52315c64f0029 0x4c1a540158d1a 0x18de35f834a8027 0xd2a004c0090695)) (q (w 0x1b5c31b400f801e 0x11760bc845c8697 0x1742104c1770411 0x5e416845d18daa) (w 0xc160b8830485a3 0x17aa2f4c6b10bd1 0x1af430245eb8d8e 0x181e36d86068c0b))))))) (q (q (q (q (q (q (w 0x187a304c6cb0c11 0x1b4c312461f8d72 0x189e33086268c4b 0x18aa314c6b50c51) (w 0x1a1400a462b8c92 0x17de24d85f6802b 0x2400780130eb1 0x14dc24846378f2e)) (q (w 0x8a231dc19f0c73 0x7742a946498b16 0xd64281864f89ba 0x19ae3dc83af076a) (w 0x852342c2a10f79 0x10cc2dc468d8fc2 0x128c39545b9886e 0x12a43af46b58e4a))) (q (q (w 0xf843d146b98946 0x128c3c646bf8a3e 0x193c2a744998932 0x4c403a81328c9f) (w 0x1ffa03ac13300ee 0x85203bc38f071a 0x4c63f385ef0fee 0x155c2a981d30fc9)) (q (w 0x7dc0f981ca8267 0x1626067858883ef 0x8a2369c50307a9 0x1b5e06786d58402) (w 0x1ca0f4c14103d1 0x148c24246eb86b6 0xc343c7845709c2 0x4c302470785f2)))) (q (q (q (w 0x121238dc009001e 0x1b3a399c45709c2 0x11ae0b5817108d6 0x8a22c4c0d70b11) (w 0x3a43ed474b81a6 0x1d3e14982c08e9b 0x3a607280e90eb1 0x1d4616382c30745)) (q (w 0x130c2d9861d0995 0xf601e84888997 0xe9c1d282dd00ed 0xec01e461d8ea2) (w 0xf62d286348077 0x11a23a8c53d01f2 0x14142a9475588ae 0xa143efc2210fb7))) (q (q (w 0xd4e1a984688fcb 0xb2a3ffc4d10a9d 0x68c11a483d805e 0x20f60b9883c909b) (w 0x11a238dc7430e35 0xb3242ec4c3098a 0x3b41ea485f8026 0xca2430c539061e)) (q (w 0xeba431c5a10bbe 0x162c30d4865816e 0xe4c1fc83ae90cf 0xf64283849090d3) (w 0xc1c187885e90d7 0x4c007860690bf 0x2dc166486d8f26 0x1176266845c816f))))) (q (q (q (q (w 0x8e19c80230665 0xf42112c7a90449 0xeba076c30f01da 0x1a9219cc553043a) (w 0xdb427444cd81a6 0x21be1ac82f48d4b 0xd8e1b283630909 0x114a1b2c0990231)) (q (w 0x21ce221887186fe 0x1c0243ac5710df9 0x15a437e48778ac6 0x21ee2b0870090f3) (w 0x1bf243ec0af0d0d 0x220637a887f8946 0xc6a02cc059059d 0xf54441c3d306e2))) (q (q (w 0x1212442c5310736 0xb82271c4e305fa 0x1bf22c1c5830ba6 0x116c23a45d38952) (w 0xe4c1ea48878956 0x73e0e784ca9113 0x132e1dd85fb0909 0x1f122fdc3930759)) (q (w 0xb9c1d6488b8a4a 0x144305488d8806 0x1e9430987b48c17 0x223e2ed83268f6b) (w 0x11323f6c7ed0751 0x224e21f889186fe 0x105e20b841b074d 0x142220dc0db077d)))) (q (q (q (w 0xb41d7489588b6 0x5942274897875a 0x226e05380f49133 0x85244ec405075d) (w 0xeac27747e98fd2 0xba41da489f8b2a 0x1fc09e48a1817a 0x2296220844e9147)) (q (w 0x852438c43f10e1 0x7640c748a7815e 0x22ae14485569153 0x154a3eac5350fa9) (w 0xb9c1d848ad8512 0x228e22188a28763 0x602457c5690ea5 0x19242ff45ad8b5a))) (q (q (w 0x22c62b887528c93 0x1842229c38108a5 0xdc41ea46118b2a 0x7fc3a548b387a6) (w 0x22de2c587bc916b 0x22d245cc4ab0ff1 0x1141e948bb8542 0xd6426e48bd879e)) (q (w 0x23062988540917f 0x1502200c4010a81 0x11e2461c53107fa 0x55422748c585e6) (w 0x23261ac854e918f 0xed427f84710a81 0x227433587b98f72 0xe4c1fb82e29197)))))) (q (q (q (q (q (w 0x233e0fe8508919b 0x154a468c2690aa5 0x234408948d3850e 0x13ec28188bc91a3) (w 0x2126424855691ab 0x1d3246bc1ff0bc5 0x7fc10a474d8882 0x236e17383b491b3)) (q (w 0x148429e40bb8176 0x237e1cb83ae91bb 0x238628683e10a79 0x11e21d8c3970761) (w 0x10ec3f948e388b6 0x1fa63f483a891cb 0x153a473c8bd0599 0xd5c474c3ad0a06))) (q (q (w 0x56422248eb86aa 0x954458873091db 0x22be37488af0eae 0x2ea458c2770425) (w 0xb9c2fd40bb8816 0x23be1cc83d28bf7 0x141c23c88a908e9 0xec605983b09153)) (q (w 0x178a3ffc7ff08d1 0x75c0c7420d841a 0x1d1c2bd879e83af 0x36c3eb48f18f36) (w 0xd6417b48f38e32 0x1ec217bc3330046 0x1edc11548f5815a 0x2400985ea91ef)))) (q (q (q (w 0x7d23b6c76d001e 0x14dc2c841f583e2 0xa6c14f824c8b23 0x23e62028540849b) (w 0x1a2a017c02f031d 0x78c0cc48fb851a 0x18ea0ccc4850912 0x127c27141e388b6)) (q (w 0x3c0098626890b 0x2392244c67b0012 0xe0c00744e38732 0x12a43c6467b86fe) (w 0x143c29e48e58942 0x23fe3db822891fb 0x1e943d480db0a5a 0x77413381ca9203))) (q (q (w 0x21b2481c5530a9e 0x226a436c7930012 0x12b40f1489b8286 0x16b62d685b683c7) (w 0x1e94115803f077d 0x38431a862d0b16 0x241612786ae8b6f 0x22c60b5816f1161)) (q (w 0x22c2483c2590d5d 0xf429e45138a26 0xe2c2fb48b181ea 0x24262b086dc8bef) (w 0x5c40b582d908d9 0x24362b686ba9217 0x1b6201ec03d01f5 0x68c41f490f8ad2))))) (q (q (q (q (w 0x1aec12386ae907f 0x241436e49118ada 0x36c11549059222 0x244e0c588209223) (w 0x244248ac35905e5 0x3ea48bc16f02da 0x94c35740fb8296 0x123c1b983189233)) (q (w 0x241428986b29237 0x247611e86ae8a27 0x242248fc2550d5d 0x144c35d86af04aa) (w 0x91435745138fce 0x15e4490c6dd1213 0x1ada2bcc91d0d76 0x5bc0b685791222))) (q (q (w 0x1aea2bcc5130b92 0x1adc48286b31012 0x24640b685130b92 0x1aba289c5790cbe) (w 0x15e432f85130486 0x135430c89168487 0x144e48286b302d6 0x1ada2bcc40d0a81)) (q (w 0x8f448649099212 0x1abc3d489170d6e 0x1abc129890c9223 0x2446488890d8cbe) (w 0x24661ae81df09b9 0x2432488c9110db9 0x1acc48885bd105e 0x1b3a486c6dd120a)))) (q (q (q (w 0x197a485c6c11216 0x24342898907920e 0x197a289c90d1212 0x202448b86bb04ae) (w 0x28c10885bd0f52 0x154c1d786b704e2 0x23e427d84ff0a66 0x1acc0b5816d080a)) (q (w 0x1b8428986c5120a 0x15cc366465f8486 0x197e48f86bb0cbe 0x1554484c5030765) (w 0x28c13884d105a6 0x85c109846b08da 0x186c30a85950c1a 0x1b3c36885170b9a))) (q (q (w 0x12ec25b84b10d82 0x5c40b5816f02da 0x144c36289050d66 0x197c24a82430dc2) (w 0x18c07f416f8d5e 0x84e1b5845481ff 0x1b72121c1651132 0x20fa0b7c16f121e)) (q (w 0x248435b446b8a6e 0x5be0b7852d0a3e 0x204a289c2550d75 0x17360b786c9092a) (w 0x197e0b788130d91 0x183423682d30759 0x138429184870c2a 0x12c436786d10a2e)))))))) (q (q (q (q (q (q (q (w 0x1abc2e6865f096e 0x1acc0b8816b02da 0xfe41c986d9120a 0x1b220b5c16f0d92) (w 0x242a0b6c16f1182 0x146424a84b70976 0x2414359816b0d8a 0xff42c086cc82e3)) (q (w 0x1b640b786c902da 0x170430786af02e2 0x1aca0b6c6af0a26 0x5ac3628905105e) (w 0x1b720b5c90702da 0x5ae36c816b0ad2 0x1d320b6c2c90609 0xfdc2fd416f87f6))) (q (q (w 0xb2620583b082e3 0x2252182c51f11c1 0x125c39943b18a5e 0x121e005888487ef) (w 0x224a20dc52d0835 0xf7c2fb451387f6 0x4c628c81308b9b 0x16da2fbc5290f69)) (q (w 0x14b447b45b78a5a 0x19c00180688bf7 0x31400280c880cf 0x31629183f680d3) (w 0x1732064c39710c9 0x16c3ac43f78a2a 0x8341d445cd8dfe 0x197e48c812a841b)))) (q (q (q (w 0x4c431746af8aae 0x1a3447e46b391fa 0x5fc10b468d8a1e 0x160e0b585828d6f) (w 0x4ac00281550231 0x46642d81910252 0x155a0c8c5450fc5 0x1e942fd46bb86b2)) (q (w 0xe1c22a45fb8f52 0x85c308846c8d83 0x1ecc3d146118a2e 0x36c07b46c581ea) (w 0x15a42b0879c8d93 0x14a417f83be8d9b 0x134e26984688d9f 0xb5e27984eb05ae))) (q (q (w 0xeba05bc0bf016d 0x2de05b83b3065a 0x1afc05fc8450609 0x15f62be879c8d7f) (w 0x1d92368c5630f3d 0x1ae635c8789094e 0x1c822bec5770af9 0x1dea36cc51f0a42)) (q (w 0x1b6636c872d0a5a 0x3c00480130c55 0x84c22746558caa 0x1b761fa83ac8427) (w 0x1b8629a830d1051 0x1cce1c283810011 0x1d3632784d90a9d 0x1da000c16b0001))))) (q (q (q (q (w 0x5ac147407782d6 0x16360b5858c851f 0x1d22ddc16b0b75 0x5ac2c3407582d6) (w 0x166e0b5859a8b0f 0x18720e0c16b0381 0x5ac2c4461d82d6 0x9360b5824c8b13)) (q (w 0x66a0b5c16b0b59 0x1e322d6c58d0b62 0x1ece25884bb108e 0x1ed629680db0d89) (w 0x20be2b885730efd 0xf4a41fc28f0679 0x21161cd853901ce 0x4aa423c5690cf9))) (q (q (w 0x153a094c129026e 0x50c40c41378a0a 0x1a8c347875b10b7 0x1a0a432c71d0e12) (w 0x1bb2442c1470296 0x1dc244ac6ef07da 0x1152460c3f307da 0x1e8a470c16507fe)) (q (w 0x74c16048f787c6 0x35436241d383ba 0x71c14849058292 0xc5c24849078386) (w 0x229a0d0c5350342 0x20fa485c51904ea 0x102c1da42d585aa 0x243617480b9107f)))) (q (q (q (w 0xba41da80210669 0x14b406d82288043 0x1764162490f83fe 0x169407b42c58b8a) (w 0x24462d1889a8bb3 0x1e4c12a85690f2d 0x13dc20d46fb8df6 0x133c2a747938456)) (q (w 0xbc23a44c98992 0x24c166402f88ee 0x109c2e244cf805a 0x103418c45c58846) (w 0xe4c36e479787fa 0x245e1c988968dbb 0x24762d781cd0b35 0x1e62107c20f0749))) (q (q (w 0x1bec3a185670992 0x1bee0bd82108993 0xbfc11588670915 0x10d419e448b81b6) (w 0x1ace05686b28e87 0x34606880d9051d 0x36c01c80370f25 0x113c1c3841281b3)) (q (w 0x994082479388a2 0x9962cd85ae820b 0x171a2cdc5af0335 0xb643e64799817a) (w 0xa3c18183be8f9b 0x180c21540d181a2 0xa1447d43038b6a 0x51c082808e8b6b)))))) (q (q (q (q (q (w 0x14c36b82010296 0xcf42d38599051e 0xd4416c82df01b2 0xea43d886c9082e) (w 0x106c1b3850d074e 0x36c47b83e10716 0x58c35740538a3e 0x36627d8490811f)) (q (w 0xd9c00e831f0ba9 0x23dc20b83bf01ee 0xe2c1d383a906a2 0xc7e0c685e8820b) (w 0x70613e81c10b9d 0x1ba047c289011d 0x104c1bf83870012 0x113c0ef84d70a8a))) (q (q (w 0xa242a984510256 0x9f626481631156 0x13ec09981e50469 0x105e26485530582) (w 0x188a2ccc1a50921 0x105a2d3c4c7098a 0x15843a444178fb6 0xbec17045cf8ada)) (q (w 0x180430185b30bae 0x160a170c3510856 0xbee1d383a906a2 0x200a215c2890581) (w 0x56434145b38df6 0x11ec01381d682b3 0x11ee280847483af 0x1b522eac55d0c45)))) (q (q (q (w 0x8042ea85d781ba 0x175626c818e8403 0xa920e5c4c90395 0x132414142a58992) (w 0x180626488008507 0x214a09cc4c90271 0x132414546038992 0x2626480088517)) (q (w 0x7da099c4c90265 0x132400741f78992 0x4e2648012801f 0x240a341c4c910bd) (w 0x13240fa46d58992 0x19ee264867a83eb 0x1972264c4c90e65 0x55e0ab867302ba))) (q (q (w 0x189236bc0090c51 0x1bee0048013001e 0xcca399c23d0e55 0x7fc2db43338966) (w 0x4c00786d68967 0x1c3404786888b6f 0x4c2f446d78146 0xec0cc47db8012)) (q (w 0x66611c88788077 0x3fa400c4ad11c5 0x120c0cd40ff881e 0x217e18083be90a7) (w 0x1c4a236c45708d9 0x1992471c67d015a 0x23ee344865b015e 0x1a4242fc0e110bd))))) (q (q (q (q (w 0x1c620a8c15102b2 0x2fc20d4159848e 0x41205fc3e10716 0x147c286805301b6) (w 0x4240e5405387c2 0x240e129873a8d23 0x247e0aa81630d3d 0x188a490c2530e69)) (q (w 0x6640ac485390a6 0x1c0c11e870482b3 0x36c35f415982b2 0x4c00780148333) (w 0x7542ab46bf8012 0x1f6e00787da9247 0xa8c0e549259082 0x17bc3d280528547))) (q (q (w 0x18b4319858b0b4a 0x14e18286350c5e 0x1b5a493c5690e89 0xe7c05188fb04fa) (w 0x22a36bc6650e1a 0x60c0da806f0702 0x157414f88528117 0x22a0c1c2290456)) (q (w 0x60c0fe8221036e 0x16bc1a6800f00fa 0xcc1478001067a 0x612388af0c0a) (w 0x1fc11482930279 0x88400481cb03fa 0x61c036806b01e2 0x42c08380010006)))) (q (q (q (w 0x247c09581250212 0x294055868b0b6a 0x1d2434f80a30152 0x2fc029873b0d7a) (w 0xedc3ec824701b6 0x10b428f850d0716 0x18b421a84310872 0x18d42c58223115e)) (q (w 0x1b5c0294001860a 0x438286650e2e 0x10b42b08159115e 0x15ac43c853b076e) (w 0xce12388788003 0x19a4029c19902b1 0xce00088790066 0x401980530cc9))) (q (q (w 0xa9c151400190f2 0x610c80008067 0xb6c1d480190649 0x14e16d82d48033) (w 0x1ae1d482d90209 0x178431785ef0031 0x110c2db40198c66 0x15b4000406d887a)) (q (w 0x15a42b687448003 0x1caa045c23d00fb 0x22e04580a58ad2 0x21e2055c1cd0301) (w 0x9f4047408b8116 0x23e1cf80a311f6 0x54448180ff1241 0x4a41ae8488817f))))))) (q (q (q (q (q (q (w 0x22ac1448443087a 0x19a447d8681011e 0x28c05f86730cba 0xa3c1a7833c811f) (w 0x178402980190646 0x118c2c140198c66 0xea410b8351003e 0x2bc04786fc817f)) (q (w 0x14ec1db8019017e 0x165445784b30416 0x15842b686850bde 0x10d4218856b0ad2) (w 0x18bc1c585590bc6 0xee4065890f0bae 0x147c0ff855b0452 0x22c46e86350b16))) (q (q (w 0x66000850d07c2 0x14c057808f10f1 0x32c00c83a3074e 0x156c2eb8229121e) (w 0x14ec1db8431086a 0x12cc0ff820b0a3e 0x18bc2f788af0716 0x237431a858b0d0a)) (q (w 0x22c000850d07c2 0x62b585610ada 0x19f437e825300f9 0x22c00081990ad2) (w 0x662b687408003 0x438886f9048e 0x23742d3862c8117 0x8f400c408f83fe)))) (q (q (q (w 0x1be4045808f0e52 0x143428f83e10002 0x246c24840018716 0xd4418140198962) (w 0x23e0c288208117 0x1ec205fc5f90835 0x3c61c583a9104e 0x18da07fc1f90cb1)) (q (w 0xb7418141078886 0x42e1ab84508213 0x17bc2d185fd0209 0x166a094c5c90b96) (w 0x13640e5415182da 0x1154476844c82b3 0x153c19f834306ae 0x31433e416d8c9e))) (q (q (w 0x17b43d286130836 0xe2c16c82ff0752 0x14543f641818a2a 0x61e2e482288307) (w 0x24520ccc5d90bfd 0x6d623c8477005a 0x1e9a0dbc5150ffd 0x7f6296885f0602)) (q (w 0x180213ec86301f1 0x15ec33e428f85e6 0x91c3fa87468547 0x1c12153c24f0002) (w 0x15c438942d584aa 0x1c5416ac2d50607 0x832153c2a70002 0x1b3c1fb85f90bde))))) (q (q (q (q (w 0xb641ef85190716 0xe4162420d88ae 0x3dc47b83bf086a 0xe61c5859f0bf2) (w 0x1d0a162c04b01ed 0xe2c01c88f701a2 0x13bc30c890e8073 0x312068c72b052e)) (q (w 0xe0c31b40c585fe 0x17cc082430586fe 0x16f42e187a50b46 0xc9606d84ef020b) (w 0x20aa19ec4fd08f1 0x7f618081fd006e 0x138417f85f7111d 0xd3e2c5890e8603))) (q (q (w 0x1fa21aec4630751 0xac43eb43b98a32 0x12260a3865887ef 0x113a1a7c55b069d) (w 0x1b443cd44b382ba 0x4bc45b45618002 0xe9c3e2882d0bea 0x35405685190716)) (q (w 0x160e2b38668825f 0x243a2cdc2450ac1 0xb6408245a78ab6 0x14641c584ef0772) (w 0x36c0ff852d015a 0x16d60a480f48b5f 0x13ba2c1c2590b05 0x158c3a245b78b7e)))) (q (q (q (w 0x14a429687268baf 0xa8c12c85608bb3 0x1a02151c0010fae 0xa8e2b082a304b2) (w 0xc92068c57b01a1 0x342192c0ad0a32 0xa8c2eb82a704ee 0xa543d640d18b36)) (q (w 0x15c43ce41498292 0x34606882778e92 0x62151c4b10f19 0x95406840198a5e) (w 0x4241d340d18ac2 0x1f9c2f7890b0752 0x7c17041098a32 0x85c1d483a7077e))) (q (q (w 0x1f9c2f785fd1216 0xe2c11485c90b96 0x1e8a00fc1ff0a32 0x4240c342e18c92) (w 0xe2c21a8431052e 0x43fa410983fe 0x10d600087d7030f 0x14b42188297003d)) (q (w 0x15860f88132803f 0x166e29284391209 0x10ce21984370115 0x135c172847b0a9d) (w 0x17fc2ca84ee886f 0x1ed447b82e10566 0x36c0ff852d015a 0x11ee11e87468567)))))) (q (q (q (q (q (w 0x22b22f0c001030e 0x9e427746338a8a 0xd9c3f3824d04f3 0x1eb4416859f06a2) (w 0x52c47a80f10c7e 0x18dc20a86330d2a 0x104c32c838306fe 0xe7c227879308a2)) (q (w 0x1d5c28c838b076e 0x10b406d80ad01e6 0x3c21b3c78102ba 0x58c21987930912) (w 0x1d5c1db839f0236 0x3c6216878101e6 0xa743f382790b75 0x1eb42cf85b90532))) (q (q (w 0x1a540a1889b084e 0xd9c356812f01e2 0x2b43ab854b0a32 0x7340e040f181b6) (w 0x78408e82610237 0x165411584ef09aa 0x1f1417085ff0b16 0x36c07887b511ee)) (q (w 0x178439686d903fe 0x3442a58519076e 0x1d1c1538435015a 0x20b208ec001030e) (w 0xb02097c425029a 0x5040a7829301fe 0xa2421787b505c2 0x7fc06d812f0d2a)))) (q (q (q (w 0x47411e872d0db2 0x10d405681870e8e 0x1464000838b076e 0x7a07fc0d1054e) (w 0x42606d801f8212 0x19f208ec2590ccd 0xa9c056812f84b2 0x154a0a6c57101fe)) (q (w 0x4bc07f414f8a8a 0x706122872a830f 0x61c0e081090565 0x534292854b054e) (w 0x15cc06880ff115e 0x426122811c81a3 0x4e42a282910aa5 0x7b4022800f038e))) (q (q (w 0x123c00c831504d6 0x136426b81ad0c7a 0xea4169888708f2 0x12c4297838b076e) (w 0x15c4068411d88b6 0x150c30681b681a3 0xe2c367820d0bf2 0x4e622b82d90a52)) (q (w 0x8520a6c0d50b69 0x160433e41878756 0x6de29d87d6835b 0x10bc3da84490f89) (w 0x14b40568519041b 0xef444f85fe84f3 0x83214cc52d0716 0x95447987190a5a))))) (q (q (q (q (w 0x2b428c853b048a 0x1e941008038841b 0x1f9c16e82df0f52 0xe2c27783b90b7a) (w 0x7fc29680ad0a32 0x16dc3d840398862 0x113c2a9814104e2 0x150427d8299085a)) (q (w 0x80605684bb081a 0x17bc280817b1045 0x4142fc855309aa 0x604367873d0f9e) (w 0x2b407985190716 0x1cd42d782710a5a 0x1cec29d88f30402 0x1c640db8731041a))) (q (q (w 0x6061538255048a 0xa6c14f891d0335 0x1654487822b09aa 0x20ec0fe85f50b16) (w 0x2b41c5845f05b2 0x1cd42d781ff0a5a 0xc179429d8e62 0x64c40088070032)) (q (w 0x1354115801982f6 0x414094845b06cf 0x1cfc258829d0e7a 0xedc1cf82010302) (w 0x83439d80ad0a32 0x14ec4798731036e 0x91438c81ff0a5a 0xef20c0c2a704aa)))) (q (q (q (w 0x14640c3420d9016 0x1e9442883bc830f 0x20aa14ec38b0b7a 0x123c246819305f2) (w 0x105612b86628827 0x10960c086e70302 0x1ed4218c4491115 0x2b428c842f01b6)) (q (w 0xea423186f48867 0x13e42ca85ef09aa 0x150c2ff85f90bfa 0x36c0ff82990f46) (w 0x10d605685190716 0x1b12224c1f70581 0x146421785250862 0x6043724431815a))) (q (q (w 0x118e12084250866 0x118c244c24b0dc5 0x5f413244638302 0x135414d829f0336) (w 0x162c2ca890f0456 0xb641d481fd0bea 0x2b428c85250716 0x1e8a0bec1ff01b6)) (q (w 0x7ac352419b8332 0xbe4228863d091a 0x3dc2ce87a5077e 0x116c05685250716) (w 0xa7c0a884f883fb 0x117c2a185fd006e 0x1e8c0cd820d05c2 0x14941c584350532))))))))) (q (q (q (q (q (q (q (q (w 0x7fc06d80ad0a32 0x5462578578806f 0xa6c14f81cd02d5 0x7f448784d5009e) (w 0x1bd409481050956 0x54437685af02fa 0x10b421c869902ba 0x1bcc37280db006e)) (q (w 0x11f405685190a4a 0x1b3a0b5c241115e 0x12cc34c417d8332 0x12d421a842d0872) (w 0x666292840d0a82 0x192c2a382930891 0x1442a98141121e 0x5f431f82710252))) (q (q (w 0x1bb417f85af0272 0x1bcc37280db0332 0xe2c45786f70d62 0x5ac05685190a4a) (w 0x14e161805282d7 0x118c244824102d5 0x1b920b5c4250302 0xeac01c417d8866)) (q (w 0x36c14c84570272 0xe41d583248073 0x10940c086e50dee 0x22bc29784fb0a4a) (w 0xb8201cc16b0a66 0x122209cc4390542 0x15e201cc1810072 0xe4373416b896a)))) (q (q (q (w 0xb640c140398302 0x95437c41818f0e 0xe601c81838e82 0x198a0ccc51911ad) (w 0x9540be825704aa 0x95412586e30482 0x10c20cdc6e702fb 0x14ec0cd824511e6)) (q (w 0xea20cdc17d036e 0x16542f784d508ca 0x36c3d185ff0bf2 0x7f605685190716) (w 0x1c12106c56f0e89 0x5f60be819b09e2 0x66e391840d0e39 0x1e9407b83210835))) (q (q (w 0x9962fa85ed0b4a 0x36c37682d90752 0x2b437986e5081a 0x9aa14dc5150716) (w 0x574160863d03ce 0x8ac34c82930326 0x104c21c8271121e 0xdc192845b0252)) (q (w 0x1b9437a81ff01b6 0x2b414d86f30dee 0xe2c0db86e30a32 0x22bc12a824b0a82) (w 0xe424a817d0482 0x103437640378a4a 0x6620f3c49b0de6 0x8ac2fc854308fe))))) (q (q (q (q (w 0x4a408286cf030e 0x2b40ff80db0dda 0x1b8c372840d0a32 0xdc3eb81e70de6) (w 0x150429d838b0a4a 0x90445782550496 0xde01c849502fa 0x23cc05682651075)) (q (w 0x93c12287050e32 0x14ec1c5845f0dce 0x4141b341e78e6a 0x116c1db839f0252) (w 0x14b40ff80ad0a32 0x914382871911e6 0x1cc429d86e7049e 0x104433481e70e7a))) (q (q (w 0x12542a0873b081a 0x79e01b803902fa 0x79c39f849f0e89 0xdc39d840d0e6a) (w 0xe424a817d0a82 0x14bc12a86f6806f 0x1a620f3c03702fb 0x95437e426582ba)) (q (w 0xe40f384970537 0x11fc0cc80be83cf 0x243c115855d0902 0x2b40ff82990252) (w 0x1b9437180db0a32 0x13ec1c5824b04aa 0x5f429988af0a36 0xdc01c81b703ce)))) (q (q (q (w 0x5f60ea818e817f 0x1c1410082790e75 0x126c39a86e7049e 0x36c297873f0072) (w 0x14cc05f8719036e 0x4140c34039806e 0x1c1428c80ad03fe 0x13ec01c86e7049e)) (q (w 0x6dc06d88af0a36 0xdc29980bf0e32 0x37c09c40378306 0x3fc37f403983fe) (w 0x11e205fc0370002 0x11e2082c4750baa 0x1bfa09cc2eb031a 0x180c1604183848e))) (q (q (w 0x6de2b082c0830f 0x1f5a0eac51f0071 0x53c3ed41e7908e 0x103c3ee884110e6) (w 0x147c3e986f30072 0x55c0ea8722829f 0x15ac11f814f02ca 0x53e3eb86ed03ce)) (q (w 0x374082801705f5 0xa7416985f301c2 0x7fc10a83b90b86 0xe2c3bf872b081e) (w 0xaf42b4845f0416 0x22042868495047e 0x15ac05782710dda 0x53c28f82890d0e)))))) (q (q (q (q (q (w 0x2fc457888108b6 0x79c12981e70fae 0x5c12986f6802f 0x864331401783ce) (w 0x94c33240dd802e 0x5e06e80170fb2 0x19f206ec2530cc1 0x91c38940e184a6)) (q (w 0x38607086fc820b 0x1f5c05f80170952 0x19e412986f8802f 0x12740704017802e) (w 0x5e00b87d70002 0x14943ca842f01e1 0x50414981b6817f 0x2fc078c7b505c2))) (q (q (w 0x8f439680db03fe 0xdc29280ad0dbe 0x53e01b86ff002e 0xdc0a781830e29) (w 0x2fc0fe8324829f 0x3fc3ab823d0e5a 0x1c5429286ff0f2a 0x5c0a78271050a)) (q (w 0x91c38a40bf806e 0x36c0ff80f081ff 0x2b437e823d0e56 0x1bf2078c7130a3e) (w 0x1b6c078814f848e 0x5043a740f18ad2 0x135405584ee82af 0x172423085e28157)))) (q (q (q (w 0x156c2ac890f0b26 0xe2c0ff80db0a3e 0x11420c1c50d0002 0x16ac05541d582ba) (w 0x60c09485a68157 0x91c06d88e30e26 0x1bf43a9823d0e56 0x143428f80f30f22)) (q (w 0x1b6a078c56901e2 0x3c405f41298ad2 0x7f435a40f1802e 0x8f4251851f0e26) (w 0x1ad20f3c00108be 0x8f40f387130306 0x422f84a310fe 0x1e4419240018d12))) (q (q (w 0x2920c1c5690e26 0x22bc0c141e7847a 0x443c81e70a3e 0x3c4142828904e2) (w 0x1e12000c017017e 0x1bf200bc789093a 0xb9440240bf8e66 0x4493874681e3)) (q (w 0x14bc0a84001806e 0x84c21e87da806f 0x5460aa88c71082 0x60e37e85710001) (w 0x153a0acc54702b1 0x140401741fd89ae 0x14cc12d42018a9e 0x2104036421982d6))))) (q (q (q (q (w 0xd5c327406d889e 0x154c0ac855684f3 0x99c14841598506 0x9e613c854e8507) (w 0xa6626c89231041 0x167214ec1ff1215 0x107c1ce42e19202 0x81c2c8826f013e)) (q (w 0x81e01486ea813f 0x245a137c3fb0dc1 0x129416b42eb87ea 0xbee28788dc85af) (w 0x1da192c50f11b1 0x145c35b4077858e 0xd9e1f486c8858f 0x1aca1d5c53510d5))) (q (q (w 0xb0c04543b987de 0x52606981488117 0x132a01cc5250071 0x145430e42c38a52) (w 0x1046294848a877f 0x20e203ac14500e9 0x944331414585b2 0x42b881c08827)) (q (w 0x179a20fc1830383 0x7c2c584c7098a 0x7fc28c82b3121e 0x22bc14b85250716) (w 0x89200fc0db0ae6 0x1ec431f859d0902 0xa9c387806d0282 0x1c2434d8037081a)))) (q (q (q (w 0x15cc2cd801f0e1a 0x414b854b01b6 0x8962b8867c80db 0x107c036800104b2) (w 0x1b60c1824f0306 0x34426184c50301 0xa5e25887f88303 0x602153c5710e55)) (q (w 0x6061c58495096e 0x152c0e0801f0605 0x426084801f8002 0x19ca0e0c5730ce5) (w 0x60c00f82590fde 0x7c252812e8567 0x202400c8216825f 0x4742fa858b0b2a))) (q (q (w 0x146401c845b0cba 0x199433a867703fe 0xac41db839f04b2 0x127c33e40198002) (w 0x19e4068812f0032 0x7c08482b304b2 0x60c0368181063a 0x660c1824f0002)) (q (w 0x1bca00fc3e30cc5 0x15140b6403987ba 0x19b410c867480db 0x7e00f80188213) (w 0x21d400f82570dcd 0xf8c11287d6803f 0xe0432840198032 0x7c12c8018823b))))))) (q (q (q (q (q (q (w 0x7e21e81068033 0x1e6a083c5730f01 0x4be00085710032 0x1f5a0c0c5970b39) (w 0x85e1f1879b0ae2 0x1a1a00cc019025e 0xe40c140a98152 0x151c0ec81188073)) (q (w 0xa340c885570fbe 0x2a433141198fc6 0x1142054c11904a2 0x1b422241198702) (w 0x113c10986ed02a2 0xf7c33183b702be 0x1f0a097c3db07c6 0x4bc057c687015e))) (q (q (w 0xf8c01c80190cc6 0xe405180a90306 0x13ec45640a98032 0x117c336810902d6) (w 0x42443a87be8213 0x42405788fa8213 0x2a400c83df07c6 0xf8c20981830072)) (q (w 0xe0431b40398306 0xe601c86fe8153 0x4057c57111c5 0x2bc3eb41098032) (w 0x96400c810907c6 0x6601c824f0072 0x85c00c87f50001 0x15b400040198032)))) (q (q (q (w 0x1bd2000c01907c2 0x1bb200cc6ed094e 0xd5417940398ba6 0x10f422740af8656) (w 0x5e24c80168213 0x1c3a097c5010aa5 0x1d820a8c713093a 0x1bba0c1c765093a)) (q (w 0xf0407a41918002 0x8661ca8636842f 0xed2128c0b511bd 0xae17888330056) (w 0x1ab4420801f089d 0x4ca146c7810f8e 0x72a099c2c103e6 0x100c36042b38346))) (q (q (w 0xf0606083ae8607 0x140c2a282e30c6d 0x1554014890887bb 0x55405e865f0256) (w 0xcec1ca83048053 0x2f61748061112e 0x4ae22d81891065 0xba616882cd0c75)) (q (w 0x23e2182c3910b59 0xa7c18243918a5e 0x1e9448085fb077a 0xa7e06d88af0a5a) (w 0x77c26d80a90119 0x155c2a982a50a8a 0x4ea054c6df0266 0xdb41b581ef0d22))))) (q (q (q (q (w 0x84c47587da83bf 0x10140ae810908aa 0x236a182c6ef0d32 0xfa442743e18806) (w 0x3c00982ca8827 0xbc617882ed0696 0x17ec14f803f0775 0x8b201fc7a501b6)) (q (w 0x6cc246422d81b6 0x6ce27d85010926 0xeb203cc079010d 0xbd41d6429f8596) (w 0x10961ca83ac883f 0x10be2b5856f0f35 0x10c607a85bf0649 0x85206ec0dd0d61))) (q (q (w 0x1e941de87b709d6 0xef62cf859d0fce 0x3d2219c23d0dfd 0x35606a80a7077a) (w 0x37c48789110b95 0x37c40a87bc877b 0x53c38944358542 0x162c3d288fe829f)) (q (w 0x147c29e86350c5a 0x196402887668893 0x70c0e282ae88c3 0x6b60d68668855f) (w 0x118e39585810e31 0x3c16780c10765 0xbc41a580130012 0x21bc1d6446589ae)))) (q (q (q (w 0xef223fc54f112e 0x1a1c3eb83bd8542 0x14fc23f44818d32 0x21b223fc4fb09fe) (w 0x206c21744898a8a 0x126600980c08917 0x1262251c48b0de5 0x140c1d644998012)) (q (w 0x10e40a180d4894f 0x10e4150844881ab 0x147c06a40df81be 0x55c45840d587d2) (w 0x18d42c580db121e 0x55e28f83e911fa 0x19b2224c0a70649 0x10d21f2c3e907ca))) (q (q (w 0xef434a44358872 0x107e44b841e8873 0x1dfa161c2ff0585 0x122c3c084af8ad2) (w 0x130e0b284548967 0x23ac1a5800f053d 0x1b428180b90166 0x5940b6866b08aa)) (q (w 0x1224327406d880e 0x15602a807882db 0x2cc0fb80798692 0x81c13f86030712) (w 0x1d344468897075e 0xe542128553115a 0x23ac36d886d0a8a 0x15a4203816508aa)))))) (q (q (q (q (q (w 0x101c121429f80fa 0x4ec04c81168487 0x110c152807f027a 0x1c4c06a86ab02ba) (w 0xa1413f86030d26 0xd1c13882870512 0xaf422a40d58db6 0x1a4c2248712850b)) (q (w 0x60e47281828893 0x112214fc29f00d9 0x13160db82710512 0x15a406f86ab02ba) (w 0x162c2ca890f0526 0x82c28788fd0c6a 0xa7c42383e90a3e 0x131e2598879076e))) (q (q (w 0x21e426385690209 0x1112082c87903ce 0x21041a1844d02ba 0x15a4201816d11d6) (w 0x4a41db81050d72 0xa4c26241058966 0x162c2ca815d121e 0x79c06f86350d56)) (q (w 0x15a4389850f11fa 0xa7c42383e90a3e 0x21e41238129076e 0xc843b2416d8966) (w 0x195c2ad83030776 0x5040a5890f06ce 0x10c43d487a50b46 0x112405385bd0b86)))) (q (q (q (w 0xfa413882890d26 0x91c0b685690e26 0xedc14f884701b6 0x12220b6c4b310f2) (w 0xa7e2ab855309ae 0x15a414f816d0e65 0xbd2082c879020a 0xecc34984030052)) (q (w 0x28c05386ab0cd6 0x1c4c0f3815701be 0x3543c4850b048e 0x140c2a381f50ad2) (w 0xfa4094833f0c9e 0x4141218879108e 0xa940db40298966 0x136406f86ab02ba))) (q (q (w 0x1c4c2ab850f03ce 0xa4123856901aa 0x21e442383e90252 0xa625981050486) (w 0xdfc24683770899 0x1ae406fc3090806 0x123a00bc495002e 0x72c0c184e5033a)) (q (w 0x151c00b84d9111a 0x154c09784fb0a06 0x12542b480d50aae 0x90c09488470052) (w 0x5e43c84b3020a 0x1f2014c4031121 0xe544464017802e 0x41604880c081ab))))) (q (q (q (q (w 0x4a63b384130585 0x4be44680290431 0xcec05e83970b99 0x1bfc3b3840305c6) (w 0x9e43c58359094a 0x2f624a879b0c9e 0x1bfa036c24300d9 0x6cc3c74157802e)) (q (w 0x162c321855f09c2 0x55c1238715121e 0xddc1b886ad0542 0x19fc292842d0886) (w 0x1e6c2b8874700da 0x151431b8543076e 0x5b600b84b30c9e 0x314094834f0c35))) (q (q (w 0x1d9c06d845709c2 0xdb41b481b2818b 0x10e43e3412988a2 0x1e3c09481b382c6) (w 0x1bfc1238715018a 0x18dc0b680290826 0x1e2c245864f0a8a 0x15c43a3806d0cfe)) (q (w 0x5c1db84b30f36 0x4a6201828c8053 0xfc2d1804f01ed 0x29c10a85bd0b86) (w 0x36c13882890d2a 0x136c152403f83fe 0x31401f8557036e 0x1bfc12387150a2e)))) (q (q (q (w 0x57409487670826 0x122c2168445025a 0x1b433f878b0dbe 0x12cc3cd85710e8e) (w 0xd0c19f8017076e 0xe0c226404f8052 0x20dc48741298806 0xfc34a855b014e)) (q (w 0xfe0ff82710512 0x155c1ab81b308a1 0x122c28b80c5007e 0x19fc20987670f16) (w 0x13c09483b700da 0x1e6c2b887470052 0x1bfc07f84b3002e 0x5c3cd85710e8e))) (q (q (w 0x1d1c11e81568053 0xa4396879b0ae2 0x1541654029802e 0x180c10380b303e6) (w 0x1d3445683af112e 0x15141ca84250aa6 0x115447583890c6e 0x1b7c20381650486)) (q (w 0xad42738620807f 0x7e405483810c06 0xc0402380510cb2 0x1ab400f845106f6) (w 0x104421a81930f8e 0x1b7c23e84e105fe 0x36c0ff87470f36 0x5640f280d8809f)))))))) (q (q (q (q (q (q (q (w 0xbe40b18289115a 0x1b7c1de84350d2a 0x15c043405588b6 0x1084086807b0eb2) (w 0x18dc1c48545072a 0x1fc1b681ee80af 0x674039805780ae 0x6dc30182890576)) (q (w 0x1ab400f82a508a2 0x4ac04780550f8e 0x13c3c7845b095a 0x19fc20987670dbe) (w 0x1d1c1238715007e 0x14040dc8474809f 0x135c176854f1006 0x55c23d872d009e))) (q (q (w 0x1e6c2b884b30916 0x302027c029002e 0xdac1b882430042 0x13b426b812f0c6e) (w 0x140c1cb854f115a 0xf8444682e7084a 0x12cc014804f0806 0x5c3cd85710e8e)) (q (w 0x7c02b84508043 0xbb423a401f80e6 0xaec0ce801f09ae 0xa940db86030512) (w 0x1cb402a87c70d5a 0x4ac11e87150532 0x1e2c209824708b6 0x129433f86ff0f1e)))) (q (q (q (w 0x1b7c3b3803f093e 0x7e24a87470f36 0x13ec28080df07b9 0x2f42a740298806) (w 0x1e2c24b878f0052 0x302014c4950f36 0x13b401586370486 0x141c1cb8395115a)) (q (w 0xf8444684370a06 0x125400f84030052 0x1e6c2b887470042 0x5e24584b3002e) (w 0x5c39d82550de5 0x107a00fc82f0916 0x9e414240218a06 0xa1435d40298aa6))) (q (q (w 0x140c20f83ad11d6 0x1014373803f8052 0x129a027c017003e 0x1562ab855310de) (w 0x82027c875009d 0x85a010c27911d6 0x1cd439f83e705fe 0x1d9202bc66911e6)) (q (w 0x15c43d9406d8ae2 0x36c03683e7042e 0x50402b8225054e 0x842268455085a) (w 0x964258866b0146 0x1504027824504aa 0x101429d83b708fe 0x23e2027c017003e))))) (q (q (q (q (w 0x1ee444e405789f6 0x21d43734087880a 0x2f600b82570153 0x1b8c37283e70901) (w 0x4c21e86ed0cc6 0x135c060844f0426 0x153c456802b057a 0x23e427d84fd0aa6)) (q (w 0x101412080870a76 0x151442c8424818b 0x154c23884a681b3 0x23ac24c40df8aae) (w 0xa2415e84550426 0x101406280d901be 0x119447440c5810e 0x31437340d985e2))) (q (q (w 0x3fe1a582ce818b 0x1e6428181fd001e 0xbc406c83ad04a2 0x4ae2b886aa81b3) (w 0x13c05e88750189 0x15a05ec017003e 0x15e202855301be 0x3d419181410201)) (q (w 0x13842fb859d0bb6 0x1cfc47983e705fe 0x3163a286690e6a 0x37e14a82e10299) (w 0x4ac221843d05e1 0x7ea06fc42d01be 0x11c0d581bf010a 0x241c060827d0016)))) (q (q (q (w 0x11340a0812306f6 0x36c1f380df089e 0x31411282a700da 0xa641d682d308e6) (w 0x13f427f854f0056 0x96412a88f909f6 0x87405e84b7048a 0x22e404380a300ae)) (q (w 0x7c202853b009e 0x127c37b404f802e 0x1cfa042c6fd0dda 0x21e3a28735093e) (w 0xe041b7813f02d1 0x24c04887f301b2 0x113409180c10506 0x1b41f380df089e))) (q (q (w 0x9540438225054e 0xeb4051808504b2 0xac14c889d0672 0x13fc299847f0aa6) (w 0xe4447c84fb09fa 0x7c202804f092a 0xb8c327402b802e 0x1014027c4fb09fe)) (q (w 0x193c19884a6810f 0x157a049c84108aa 0x138415084690206 0x1b94182851708ae) (w 0x1bd437e86e30dee 0xb4c198844d085a 0x150c2ab83ad09a2 0xa415e85d90a06)))))) (q (q (q (q (q (w 0xdc00082410496 0x101404384090126 0x5c00f802b0152 0x5c0438409092a) (w 0x23e201bc02b003e 0x101401b84bb009e 0xde0158017003e 0xdc44684ff02d5)) (q (w 0x5e00b801f0056 0x15a43b7401f8322 0x9542b887368057 0x401540378ede) (w 0x15c43b7404f802e 0x13c01b8770810f 0x5e00b8001003e 0xeb200fc1d309b9))) (q (q (w 0x20fa01bc2e70816 0x12e419d404f85ce 0x18e173840b00c6 0x1ff2049c07f03dd) (w 0xd5423a40bd8972 0x12a434940c586ae 0x2416740df8d1e 0x40e13286e68203)) (q (w 0x63a095c0b91151 0x29c4584027804e 0xe4c1fa83ce825b 0xf601e853c825f) (w 0x113a09fc2bd0aad 0x4ac1d6414d82c6 0x149c45d412b876a 0x17cc2fe806a82af)))) (q (q (q (w 0x1ae1ef838b0b46 0x26413481210225 0x6462a9816d826a 0xcbc13c81390eb1) (w 0xd1c1c441ab82de 0x223413c41b38686 0xa420d9c5450366 0x13f42a9874d0356)) (q (w 0x43408788ef07a2 0x15141a184e30322 0x1134227815d02aa 0x6ce1ca81b28357) (w 0x6ac1c441b78ee2 0xd1c0db80010ef6 0x113c0ad844d0686 0x6de2b887788357))) (q (q (w 0x5ac29881b98e72 0xd1c1c4816b84f2 0x6ac00b85450686 0x113c0ad815d089a) (w 0x74e2bf87788357 0xcf40b9818d0691 0xf44195832f11de 0x74c39c41e782de)) (q (w 0x5c13c81e703e7 0x4d4086844d0356 0x5740aa810f0522 0x154c2a781dd089e) (w 0xd0c1a383890a8a 0x436226844f02b6 0x5c08684e303e5 0x436227815d0356))))) (q (q (q (q (w 0x4d62a283430c9d 0x154c09084e303a5 0xe1c0b480010a8a 0x43422782b1089a) (w 0x56e0e4811282ab 0x9a423c821b0521 0xcbc2a982790e9a 0xf4c1e884fd0656)) (q (w 0xd0c1cc84e30322 0x113c0af844d0a8a 0x6ac00081d28357 0x1fc20aac2b102aa) (w 0x113c22388990356 0x74e06988b08393 0x40f3c5690ef1 0x3d406987a083f7))) (q (q (w 0x18bc42383ef11fa 0x8442e187e70b46 0x1c0c1f781d283fb 0x14340fe866502a2) (w 0x7f62b486aa82a3 0x11e4138817b02a2 0xcac197855304f2 0x23ec27e851b0a72)) (q (w 0x64427683d307a2 0xe1c227814102d2 0x4842a94151889a 0x138c1378151040f) (w 0x5540e481fb0732 0x4086844f0a8a 0xf44005831a82a3 0x154c134816d0226)))) (q (q (q (w 0x113c10384e282ab 0xfac336416d8a8a 0x40f941c987de 0x14d40c888ee83e7) (w 0x7cc271820782aa 0x5441c4816702c2 0x11342a28343068e 0x81a0a8c10d089e)) (q (w 0x4342278545068e 0x1ce20b6c16d09c6 0xe243bc81670ae2 0x113c1a1834702da) (w 0x154a0f9c001089a 0x5ae0b58207857a 0x1c540ab861909dd 0x9c4090816909da))) (q (q (w 0xf4c29c85530e5a 0x1dec1cc84e30322 0xe1c0b5867f0d5a 0x1134227854503e6) (w 0x6460a88001021a 0x15140b581ab0ef5 0x544000844d089e 0x1dea0b5c1911132)) (q (w 0x3f447741ab8ff6 0x6ac27181550a6a 0x5440c8815f02d6 0x113c2a283470002) (w 0x5c3b440fd821a 0x1084134811e82a3 0x5442a28395075e 0x113c2a2816d0aa6))))))) (q (q (q (q (q (q (w 0xa4208fc0fd021a 0xe1c15e81690f82 0x15141a1874d0aa6 0x108413481210ad2) (w 0x6cc3b7810d089e 0x113408f80fd070e 0x542086c5450aa6 0xe1c0d9810d0732)) (q (w 0x3f607e844d023e 0x4360bb81790a11 0x234208fc01102b5 0x21340e541218a8a) (w 0xc6c46981558066 0x264088809d07b2 0x58c08f81210016 0x14e4271834702ba))) (q (q (w 0x3f41fd83990a8a 0xa1c2ab40998876 0x2740aa831a8243 0x2761a3800b0222) (w 0x2740898269082d 0xd0c1e2874d0066 0x3f41fd85450a72 0x234204ec43b09c6)) (q (w 0x151404e83d901ce 0x10ec1cc853909c6 0x1ec0fb8186813b 0xaa4075813d0712) (w 0x4461a18347021e 0x151408888ad0139 0x114407e83fb09c6 0x14e42a2810d0876)))) (q (q (q (w 0x1bc204cc0990732 0x26411e809d802e 0x43618383ce8133 0xe4c1fa82eb0781) (w 0x1aec109834a8223 0x1b74088828902c6 0x4436586c707ea 0x1a0c41882ca82ab)) (q (w 0xbac01f88cd10c2 0x2641c983f50dba 0x8dc0aa86ef0de2 0x9a0adc099002e) (w 0xd7c2ab8803050e 0x9e1c182e509ae 0x10fc097884511cd 0xe4c1fa82eb01b2))) (q (q (w 0x264378812f8a72 0x8dc0aa815b0dde 0x155a0aac0170132 0x8f40aa415b89ae) (w 0xfbc460876682ab 0xb643aa415f873e 0x12a4028803c82d7 0x5de00086f082db)) (q (w 0x4320c8c23d02aa 0xb3a086c43f07f6 0x43407688450046 0x14e41fd837f060e) (w 0x9042194023887e 0xea4268858e81db 0x9c42f7860d0aae 0xb6429e83b90c5e))))) (q (q (q (q (w 0x1b8c37686f50a3a 0x6633180190a1a 0x3b40aa81c911f6 0x620d9c23d046e) (w 0x8dc07681550392 0x28c3574019847a 0x6cc14481630032 0x49407583648033)) (q (w 0x2401980c7082e 0xe7c04c834b0026 0x58c0aa82370322 0x151c45584d909ae) (w 0x1ba063c2890aa6 0xd940938125004a 0xe041b483d901d6 0x151c063843f08a2))) (q (q (w 0x154c26b84d90a06 0x26414488ab02c6 0x191a012c1910a72 0x22c444286451136) (w 0x211c29e86350b4a 0xf6406580eb0a3a 0x14e42a9850300df 0x124c0ba82b2818f)) (q (w 0x22a4037412588b6 0x844169817b0062 0x18d431785950262 0x494260851d0a7a) (w 0x9c413f828700e2 0xdb41b48067018e 0x14e422880390702 0x3b40e4850d0482)))) (q (q (q (w 0x9447d839f00d2 0x55411e8019046e 0xc60c8843f067e 0x198c01e881f0dd9) (w 0x59c28e80678072 0x72428680310282 0x8dc01288fb01da 0xc60aa823d0032)) (q (w 0x18d416985950b65 0x80424a853d0772 0x14342ab8271050e 0x19540a5806680df) (w 0x198c03784d70d7e 0x147447d81c90a1a 0x1c628e80ec80cf 0x9c42a688cf0d19))) (q (q (w 0xe416782d10266 0x3c00980090066 0x1bc26b84d90696 0x19c0b380710cc6) (w 0x64429c80990062 0x9447d80ed0392 0x55411e8019046e 0x6611e82370dc6)) (q (w 0x9c012c5130fb5 0x64411e8099046e 0x8dc34440318032 0x1bdc22b803a8067) (w 0x232201dc2f9061a 0xec22583350a06 0x334309858d0b62 0x11c024804d0196)))))) (q (q (q (q (w 0x14f401e88b10c5a 0x1bd4081864b0a3a 0xcc01283830dd2 0x5040b381630062) (w 0x8f404c82230562 0x641fd850d0a72 0x3b40aa83ef0322 0xc61fd8870804b)) (q (w 0x26401288410fb6 0x64400c83fb047a 0x1f6c21b8880804b 0x26424a86b10046) (w 0x64400c80ed047a 0x6401286628033 0x5dc3774019847a 0x6611f80188047))) (q (q (w 0x961b4800f0635 0x1d92019c87d0649 0xee17d83eb0ad2 0xce13882890065) (w 0x165401988490fb5 0xe4109803b0c6a 0x113c21d82570dfe 0x1b94377816507fe)) (q (w 0xce1cf86e30032 0x4c1a582cb0db9 0xe14264876d001e 0x1bbc47583888077) (w 0x113c109843b0076 0xffc0b2803311c2 0xee21f84528067 0x3f2019c2490065)))) (q (q (q (w 0x94c01940498876 0x210412987da8067 0xcc01883ff0092 0x1274096403382ca) (w 0x32c32a86250296 0x1afc1c3886d0a6a 0x231c31883cf07a2 0x55c34b844102ba)) (q (w 0xcc31383fb0092 0x13600c861f0a4e 0x3ba033c2470fb5 0x1f541e7806f8882) (w 0x18a2038c3fb0a6a 0xfec024804d00ce 0x14f424e886c809b 0x143402687a90c5a))) (q (q (w 0x187c293862707de 0xfec02483ad0eda 0x6401980710c4a 0xf3c03783d4809b) (w 0xd1402686370a62 0x1a0c01980190596 0x1c2a026c3fb0092 0x3a033c50d0a1e)) (w 0x124026806f9126 0x574077404d87f6 0x341a5803107ae 0xe3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,2072663),(12,139103321989303),(15,8744783623816507539616),(16,9335079440773625290952),(17,139102583947432),(18,8486484173537817460935),(19,626466879183533538225990041768),(20,9335178526563302572225),(21,14228070484),(23,71335183677961894102401192),(24,1013428127551529120),(25,1139534415212847257),(27,1031441426750709913),(28,109962438058089),(29,8302007728900203085969),(30,2454463750953809558968432324673544),(31,76472970819351584565690561),(36,1139534415481471191),(38,42041399441236479131848484363544182916),(39,1031441426146336916),(41,262470492295739760873408970758),(42,76472970778817537779400836),(43,9335174023513430991036),(44,63778253305456582278062212),(49,8449568166842304110745),(51,116560313131125),(52,954862087519273109),(53,583944150102290214421471279212986682753044),(54,13422362689),(55,68010121106634759145595015),(56,37388959479120234515546270791518847122),(58,389300641935232441916208542080267184160785),(59,32039670540121858879045636),(60,36391186522030295863961056291794813060),(62,1572985),(66,126457260343401),(67,14227767361),(69,307041169819187842248950194204),(71,9335097462319832473769),(73,71938724074897649618436255),(78,16980295848),(79,5071174397523272421231499501068471),(82,12214804534),(84,1573032),(85,960734561463297070718536327172),(87,954878033323925636),(91,64383048432322900221247622),(93,1031441426146566297),(94,8449626716386238996644),(95,12952928310),(98,1044961022799651021),(100,118761551470739),(104,51081027056884454653599809),(106,1031448024424554697),(108,626466878925328667387899576472),(110,12953346072),(111,900805695502098460),(112,12952928280),(116,9150553421901131186296),(120,9335097462319832735945),(125,84628054130599149541924872),(127,65894242622850078675615876),(128,65894242622850079749456006),(130,6641530511650326749316),(131,136354475212865),(132,1013430327178428575),(133,1067476821644779680),(134,9076811512392852299977),(136,68010010412640273331060882),(140,1013431975841890449),(141,307041168638452088749129244700),(142,8301976199304294498320),(143,89620802142363),(144,139104060186797),(148,1013431976244912329),(149,574473397201542199400822276249),(150,20106967047813607907163977044795269142),(151,42041480595636112781759422229669757080),(152,126033763704625420093005844),(154,16980410587),(155,16980476083),(156,8560320698774204096645),(159,139104060186785),(162,102762421305909871135760404),(164,292180448775620523464566497305),(166,1013431976446140573),(167,12952928308),(168,139102583947348),(169,9334921792243591536797),(171,1396146124611641369),(172,1139536611484385437),(173,139103590523068),(175,1117002664724045849),(181,881448370804924730888380129353),(182,20106967047816327990348181952717291537),(183,1013428127148531847),(184,125908511531209),(190,851279296895164548),(192,10367601624420723245078),(193,126457259958377),(195,76471679389618445088997536),(199,810742502202318980),(204,1032478869355378396349382189109),(205,9187455929888497270838),(208,8560329705974398263431),(211,100067437764742),(212,1035927981128999046),(213,117658012811350),(214,105563317608472),(218,70126147164364328548991125),(219,14362001473),(220,14362869846),(224,123155503390744),(228,900803496478711893),(229,102266259734690),(231,307042983687519092713074475045),(233,20106967047813607907172984244184227860),(234,1013431975909269663),(235,71335072983970160288530573),(239,284510456374389121731173684360022534103182),(241,1040457421293019305),(242,869298093920936096),(243,14362288214),(244,10330901843836389236756),(250,869296994543542434),(251,869296994543485073),(253,139102583201877),(254,10604191774),(258,7748447747163028619411),(259,139104999710881),(260,100067639189659),(262,12885696576),(263,841827035254919523731119710245),(265,123709555335328),(274,10201079832),(278,819741999438700567),(289,1013427028039835801),(294,262470492037476332793527459884),(309,16040648878),(310,1108009767241474203),(315,16913006716),(316,139104999997649),(318,2109588500407897874208609993408520),(325,1139514621721690274),(327,623991905946996022877976330372),(331,136904701575337),(333,16711688304),(334,11363577191111229612061),(337,1121524411662205030),(338,869299742987010207),(342,105565935476894),(343,105015575683230),(354,84628054328757533280468999),(355,11363649242107861958661),(356,1031441426146336915),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(362,136901278638132),(363,13134590742770001485897),(369,972894631594926281),(372,574474000446768720772995268740),(373,123709488275589),(376,1031444175731146949),(377,954875284611965060),(379,586853704731496090487578239174),(381,13872496536165005320245),(396,963883583378350214),(397,1035941177416278150),(399,8449424029661579591814),(409,69823436013043914066395305),(416,923326993851793540),(418,932334193106534532),(420,986377388634980484),(421,119860593524899),(425,881448370657337264750505599044),(430,6896306497859711949325325142630420),(433,108203214755541699263078479),(442,1044961022799618212),(462,981902380739747986),(466,12544200349672429617172),(469,70126220933327874010955926),(472,9224493560170953719986),(479,56494340006368608151984496294695583748),(488,999917878962077846),(491,1013428127551529110),(498,900803496478711895),(507,12952993816),(512,1121531562716487881),(521,1117002664724062233),(522,136902151045144),(525,103366404595866019574505497),(527,8412688192243150454984),(533,9334921800490532733085),(535,2031713),(537,136352395354232),(556,11363739315200122454036),(558,15436906723),(560,9150485859658302169097),(561,105565330874422),(565,8781695141208258961583),(566,107598678058758090038738980),(578,108203214796074095909396553),(579,75264118746180302954217619),(581,97),(593,1835176),(599,15033376864),(609,1013428677374386329),(614,7895918079571503816727),(615,7342691439533838475398),(617,881448370989392170525762625604),(618,11363577185613537116185),(622,130307430383788),(623,138554371571884),(625,1139534415481462938),(627,16040902862),(628,16040706222),(630,139104999710901),(631,11363577188362450542617),(649,123709488226505),(676,138555311210682),(680,139104060145787),(702,16912425057),(705,1121501871673942040),(706,2810165),(707,1751958533056086060),(708,14647012062339038109700),(709,3547447),(714,3547445),(716,74357498236005667501957255),(721,3514649),(722,3547417),(724,3514655),(731,10367453008382134755353),(738,119687567270473414545522717),(739,1031443076219043973),(743,16913006713),(744,80273342496875),(747,12885925952),(751,3481929),(754,2924873),(755,130568490055422470280331314),(756,92368775725188),(757,954843394345042004),(759,3416405),(768,9298203974172413624516),(769,1139516821281816738),(770,864771401797632064),(771,80273342496880),(772,963850593599782998),(773,812122821762932697843544301585),(774,3416421),(775,3481957),(776,257522057164172478927826354196),(777,3383655),(779,3137895),(783,819735405523927094),(785,124826092412252981700476978),(787,684627416702812184),(788,810728206269186100),(789,657604719426961424),(795,1117012568181407864),(796,8560329705973257527462),(800,74357239914028594649227462),(807,139104999997644),(815,8744783615018199654548),(821,1139536064547561620),(829,1013429776953188487),(833,65894390187793823386845316),(838,299617156656059775173943246868),(843,711649014467035166),(846,105564391481441),(848,1040445326731427912),(851,16980082797),(860,125357748330601),(861,139101979844796),(870,2064505),(871,103366958002694580072947734),(872,138555109081201),(873,9261373529272213880982),(874,1139548157497426082),(876,136353804632183),(878,123709488275652),(893,1035947774888738918),(899,7261716721353962852075719434764389),(909,981897982156210240),(933,93696104730988573316341785),(934,139104999801005),(936,2454463750953809558968432324689928),(938,107598678076773038438522948),(940,1116972980930379896),(971,9187491977934352736390),(980,3383607),(981,2393542229418190921537392270819348),(983,30225580658762184805892100),(989,11437512784544503603222),(991,10268639296),(995,9150310206077084893214),(996,103669669072943054303297556),(997,136904701575369),(998,881448370657337257603008897060),(999,1049444274347475008),(1000,8707894651363880632489),(1003,8053587992),(1005,119860593524904),(1008,3088693),(1010,1139516820744863892),(1011,3416373),(1013,217903139613466041255649902612),(1018,16643981377),(1019,102762974708232081482604564),(1020,136904768807128),(1025,1139540463466348708),(1030,9335160511064878760114),(1031,8412616123095850721344),(1032,136903560536150),(1033,136904768676053),(1035,11363577184513824161817),(1036,26599504225741491178561561),(1037,2039905),(1038,2695449),(1042,1376353),(1044,9076811514592278274246),(1045,217903744076384856869003640854),(1047,1835073),(1048,972895730301067411),(1049,8560320698775009263749),(1050,9076811516241478590614),(1054,108312969494662),(1056,1013428677173125280),(1057,1013430327178879136),(1059,10201538584),(1060,9335065929974206136480),(1061,8302021240249378193558),(1066,9076870068535266418886),(1067,1117019159479066735),(1069,26599504225741491111436313),(1070,13134604256868827963460),(1072,7969961829224622252167),(1074,4300366067002634613973448747712537),(1075,2941239),(1076,136903627808916),(1078,119860593524848),(1079,1067478469435760772),(1081,8302007724501753921695),(1083,16912810097),(1084,1376377),(1085,16912810105),(1089,4990042280206309504225034221305990),(1091,1121526065091354820),(1092,9076770979996407218326),(1098,954873083440341017),(1099,118761551708293),(1104,972894630990553221),(1105,68009715161149554038136982),(1106,1013428677843878047),(1107,93091568137790504300855325),(1109,139104060186781),(1111,67),(1113,9076770979996205965462),(1114,93696104730988573517668377),(1116,136904701681880),(1118,9076798002144061571207),(1119,130307430326444),(1120,1117009261793714201),(1121,136904768757975),(1122,574473397570472581674774593668),(1123,1013431976445862045),(1125,9335174021313803755668),(1126,118211795853513),(1130,1130525566757953671),(1141,1139529467276435661),(1143,9076798003793396162710),(1144,138555109671032),(1148,1121531562716569813),(1149,810733705034899477),(1155,864795044384989340),(1158,117111478493317),(1161,9335097462319832539309),(1164,15906668685),(1170,68010121106629811141673120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2686332,get4 s2686332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2686332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c4026806f059d 0xfec02480330032 0xcd415e86ba809b 0xfec42083830082) (w 0x140c014406f861e 0x9c37f853107aa 0x1f9c277402787f6 0x55c35d85c904e2)) (q (w 0x1cb43568715066a 0x9c25d805b0cfe 0x5741c180330032 0x9e18783fb1082) (w 0x1bba014c4fb0da5 0x233401387710976 0xfec187802909da 0x1c6014854e804f))) (q (q (w 0x23ec42383ef0079 0x9c28e80670dde 0x21040b181410066 0xbdc24a802909da) (w 0x16c02388cd09ae 0xfec0388359066a 0x9e037830f0706 0x205c27781cd00e9)) (q (w 0x17242e587e70b52 0x1f9431481ff02ae 0x540b980d30542 0x17442f586970c56) (w 0x9c1a086270c3e 0x59c0b1842d0186 0x21041c1844d02ba 0x22bc026834d119a)))) (q (q (q (w 0x561fd80330032 0x52013c3ef0a79 0xf5a026c0130012 0x13202dc03103d2) (w 0x3ba026c3fb0092 0x144c02640678006 0x5c2b2879e80df 0x26617883ac80eb)) (q (w 0x1c7a061c2590bd1 0x11e2063c7210002 0x20bc10640cd8956 0x5e424840ed888e) (w 0x4406140fd82ea 0x1b7c330800d000e 0x40e2b686048187 0x4961b182fd0645))) (q (q (w 0x3400381030185 0xdd2061c0dd0022 0x1ac206ec17902e6 0x161420d410384aa) (w 0x40c2b88604824f 0x40e00680070022 0x30422a812300a9 0x23202ac66b0042)) (q (w 0xfd402a408d870a 0x13cc35384688267 0x1d620aac14504e2 0x4400381030ad2) (w 0xff41e7400d801a 0x7ac27441038a62 0x1c6a0bbc491091a 0x15a431b857104aa))))) (q (q (q (q (w 0x341a08349068a 0x10fc45e41798bd2 0x6ce21d88bc8323 0x7a6436800902f1) (w 0xf8c1c5812709dd 0x7ae20288ca824f 0x17bc30687cd0745 0x60407c41f38a2a)) (q (w 0x1902025c04b032e 0xfa07cc5350626 0x54024821301b2 0x244175810502c6) (w 0x1520c0c393075e 0x96c40984b1090e 0x19202ac2eb04ba 0x20c04482350362))) (q (q (w 0x5a40e882ad0016 0x48c1488111120e 0x155c09b84550a8e 0xbac43783af0a9e) (w 0x107c1ad8355067e 0x14e41e984410dba 0x1561c9803f00aa 0x332032c43b11dd)) (q (w 0xc1c004408388b6 0xc06040898d06 0x4cc05a8104819b 0xff4175805503d6) (w 0x44616a86e280ab 0x364459818104b5 0x48e0248393025e 0x4be1be814704f9)))) (q (q (q (w 0x3ae29c80eb1069 0x1422099c4970ea9 0x24404a83d3083a 0x4de29a8854812b) (w 0x1ca02cc05f00b1 0x12b40d0405f83b6 0x2c066407388b6 0xeb42678420819b)) (q (w 0x6860f684e88303 0x23e22d84ad011d 0xd7a0d8c8c10cdd 0x13cc30841d183ae) (w 0x14dc188859883af 0x8c40d0848e83b7 0x8120f5c537013e 0x7b411a42018466))) (q (q (w 0x7b629b81a308d6 0x8d41b9826703d5 0x80c22d85370c72 0x26c1cd83970a06) (w 0x11dc1ac84de83d7 0xa0410d820588f2 0x140c0e2845b013e 0x123a04fc39b072e)) (q (w 0x14dc04f823103d6 0x9ac247409f88b6 0x71c29b845b0c72 0x80410f820483d7) (w 0x1424136854703d6 0x116c29b81c5013e 0x1b3437f409f8406 0x68c0e589130476)))))) (q (q (q (q (q (w 0x27c008845b033e 0x2440d08234833f 0x123c31c83730406 0x68629b845b033e) (w 0x62c23b81dd0441 0x3c42a2801283bb 0x1b34083874681e3 0x1804057832d089a)) (q (w 0x15241a1841d016e 0x26c18c850901e2 0x7b411b823b01ce 0xdcc0d081dd0396) (w 0x27c0cf8639091e 0x14dc002800b0022 0x1bca04dc20308b6 0x7b4274409f8aee))) (q (q (w 0x123c057c045062a 0x80c29b81a50c72 0x430440b788b6 0x2de04d80b70bd6) (w 0x18e2006c00d0db5 0x68c23584e50632 0x4e40da82210516 0x116c05b8003031a)) (q (w 0xa040e540b78406 0xbbc0ee822109be 0x4e423c8477036a 0x5d40d282cd031a) (w 0x14dc247848d08d6 0x3c604d820308b6 0xb40da81db0595 0x116c0c581dd08f2)))) (q (q (q (w 0x18e2083c09b0406 0x3c422d81a504d6 0x5d417485e882eb 0xbbc26f41758136) (w 0x5d40c6847908ee 0x2de08380b708b6 0x11416681390631 0x68c27281ed0c72)) (q (w 0x26c101845b016e 0xb2a022c00d01e2 0x63405bc4791066 0x123c24681a5059a) (w 0x114006809b08b6 0x5e430340f18a6e 0x2de05b818d0273 0x2dc0d280af0c71))) (q (q (w 0x3404d820308b6 0x2da022c0f1008a 0x17a2057c45b0136 0x26c05780070472) (w 0x14dc18b8598815f 0x11dc14084de816f 0xb441e82ef0442 0x11e2016c45b0596)) (q (w 0x41c0e5802d063e 0x12440f180fd0346 0x2bc04d82030a6e 0xb622d8045016e) (w 0xe64284854d09bd 0x6d417782210012 0xb340c6847908ee 0x26c1018537020e))))) (q (q (q (q (w 0xc3422d80b7015e 0x26e022802d0626 0x1c0b980dd1189 0x2bc016830d0136) (w 0x1e22d8045016e 0xb600384ad0df9 0x1bfa022c3991019 0x1c25684ab0afe)) (q (w 0x12b411b86e7005a 0xfcc3ae4007800e 0xb6209877b07ca 0x26e2a4834709d1) (w 0x19c2057c5cf11e1 0x1bfa05bc66f0002 0x43bd40398072 0x2e41a240dd8ee2))) (q (q (w 0x59c01d40f18166 0x29e05380fa81fb 0x3aa07dc4db0241 0x3cc01640eb8882) (w 0x41e20182e2805b 0x5aa090c3990365 0x1434013416b8a2a 0x5ce16c81f2804f)) (q (w 0x77a096c50f0259 0xfcc0b6417586de 0x4be028812e82db 0x48a025c0d70095) (w 0x4366412387ea 0x98c130822882f3 0x1e3c2b4878c8317 0x67e00b8776831b)))) (q (q (q (w 0x40a0d0c5710f19 0x10fc289844d004a 0xa8c37b41038df6 0xff429885410ae2) (w 0x6ce144873f033e 0x1cfa081c3fd0205 0x40c42481630342 0x1240d985530a06)) (q (w 0xc6a081c19f07fa 0x113446a83cf0706 0x67e28184fb067e 0x1c02081c1030319) (w 0x207407b418d802e 0x1b3a0d0c0510c16 0x1d220d9c38b0f92 0x2b40a241b58ae2))) (q (q (w 0x1c0412a827683b7 0x1c0412a81b483bb 0x77e1258110836b 0x1e7a0f1c31902ed) (w 0x14a0bcc1dd02f2 0xe941d3838d071e 0x7ae06b82c480a7 0x7b602881470ea1)) (q (w 0x44438a85690e25 0x7ce1a580888223 0x3a100c2470221 0x1bc20c8c1210322) (w 0x157a101c6ef1026 0x20643554205885a 0x2334289886c841b 0x1dbc36682118092))))))) (q (q (q (q (q (q (w 0xfc41f787790efe 0x21b210bc3db07d2 0x1240ae884100b6 0x2124436405b87f6) (w 0x8661fd80490062 0x8640a0815d0419 0x8361fd82110ede 0x168c0ab805b0d55)) (q (w 0x13bc2de85c30f52 0x8343b78271015a 0x5c3bc83fb0422 0x85c366856b0efe) (w 0x16e14d87650f36 0x8a40c581e10235 0x16c070411b8456 0x21ea02dc0bf029e))) (q (q (w 0x22205fc23d0032 0xfec073883100ca 0x5c0f340898a72 0x10141fe80c681c3) (w 0x31e45c881b0e46 0x1b9412a85670e31 0x1b9a063c0c70e5e 0x15cc0638241048a)) (q (w 0x53e26f802e81cf 0x63c19f800303c5 0x221c041860103b2 0x20e255845b0a5e) (w 0x62e45c83fd0de5 0x62a0c7c3fd0091 0x8bc284418b81ce 0x140e2839d0a92)))) (q (q (q (w 0xcfc1a382f3029e 0x101420687970106 0x123c0d2848d000e 0x1bcc22d852f0956) (w 0x8bc1d841a59172 0x714002809b073a 0xcfc1a3814f051e 0x14bc24881770346)) (q (w 0x101400384ab08b6 0xd640a7409b881a 0x26c13581c3005e 0x12ac22d840d0106) (w 0x22e40d286f3000e 0x27406380e70316 0x1e06382450316 0x914391825508c5))) (q (q (w 0x34412a8718805f 0x66c38f8721094a 0xbc223840507fa 0x1c392872907b6) (w 0x12c43fc82450e56 0xbe1c28454800f 0x1b9a041c0070dc9 0x1c041857b0482)) (q (w 0x31e22088c68137 0x20c00c80070151 0x1c37e809b03ba 0x34600386fc8137) (w 0x90406880070d39 0x1c04d86f30106 0x20e2b381dc800f 0x26e12c82550359))))) (q (q (q (q (w 0x19bc04d88f90ce5 0x26e258852f04b2 0x2da068c2550b05 0xe7c06881dd04b2) (w 0xff43fc409b8136 0x964258809b0382 0x105404dc53b0fae 0x34645c86f4816f)) (q (w 0x2a2010c02108a9 0x1bba04dc09b016e 0x133205bc6ed05b2 0x19ec08040e781b6) (w 0x3fa080c38306fe 0x159c2eb40ff8012 0x4c00781e8829f 0xbe0b0802e8317))) (q (q (w 0xbc421803b0315 0x93c054402f82c2 0xee088824b0222 0x58639d83fd0e71) (w 0x1ce207fc00f01fd 0x5c37882550ae6 0x68e00b88108337 0x9540b08017036d)) (q (w 0x66c3b984050046 0x20bc39d4161802e 0x6962b8873a8337 0x6b60bf81d70fd5) (w 0x6920dbc2551049 0x206c3bf86f304aa 0x5860b081a587fa 0x7060b082970ddd)))) (q (q (q (w 0x88c3fc84b104b5 0x82c04d80f3000e 0x6dc0e1c1610076 0x1f2c01f86f2836f) (w 0x70c22f816104aa 0x3420e0c1b70382 0x7040e1816104aa 0x3e4281864e81a3)) (q (w 0x229207cc0490316 0x50442441c182ba 0x13bc44a80f504e2 0x17242e587e70b46) (w 0xe7c34c80d302ae 0x1bcc07c81c1015a 0xec12a88b90346 0x3440b0809b000e))) (q (q (w 0x5843e581c3036e 0x1bbc09386f0800f 0x3461fe88a48137 0x1c07cc5630369) (w 0x1e00381dc824f 0x49c37e8255029d 0x159c3a24007800e 0x3e60ee825501f2)) (q (w 0x49e35484410ee9 0x1b612a806d0e69 0x150429880170371 0x1b425d8255081a) (w 0x14c441440f981f2 0x170c2c380aa82c3 0x1ac0ca80b705b6 0x9cc13d882b0366)))))) (q (q (q (q (q (w 0xe2c0bc8511015a 0x1ba437780230136 0x7fc295831d0df2 0x1ae37882ff01b6) (w 0x21da021c0430351 0x110c3ed845511d6 0x1ac2028109089e 0x92c37283e70222)) (q (w 0xac41db82410fae 0x1bf400386f70a76 0x344378406b82ba 0x2492035c15d00d6) (w 0x1bb420688730212 0x1112035c15d00d6 0x1f6c08381290726 0x158c0c6409b80d6))) (q (q (w 0x43205bc6fd0157 0x1bc2068c5310726 0x21da05bc0d1016e 0x2dc04d80d5026a) (w 0x48c43b409b8dfa 0x14c41258257097e 0x1ac405586f10406 0x26c1cf86fd000e)) (q (w 0x3d428988948137 0x2ae07e864b028e 0x154c2a18205033d 0x13bc13880ab0fb6) (w 0x162c3f385a30c86 0x22d405685c90b96 0x198c15081df01a6 0xcc37283fd031e)))) (q (q (q (w 0x1a6438080190046 0x148c04d86ef00d6 0x1bf400386f709c2 0x8e25186fd0ac6) (w 0x7b2035c52103a5 0x205a04dc52101a6 0x165427a84f306ba 0x2b431785ef0c6a)) (q (w 0x102c173812a8157 0x2a601180a8816f 0x2a605488790dfd 0x97a060c20b0181) (w 0x82c10440d18416 0x326064811081ab 0x44205dc0bb0221 0x82c03440db89da))) (q (q (w 0x3f6105886480d3 0x362084c20b11f5 0x82c08240d98416 0x446105817c820b) (w 0x74202ac20b00a9 0x82c06641238416 0x2de10580b6819b 0x4a616f87f7058d)) (q (w 0x6c1d484f7102d 0x1c3b5401b803a 0x7fc453401d8ee2 0x5e602880a68257) (w 0x5f642482130315 0x10ca05cc0b90b8d 0x22205fc241017e 0x113a044c011119a))))) (q (q (q (q (w 0x5a6226838702d2 0x228448680090876 0x14e408683fb01d6 0x4e446680bf0726) (w 0x2241fd839310c2 0x16c36686d08013 0x2fe1c981068113 0xf4400881810025)) (q (w 0x225c08280c107ae 0x2fc1c983fb09f6 0x1d1c00a86d08023 0xf52075c79b0ae2) (w 0x644077806503e6 0x1082032c3fb021a 0xf5c08f834b0876 0x19427d80ef0596))) (q (q (w 0xf5c425800e81df 0x222007c30f07f6 0x22fc2aa8169063a 0x22608981c504d2) (w 0x22421085130315 0xeb4077800f079a 0x19427d8531112e 0x240b8839307f6)) (q (w 0x444774009817e 0x2441eb80130876 0x2fc1fd800b0192 0xfec44b81388017) (w 0x2c004816f0726 0xb2c071800e8013 0x243405980c3075a 0x2fc1c983fb01e6)))) (q (q (q (w 0x3ac0a6807c8017 0x3c1e680b51142 0x2c0048531017e 0xfec450813907f6) (w 0x3e0058009016a 0x2d400781910271 0xfec00580091142 0xfec1d780bf0726)) (q (w 0x16c3a240098726 0x3e070801c8017 0x76a008c0190149 0x20443bd401380ee) (w 0xc2c078804e80b7 0x3402c840b066a 0x2ba027c2e70592 0x130c3c140658562))) (q (q (w 0x102c2be80af0aea 0x19437f831d0016 0x3fc05d812309ae 0x18c19d84b5009e) (w 0xe54283840b05ce 0x13e164800d00b2 0x18e05b84b50dfd 0x1f440c2835709bd)) (q (w 0x13c28382e7017a 0x27c380406380c6 0xb241ca800d0202 0x3fa031c063009e) (w 0x1f4419b835706d2 0x141c20582e70972 0xb240068059072a 0xe4c04e404f809e)))))))) (q (q (q (q (q (q (q (w 0xdc05d804f00c6 0x8b40738720806f 0xe5c1ca80fe809f 0x18e00b877a80b3) (w 0xff40b081210635 0x67c01240658a62 0x9628183cf089a 0x196003834700c9)) (q (w 0x5ca044c0b10251 0x1162048c5ef041e 0x46a04ec2fb0fc2 0x1a3431a81430b16) (w 0x34c17d809d00d6 0x3e4011409f83fe 0x29609a818a8047 0x59442080370486))) (q (q (w 0x7ec0d54037881e 0xdc0a840af8002 0x8c33f4037815e 0xdc00b86708047) (w 0xcc2b48022806f 0xac418e800b006e 0xc3419980a88047 0xde1fd83590706)) (q (w 0x10c020808103dd 0x154c2a380290396 0x59c15e82bf0572 0xbdc19a81bd001a) (w 0x3ec0e080090446 0xfec420838306b2 0x135c01b833f09ce 0x157c2b488568053)))) (q (q (q (w 0x28403482008083 0x8c0798061002a 0x185c02040158012 0x1f1c3c582a10e0e) (w 0xcec24a85690a4e 0x150c2a38115002a 0x70402484470a0a 0x21040b1835909ae)) (q (w 0xdc21682b10016 0x113401483c90796 0xc7407c838307f6 0x125c4338706802b) (w 0x1e2c3c782a10e96 0x36c0ff85690f8e 0x149c22380f9002a 0x2c26b88410046))) (q (q (w 0xdc1fd82b1063a 0x19a00ac0a90052 0x540374005800a 0x5409f8030802b) (w 0x13409f88408047 0x561fd80150046 0x5407c80e100c5 0x2a200ac0a9063a)) (q (w 0x8ac0c981ef03e2 0x1eac2ce82930f52 0x34011c1cb01ea 0x13642a386d9005a) (w 0xaf42ab855300ae 0x10fc1bc8377009e 0x5040ff80150446 0x8a014c21302ba))))) (q (q (q (q (w 0x13642a386d9005a 0x88c2ab855300ae 0xaf400681ff002a 0x5740a08223009e) (w 0xb608283d08047 0xdb41b4802305d6 0x90c014844d06de 0x8e051821302c6)) (q (w 0x107c014c503040d 0x84c19f80150046 0x8c01483ae8047 0xfd403140238426) (w 0xfd40708023080a 0xda401640238046 0xfd40a6844d075e 0x19c421f82eb0726))) (q (q (w 0x8e1218023002e 0x211c014c03301c1 0x4240aa812a805b 0xfda018c2d90cb6) (w 0x954054402d805a 0x8c0d180dc806f 0x120c2a185e68083 0x182c13883a10aa6)) (q (w 0x177c2778053064e 0x16842d287e70bde 0x146429581ff0b3e 0xdf40cb849f015a) (w 0x56415588a28087 0x3dc05380cb0d2a 0xd8432c84610086 0x2b43ca86df0ece)))) (q (q (q (w 0x54011877102be 0x1f1c356879b005a 0x1f1c08c82b1088e 0x1962021c2b1088e) (w 0x20640a081470232 0xd44211824c809b 0x14c113860b039a 0x1ea42ef84ef09aa)) (q (w 0x16742d087e70bde 0x52c0bc804b0b3e 0x146429581ff115e 0x7ba025c49f015a) (w 0x5640f281f10556 0xdb402586950512 0x1e6c021845106de 0x1e5436f876706c2))) (q (q (w 0x111c3e381190cb2 0x57c02686ad0562 0xb407980d10ee2 0xdc00a80230446) (w 0x1e2a020c041087e 0x61a020c041006e 0x124415284e5034e 0x1cc256808f091a)) (q (w 0x13435687c70152 0x10fc22d85350626 0x1b7c3c5878f02be 0x10400e803701ba) (w 0x5415884470446 0x68200ec02d0046 0x19641d584a50196 0x7e40dd81af0f36)))))) (q (q (q (q (q (w 0x1dc16b879a8083 0x168c04483a903d6 0x172c3f385ef0c1a 0x1e5428b83610b92) (w 0x1b52021c2d9015a 0x1eec06583d90a06 0x149c30182c10526 0xac422387c70086)) (q (w 0x1b7c18980410a6a 0x10fc05682d90152 0x543b3877102be 0xb400e802301ba) (w 0x67415580928097 0xc4c020804b09ca 0x2b406e843f02be 0x1dc405486ad05b2))) (q (q (w 0x543b3801d0046 0x39408b4041805a 0x180c03f88a30276 0xd1c160842b04fe) (w 0x7c2ab404b887e 0x117c19f804b0576 0xac422387c701ba 0x7401186df0d5a)) (q (w 0xca42f28132803f 0x11442ab837b09a2 0x1e6c25e81bf008e 0x18440bd851708be) (w 0x126c16c80ad08ae 0xadc15a80410f1e 0x7fc11381930152 0x10c293801f0526)))) (q (q (q (w 0x57c15884470f8e 0x743b880150ece 0x8c06e843f005a 0x1dc40af843f009a) (w 0xb4011801501ba 0x1b4376401d806e 0x74011802a803f 0x110c0ae81188083)) (q (w 0x3440fa81748087 0x13640e382ab02a6 0x136455815908a2 0x151c15281f50095) (w 0x155c2a980d109b2 0x88c254868d04e2 0x148429d80f303fe 0x2b400e81fb07e6))) (q (q (w 0x60a027c02d0082 0x52c01e8495026e 0xdb41b4865700a2 0xfcc22886930702) (w 0x88c026804f087e 0x148429d80f3002a 0x10fc01680ad0a1e 0x7f400e804103f6)) (q (w 0x1aaa027c01d001a 0x59c0ae864702da 0x143c290804f0282 0xb402080ad003a) (w 0x21741a98012809f 0xb64055817f0122 0x4e317860d0bde 0x4c028c5690f11))))) (q (q (q (q (w 0x27431a85a503d6 0x14840ff80270d1a 0x13c05683f30a1e 0x740208361005a) (w 0x7400a804f0d72 0x37c0ce81588027 0xc4c22d81430922 0x340c188190a6a)) (q (w 0x125425486fd0d72 0x7ec01683f3002a 0x13e009801d0082 0x1ac32981410231) (w 0x4c027809f0136 0x1040fd80ad087e 0xb4158854b07e6 0x4e00e850f0a42))) (q (q (w 0xe8404584190331 0x2ac0bf83bf08d2 0x13406b84d10ebe 0x88c347811b1156) (w 0x14ec0798361088e 0x1a340fd843f0d86 0x18d42c5809d03fe 0x9c317860d0bde)) (q (w 0xfbc04f86a302ba 0x7428785210ec6 0xb4011875b015a 0x54009854b0562) (w 0x52c02186508083 0x1d8c1f7809f0d46 0xb4056850f0a42 0x8c3ad854b0562)))) (q (q (q (w 0x1040098015003a 0x1ebc2e283be8087 0xd400d80cf0b12 0x104021803d025a) (w 0x18bc0e685950bde 0x9c346809d0c6a 0x14841b081ff115e 0x741f787630a1e)) (q (w 0x54009875b015a 0x12a00dc02d0046 0x23c24882a5034e 0x14d4350845b00e6) (w 0x14ec0ae81830072 0x9e35c84950d86 0x58c0a3811d08a1 0x9c35180fd1032))) (q (q (w 0x7ec1f7843f0036 0x74009875b0002 0x541118023005a 0x6e24a88c28027) (w 0xac4005c5690015 0x43ae801b0ece 0x26435c401b802a 0x1d741c983f50092)) (q (w 0x1b4042401d802e 0x7600e8767000e 0x5400e801b0eb5 0xf0c228401b8026) (w 0x155c0bb82bd08aa 0x14d422d80c509ae 0x138c06a8044803b 0x8c00e818a8047))))))) (q (q (q (q (q (q (w 0x1ae40c1845b0a6a 0x125400980150446 0x9c0fd800e804f 0x1de2007c01b0942) (w 0x36435c4027802e 0x9c01983f50092 0x4c00a84a9001e 0x7431b400f8036)) (q (w 0x1e3c29a845b0046 0x1254111879b093e 0x76009801b001e 0x9e00382550109) (w 0x1e6c00e84a50f15 0x3c00d8015004e 0x6c12a80628037 0x16a007c0a9001e))) (q (q (w 0x16dc0bc401b802e 0x6c200ec2710d2a 0x1d6a013c53b07d6 0x11a2013c0270392) (w 0x1a8c35482d90156 0x2a016c62f0c1a 0x9c4423868d07e6 0x124051818b0d76)) (q (w 0x1b741c983f5075e 0x3c00981ff0562 0x2e00d80e10a42 0xfd402480d9007d) (w 0x2e00980150016 0x1d9c3b888c11031 0xaf40ad84be8037 0x1c29882550a82)))) (q (q (q (w 0x50400d87c6806b 0xe41fe80348073 0xd600a82b1088e 0xd40c580650071) (w 0x4c00a82b1088e 0x246404684dc806b 0x154c2a2818a8073 0xabc01c84d7007b)) (q (w 0xa2407b82c1008e 0x1a542d181f91156 0x50c05485cb0cb2 0x34c00d8157028e) (w 0x1dc435688c1015a 0x4c00a82230ece 0x1c200dc00b006a 0x44400180050636))) (q (q (w 0x135c22a83551006 0x15040c584bf1092 0x14c41fe818f04aa 0x54111801b000e) (w 0xe00580350026 0x6fa002c3fd0381 0x174011819308de 0x3a41e3822b0312)) (q (w 0x16f409e87a90196 0xa94277807b01a2 0x1d342a782710c06 0x1dc40ff82230aa6) (w 0x7dc2a28527089e 0x1422880150712 0x43c220800b006a 0xc009818b09c6))))) (q (q (q (q (w 0x62c2a2864f001a 0x742ab401b8026 0xe141ab86591156 0x1dc446084510036) (w 0xc22080050ece 0x1f5c0058015006a 0x4ac32d40038562 0x512002c2710512)) (q (w 0x13cc0b1865f0146 0x19d416c803108d2 0x17bc2ab84d109ae 0x14336862f0c1a) (w 0x14f431a85950cde 0x148400a800b004e 0x1401e850f001e 0x18d42ca80130cde))) (q (q (w 0x5400580270a7a 0x16007850f0a42 0x134423484d700a1 0x165427782710aae) (w 0x2b41d484f30c6a 0x14f4317860d0bde 0xf4007850f0a42 0x165427782710026)) (q (w 0x9c29e8635000a 0x143c29080150016 0xf200dc003001e 0x1427782710026) (w 0x9c29e86350b2a 0x143c29080150016 0x1aa200ec003001e 0xd5c0ab812703aa)))) (q (q (q (w 0xedc00e855709ae 0x1427782710b16 0x9c29e86350b2a 0x143c29080150016) (w 0x155a00ec003001e 0x57422080a50216 0xb643b1809e8047 0x18bc3068469005a)) (q (w 0x14f4055845f015a 0x6a016c50f0a42 0x117c011802d08ce 0x13542778271003a) (w 0x165400982b10a96 0x2c013853d0c6a 0x3c2878521002a 0xc0158003000a))) (q (q (w 0x7ec02d40038016 0xc0a880030002 0x101c3b840018016 0x154c2a2825702fa) (w 0xa401980af02ca 0x2bc0a840038002 0x1e2002c0010066 0x1640fb83af0166)) (q (w 0x23ac1c4805f0316 0x101c01084550172 0x9fc1448603000a 0x3400081650006) (w 0x2a2000c0150026 0x5aa000c0010402 0x91405440038936 0x400c8720800b)))))) (q (q (q (q (q (w 0x15c42b787390ee6 0x12dc054400b8ef2 0x3e12c80a8801b 0x2a009c4bb0151) (w 0x25c04a400b802e 0x260048054802b 0x222200bc4fb0049 0x73a00dc3931106)) (q (w 0x115c001846d024a 0x862b584ae803b 0x8403e80010021 0xb7426940118d9a) (w 0x14c400984008043 0x9616f81ac8047 0x177430a860f0039 0x146410a81310b82))) (q (q (w 0x117400a401d85b2 0x22cc46681710316 0x41406680c10036 0xfe443488970726) (w 0x5629880070726 0x150200dc1030ef9 0xfe4013c531001a 0xa4004882e8053)) (q (w 0xa6041800f010e 0x1d9429583ed0291 0xae33e86ab0e56 0x3c00280130ae2) (w 0x20bc1fe8541018e 0x14c400385730036 0x21a00dc0830052 0xfb400e4029802a)))) (q (q (q (w 0x108c213827503fe 0x1cac3c487650a46 0x15c4457878d0d26 0x340098109044a) (w 0x1c2a08005092a 0x159c41783fd0a62 0x1fd4007801b0052 0xdc076873a8037)) (q (w 0x10bc3c0401d8036 0x1cb200ec01d0053 0x1b44000c0010032 0x7400d87470033) (w 0xc601b802d8f36 0x5e226801704f1 0x5c220885b0d3d 0x4c38c873507da))) (q (q (w 0x63c2a08005001a 0x1a2c39b842903ba 0xff42988007002a 0xb6409740158cd2) (w 0x1cd4069873707da 0x1a7c32687190012 0x125400687cf0026 0x1504063802f000a)) (q (w 0x19a41fe853103ba 0xb401880150e8a 0xc40a7801b003a 0x4c00d87be8027) (w 0x1e6c00c80288027 0x563cd85710e8e 0xdc00a4017834a 0x12943c2401b81da))))) (q (q (q (q (w 0x240cd401d893e 0x1cfa004c037004e 0xa601b80070ae2 0x9c426885510c45) (w 0x1214010800300ee 0x184c30781eb09de 0x17b42f885a50b2a 0x115c1d280250bea)) (q (w 0x203c28c80ad07da 0x7439b87410e7a 0x15c429581ff000e 0xc2b887188007) (w 0x240138029006e 0x8943344003800a 0x6c01b80130006 0xa72001c015002e))) (q (q (w 0xe9434985f50b2a 0x1cac01582d9018e 0xfb400680050f12 0x1d143b78541015a) (w 0x1c33e878d0efe 0xc0048531006e 0x6c00b80150026 0x1601b814e8007)) (q (w 0x7c001801503ba 0x3c00a4003802a 0xe00a80230006 0x1e00180750ef5) (w 0x1e6c00380190f01 0x1e3cd85710e8e 0x63cf80010e8d 0x1c0ee80030015)))) (q (q (w 0xc00280068007 0x1e6a001c03b0022 0xc3c040058022 0x12003c48b0022) (w 0x262b880058006 0x2002c5630009 0xc00480070022 0xa)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h63 h64 h92 h110 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2686332 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1251 57),Z2257,Z3742⟩,⟨(R Z348 u69 69),Z1533,Z2604,Z3938⟩,⟨Z621,Z1774,(R u121 Z2939 121),(R Z4032 u20 20)⟩,⟨(R Z906 u20 20),Z2046,(R u64 Z3284 64),Z4138⟩⟩,⟨⟨(R u65 Z63 65),(R Z1339 u122 122),(R Z2325 u110 110),Z3830⟩,⟨Z455,(R u63 Z1572 63),Z2655,Z3968⟩,⟨Z700,Z1828,(R u57 Z3003 57),Z4055⟩,⟨Z972,Z2122,Z3436,Z972⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1427 92),Z2415,Z3883⟩,⟨Z506,(R Z1656 u128 128),(R Z2698 u120 120),Z3993⟩,⟨Z777,(R u101 Z1890 101),(R (R Z3099 u122 122) u128 128),Z4073⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2195,Z3568,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z183,(R u21 Z1449 21),Z2545,Z3921⟩,⟨Z532,Z1735,(R u63 Z2811 63),Z4013⟩,⟨Z818,Z1958,(R u64 (R u63 Z3265 63) 64),Z4107⟩,⟨(R u21 Z1140 21),Z2226,Z3658,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1282,Z2263,Z3767⟩,⟨Z402,Z1542,Z2618,Z3944⟩,⟨Z647,Z1797,(R (R u121 Z2945 121) u122 122),Z4038⟩,⟨Z925,(R Z2060 u120 120),Z3321,(R Z4144 u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1364 u28 28),Z2348,Z3841⟩,⟨Z472,Z1585,Z2664,Z3973⟩,⟨(R Z722 u110 110),Z1844,(R u57 Z3013 57),Z4059⟩,⟨Z986,Z2141,Z3465,Z986⟩⟩,⟨⟨Z146,(R u92 Z1432 92),(R u64 Z2451 64),Z3899⟩,⟨Z511,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3997⟩,⟨Z783,(R u101 Z1898 101),(R Z3155 u127 127),Z4077⟩,⟨(R u85 Z1069 85),Z2207,Z3574,(R u85 Z1069 85)⟩⟩,⟨⟨Z193,(R u85 Z1481 85),Z2562,Z3925⟩,⟨Z556,Z1753,(R (R Z2856 u120 120) u127 127),(R Z4020 u20 20)⟩,⟨Z824,(R u101 Z1985 101),(R u64 (R u63 Z3269 63) 64),Z4114⟩,⟨(R u85 Z1166 85),Z2233,Z3668,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1309 u28 28),Z2268,Z3783⟩,⟨(R u65 Z434 65),Z1547,Z2644,Z3952⟩,⟨Z663,Z1801,(R u57 Z2952 57),Z4044⟩,⟨Z932,(R u57 Z2080 57),Z3328,(R Z4154 u120 120)⟩⟩,⟨⟨Z87,(R u92 Z1372 92),(R u63 Z2394 63),Z3861⟩,⟨Z479,Z1606,Z2682,(R Z3982 u20 20)⟩,⟨Z747,Z1856,(R u121 Z3028 121),Z4065⟩,⟨(R u92 Z1023 92),(R Z2167 u122 122),Z3505,(R u92 Z1023 92)⟩⟩,⟨⟨Z159,(R u92 Z1436 92),(R (R Z2485 u110 110) u128 128),Z3906⟩,⟨Z516,(R u101 (R u65 Z1704 65) 101),Z2753,Z4003⟩,⟨Z804,(R u37 Z1910 37),(R (R Z3206 u122 122) u128 128),Z4093⟩,⟨(R u85 Z1104 85),Z2218,Z3613,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1500,Z2579,Z3930⟩,⟨Z562,Z1758,(R u57 Z2922 57),(R Z4024 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),(R u64 (R u63 Z3273 63) 64),Z4121⟩,⟨Z1213,Z2242,Z3712,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1314 u28 28),(R u37 Z2284 37),Z3789⟩,⟨(R u65 Z443 65),Z1565,Z2649,(R Z3963 u20 20)⟩,⟨(R Z670 u69 69),Z1813,(R u57 Z2956 57),Z4050⟩,⟨(R Z957 u20 20),(R u121 Z2102 121),Z3359,Z4159⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1422 92),(R u63 Z2401 63),Z3868⟩,⟨Z500,(R u92 Z1638 92),Z2689,Z3986⟩,⟨Z773,Z1869,(R u121 Z3041 121),Z4069⟩,⟨(R u92 Z1030 92),Z2188,Z3522,(R u92 Z1030 92)⟩⟩,⟨⟨Z176,(R u92 Z1440 92),Z2511,Z3915⟩,⟨Z521,Z1726,Z2797,(R Z4009 u120 120)⟩,⟨Z810,(R u101 Z1937 101),(R u64 (R u63 Z3214 63) 64),Z4098⟩,⟨(R u85 Z1109 85),Z2222,Z3645,(R u85 Z1109 85)⟩⟩,⟨⟨Z332,Z1517,(R Z2591 u122 122),Z3934⟩,⟨(R Z590 u28 28),Z1765,(R u57 Z2929 57),(R Z4028 u20 20)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1999 101),(R u64 Z3277 64),(R Z4129 u120 120)⟩,⟨Z1225,Z2252,Z3718,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),Z2260,Z3746⟩,⟨(R Z352 u69 69),Z1536,Z2610,Z3940⟩,⟨Z622,Z1785,(R u121 Z2940 121),Z4034⟩,⟨Z920,Z2048,Z3317,Z4139⟩⟩,⟨⟨(R u65 Z65 65),Z1341,Z2336,Z3833⟩,⟨Z459,Z1580,Z2658,Z3969⟩,⟨Z709,Z1839,(R u63 (R u57 Z3010 57) 63),Z4056⟩,⟨Z980,Z2138,Z3437,Z980⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1428 92),Z2417,Z3886⟩,⟨Z507,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3994⟩,⟨Z778,(R u101 Z1891 101),Z3105,Z4074⟩,⟨(R u85 Z1060 85),Z2201,Z3569,(R u85 Z1060 85)⟩⟩,⟨⟨Z187,(R u21 Z1452 21),Z2551,(R Z3922 u20 20)⟩,⟨Z547,Z1749,Z2812,(R Z4017 u20 20)⟩,⟨Z819,(R u37 Z1959 37),(R u64 (R u63 Z3266 63) 64),Z4108⟩,⟨(R u21 Z1142 21),Z2227,Z3661,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,Z2264,Z3775⟩,⟨Z404,Z1544,Z2619,Z3946⟩,⟨Z648,Z1798,(R u57 Z2948 57),Z4039⟩,⟨Z927,(R u57 Z2067 57),Z3322,Z4145⟩⟩,⟨⟨(R u65 Z69 65),(R Z1365 u28 28),Z2353,Z3854⟩,⟨Z474,Z1587,Z2675,(R Z3977 u120 120)⟩,⟨(R Z723 u110 110),Z1845,(R u57 Z3014 57),(R Z4061 u120 120)⟩,⟨Z988,Z2143,Z3488,Z988⟩⟩,⟨⟨Z150,(R u92 Z1433 92),Z2468,(R Z3900 u20 20)⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3998⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),Z3158,Z4082⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2214,Z3578,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z290,(R u85 Z1490 85),Z2563,Z3927⟩,⟨Z557,Z1754,(R u57 Z2917 57),(R Z4021 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),(R u64 (R u63 Z3270 63) 64),Z4117⟩,⟨(R u85 Z1168 85),Z2237,Z3670,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1310 u28 28),Z2273,Z3784⟩,⟨(R u65 Z437 65),Z1553,Z2646,(R Z3957 u120 120)⟩,⟨(R Z665 u69 69),Z1808,(R u57 Z2953 57),(R Z4046 u120 120)⟩,⟨Z936,(R u121 Z2093 121),Z3331,(R Z4155 u120 120)⟩⟩,⟨⟨Z88,(R u92 Z1375 92),Z2395,Z3863⟩,⟨Z489,Z1609,Z2683,Z3983⟩,⟨Z749,Z1865,(R u121 Z3029 121),Z4066⟩,⟨(R u92 Z1024 92),(R (R Z2168 u110 110) u122 122),Z3517,(R u92 Z1024 92)⟩⟩,⟨⟨(R Z164 u20 20),(R u92 Z1437 92),(R Z2486 u128 128),Z3912⟩,⟨Z518,Z1712,Z2765,Z4004⟩,⟨Z806,(R u37 Z1913 37),(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4095 u120 120)⟩,⟨(R u85 Z1106 85),Z2219,Z3632,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1507,Z2586,Z3931⟩,⟨Z565,Z1760,(R u57 Z2926 57),(R Z4025 u20 20)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),(R u64 (R u63 Z3274 63) 64),Z4124⟩,⟨Z1216,Z2243,Z3713,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1325 92),(R u37 Z2287 37),Z3792⟩,⟨(R u65 Z447 65),(R u63 Z1566 63),Z2650,Z3964⟩,⟨Z671,Z1814,Z2999,Z4052⟩,⟨(R Z959 u20 20),(R u121 Z2106 121),Z3408,(R Z4162 u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1424 92),Z2409,Z3875⟩,⟨Z501,(R u92 Z1643 92),Z2693,Z3987⟩,⟨Z774,Z1870,Z3052,Z4070⟩,⟨(R u92 Z1033 92),Z2192,Z3524,(R u92 Z1033 92)⟩⟩,⟨⟨Z177,(R u92 Z1441 92),(R u121 Z2516 121),Z3918⟩,⟨Z522,Z1727,Z2799,(R Z4010 u120 120)⟩,⟨Z812,(R u101 Z1938 101),(R u64 (R u63 Z3221 63) 64),Z4103⟩,⟨(R u85 Z1110 85),Z2223,Z3652,(R u85 Z1110 85)⟩⟩,⟨⟨Z334,Z1518,(R Z2592 u122 122),Z3935⟩,⟨(R Z591 u28 28),Z1770,(R u121 Z2935 121),(R Z4029 u20 20)⟩,⟨Z883,Z2011,(R u64 Z3279 64),Z4130⟩,⟨(R Z1232 u120 120),Z2254,Z3721,(R Z1232 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),Z2261,Z3756⟩,⟨Z399,Z1539,Z2615,Z3942⟩,⟨(R Z642 u5 5),Z1788,(R u121 Z2941 121),Z4035⟩,⟨Z922,Z2052,Z3318,Z4141⟩⟩,⟨⟨(R u65 Z66 65),(R Z1362 u28 28),Z2342,Z3835⟩,⟨Z463,Z1582,Z2659,Z3971⟩,⟨(R Z720 u110 110),Z1842,(R u63 (R u57 Z3011 57) 63),Z4057⟩,⟨Z982,Z2139,Z3439,Z982⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1429 92),(R Z2434 u127 127),Z3896⟩,⟨Z508,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3995⟩,⟨Z779,(R u101 Z1894 101),(R u121 Z3137 121),(R Z4075 u120 120)⟩,⟨(R u85 Z1062 85),Z2205,Z3570,(R u85 Z1062 85)⟩⟩,⟨⟨Z191,(R u21 Z1461 21),Z2557,Z3923⟩,⟨Z551,Z1750,Z2851,(R Z4018 u20 20)⟩,⟨Z822,(R u37 Z1961 37),(R u64 (R u63 Z3267 63) 64),(R Z4110 u120 120)⟩,⟨(R u85 Z1156 85),Z2231,Z3665,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1296,Z2266,Z3776⟩,⟨Z405,Z1545,Z2641,Z3948⟩,⟨Z657,Z1799,(R u57 Z2949 57),Z4041⟩,⟨Z929,(R u57 Z2070 57),Z3325,(R Z4150 u120 120)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1366 u28 28),Z2382,Z3858⟩,⟨Z475,(R Z1603 u127 127),Z2677,Z3978⟩,⟨Z724,Z1846,(R u57 Z3015 57),Z4062⟩,⟨(R u92 Z1017 92),(R (R Z2164 u110 110) u122 122),Z3491,(R u92 Z1017 92)⟩⟩,⟨⟨Z152,(R u92 Z1434 92),(R (R Z2482 u110 110) u128 128),Z3903⟩,⟨Z513,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3999⟩,⟨Z790,Z1905,Z3193,Z4084⟩,⟨(R u21 Z1081 21),Z2215,Z3579,(R u21 Z1081 21)⟩⟩,⟨⟨Z291,(R u85 Z1493 85),Z2565,Z3928⟩,⟨Z558,Z1755,(R u57 Z2918 57),(R Z4022 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),(R u64 (R u63 Z3271 63) 64),Z4119⟩,⟨(R u85 Z1170 85),Z2238,Z3707,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1311 u28 28),Z2276,Z3786⟩,⟨(R u65 Z440 65),Z1559,Z2647,Z3958⟩,⟨(R Z668 u69 69),Z1810,(R u57 Z2954 57),Z4047⟩,⟨Z954,(R u121 Z2096 121),Z3339,Z4156⟩⟩,⟨⟨(R u1 Z90 1),Z1393,(R u63 Z2399 63),Z3864⟩,⟨Z492,(R u92 Z1633 92),Z2687,Z3984⟩,⟨Z751,Z1866,(R u121 Z3039 121),Z4067⟩,⟨(R u92 Z1026 92),(R (R Z2169 u110 110) u122 122),Z3519,(R u92 Z1026 92)⟩⟩,⟨⟨Z172,(R u92 Z1438 92),(R (R Z2487 u110 110) u128 128),Z3913⟩,⟨Z519,Z1723,Z2777,Z4007⟩,⟨Z807,(R u101 Z1932 101),(R (R Z3209 u110 110) u122 122),(R Z4096 u120 120)⟩,⟨(R u85 Z1107 85),Z2220,Z3635,(R u85 Z1107 85)⟩⟩,⟨⟨Z308,Z1512,(R Z2588 u122 122),Z3932⟩,⟨(R Z588 u28 28),Z1761,(R u57 Z2927 57),(R Z4026 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),(R u64 Z3275 64),Z4125⟩,⟨Z1219,Z2250,Z3715,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1326 92),(R u101 Z2316 101),Z3810⟩,⟨(R u65 Z449 65),Z1570,Z2652,Z3965⟩,⟨Z687,Z1818,(R u63 (R u57 Z3000 57) 63),Z4053⟩,⟨Z969,Z2112,Z3432,(R Z4163 u120 120)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1425 92),Z2412,Z3880⟩,⟨Z503,(R u92 Z1644 92),(R Z2694 u120 120),Z3988⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R Z3076 u28 28),Z4071⟩,⟨(R u92 Z1035 92),Z2193,Z3563,(R u92 Z1035 92)⟩⟩,⟨⟨Z179,(R u92 Z1443 92),Z2537,Z3919⟩,⟨Z528,Z1729,(R Z2802 u120 120),Z4011⟩,⟨Z813,(R u101 Z1941 101),(R u63 Z3227 63),Z4104⟩,⟨(R u85 Z1111 85),Z2224,Z3653,(R u85 Z1111 85)⟩⟩,⟨⟨Z344,Z1524,Z2594,(R Z3936 u120 120)⟩,⟨(R u92 Z597 92),Z1771,(R u121 Z2936 121),(R (R Z4030 u20 20) u120 120)⟩,⟨Z901,Z2030,(R u64 Z3281 64),Z4134⟩,⟨Z1235,Z2255,Z3722,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1274 121),Z2262,Z3763⟩,⟨Z400,Z1541,Z2616,(R Z3943 u20 20)⟩,⟨Z645,Z1796,(R u121 Z2942 121),Z4037⟩,⟨Z923,Z2055,Z3319,Z4142⟩⟩,⟨⟨(R u65 Z67 65),(R Z1363 u28 28),Z2347,Z3840⟩,⟨Z471,Z1584,Z2661,Z3972⟩,⟨(R Z721 u110 110),Z1843,(R u63 (R u57 Z3012 57) 63),Z4058⟩,⟨Z983,Z2140,Z3449,Z983⟩⟩,⟨⟨Z141,(R u92 Z1431 92),Z2435,Z3897⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3996⟩,⟨Z782,(R u101 Z1895 101),(R u121 Z3138 121),Z4076⟩,⟨(R u85 Z1066 85),Z2206,Z3572,(R u85 Z1066 85)⟩⟩,⟨⟨Z192,(R u85 Z1475 85),Z2560,Z3924⟩,⟨Z554,Z1752,(R (R Z2853 u120 120) u127 127),(R Z4019 u20 20)⟩,⟨Z823,(R u37 Z1969 37),(R u64 (R u63 Z3268 63) 64),Z4111⟩,⟨(R u85 Z1159 85),Z2232,Z3666,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1305,Z2267,Z3780⟩,⟨Z429,Z1546,Z2642,Z3949⟩,⟨Z660,Z1800,(R u57 Z2950 57),Z4043⟩,⟨Z930,(R u57 Z2074 57),Z3327,Z4151⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1369 92),(R u63 Z2388 63),Z3859⟩,⟨Z478,(R Z1605 u127 127),Z2681,(R Z3981 u20 20)⟩,⟨Z734,Z1850,(R u121 Z3027 121),Z4063⟩,⟨(R u92 Z1020 92),(R (R Z2166 u110 110) u122 122),Z3500,(R u92 Z1020 92)⟩⟩,⟨⟨Z156,(R u92 Z1435 92),(R (R Z2484 u110 110) u128 128),Z3905⟩,⟨Z515,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z4001⟩,⟨Z795,(R u37 Z1907 37),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4090⟩,⟨(R u21 Z1083 21),Z2217,Z3602,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1496,Z2568,Z3929⟩,⟨Z559,Z1757,(R u57 Z2921 57),(R Z4023 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1988 101),(R u64 (R u63 Z3272 63) 64),(R Z4120 u120 120)⟩,⟨Z1180,Z2239,Z3708,Z1180⟩⟩⟩,⟨⟨⟨Z35,(R Z1312 u28 28),(R u37 Z2278 37),Z3787⟩,⟨(R u65 Z441 65),(R u63 Z1560 63),Z2648,Z3962⟩,⟨(R Z669 u69 69),Z1811,(R u57 Z2955 57),Z4048⟩,⟨Z956,(R u121 Z2100 121),Z3341,Z4157⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1421 92),Z2400,Z3866⟩,⟨Z495,(R u92 Z1637 92),Z2688,Z3985⟩,⟨Z754,Z1868,(R u121 Z3040 121),Z4068⟩,⟨(R u92 Z1029 92),Z2170,Z3521,(R u92 Z1029 92)⟩⟩,⟨⟨Z173,(R u92 Z1439 92),(R u57 Z2490 57),(R Z3914 u120 120)⟩,⟨Z520,Z1724,Z2796,Z4008⟩,⟨Z809,(R u101 Z1934 101),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4097⟩,⟨(R u85 Z1108 85),Z2221,Z3637,(R u85 Z1108 85)⟩⟩,⟨⟨Z309,Z1513,(R Z2589 u122 122),Z3933⟩,⟨(R Z589 u28 28),Z1763,(R u57 Z2928 57),(R Z4027 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1998 101),(R u64 Z3276 64),Z4126⟩,⟨Z1222,Z2251,Z3716,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1328 92),(R u101 Z2320 101),Z3823⟩,⟨(R u65 Z450 65),(R u63 Z1571 63),Z2653,Z3966⟩,⟨Z698,Z1822,(R u57 Z3002 57),Z4054⟩,⟨Z971,Z2117,Z3433,Z4165⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1426 92),Z2413,Z3881⟩,⟨Z505,(R u92 Z1649 92),(R Z2696 u120 120),Z3992⟩,⟨Z776,(R u101 Z1889 101),(R u92 Z3088 92),Z4072⟩,⟨Z1038,Z2194,Z3564,Z1038⟩⟩,⟨⟨Z182,(R u92 Z1444 92),Z2541,Z3920⟩,⟨Z531,Z1732,(R Z2803 u120 120),Z4012⟩,⟨Z816,(R Z1957 u110 110),(R u63 Z3237 63),Z4106⟩,⟨(R u85 Z1112 85),Z2225,Z3656,(R u85 Z1112 85)⟩⟩,⟨⟨Z346,Z1530,Z2598,Z3937⟩,⟨Z613,Z1773,(R u121 Z2937 121),(R Z4031 u20 20)⟩,⟨Z903,Z2042,(R u64 Z3282 64),(R Z4137 u120 120)⟩,⟨(R u57 Z1239 57),Z2256,Z3724,(R u57 Z1239 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
