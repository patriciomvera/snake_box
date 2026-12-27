import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1465857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105563719991326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 1679437) (lf 1007715)) (node (node (lf 7379454317793297612932) (lf 16107044916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745419407) (lf 679955) (lf 3482023)) (node (node (lf 118209782161559) (lf 1925220) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 123710025195679) (lf 3359055)) (node (lf 105014032031895) (lf 7121298999747529801888) (lf 1974505) (lf 3408255))) (node (node (node (lf 11074084997) (lf 1490979) (lf 11074084997) (lf 11074084997)) (lf 89464347790445215167578120) (lf 5302181903) (lf 140753059381432)) (node (node (lf 114908697059465) (lf 13087801408) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849705) (lf 122610110881991) (lf 3522845)) (node (lf 18143619751945) (lf 68723570810909) (lf 9371954918371161129118) (lf 3318163)) (node (lf 35736342749201) (lf 6778626117) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 1335403) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 62128917192783) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 819267) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 123709622395033) (lf 3326251)) (node (lf 7969822190145161576584) (lf 106115691405471) (lf 123709622460577) (lf 3195245)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 16175194287) (lf 109961363914776))) (node (node (node (lf 110510650499207) (lf 11275108392) (lf 110510650499207) (lf 110510650499207)) (lf 11611185293) (lf 114912724066449) (lf 17248952545)) (node (node (lf 1237015) (lf 13422788680) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 123160135041180) (lf 3547567)) (node (lf 121508719730829) (lf 9371810785588751483038) (lf 13134568224772871192612) (lf 3391859)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 132507192107185) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 117658348077086) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 14027432133) (lf 811059)) (node (node (lf 95118293049477) (lf 1491011) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 22817685524) (lf 3383707)) (node (node (lf 100615985488007) (lf 16107044971) (lf 100615985488007) (lf 100615985488007)) (lf 12819325083) (lf 140202833862863) (lf 3424597)) (node (lf 8191075032088930599054) (lf 9445602264933327044768) (lf 1908905) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 1597475) (lf 13221666949) (lf 13221666949)) (lf 101716705222823) (lf 14027448519) (lf 8523833435)) (node (node (lf 6493974569610265067656) (lf 12885721152) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 122060287959238) (lf 3227943)) (node (lf 1261021641035644936) (lf 105565801365676) (lf 1585320401457250336) (lf 3473761)) (node (lf 35736342732825) (lf 112163408068740) (lf 68727060930605) (lf 9664692240))) (node (node (node (lf 7305658333200028598407) (lf 1015843) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 62128917192781) (lf 141304358756543)) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834789) (lf 1794139) (lf 3424565)) (node (lf 10404369013426366930962) (lf 140200686117047) (lf 9445746397715736690848) (lf 3244399)) (node (lf 106113677910161) (lf 44535120453641) (lf 9372026984762365821102) (lf 10201423896))) (node (node (node (lf 84122371432581) (lf 11275305000) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 132506252353737) (lf 1157564758318907584)) (node (node (lf 47830836387863) (lf 14362173526) (lf 47830836387863) (lf 47830836387863)) (lf 104465886920854) (lf 53332690034719) (lf 3227975)) (node (lf 8117414157133615939724) (lf 11806208975238779502624) (lf 15637995687) (lf 3449251)) (node (lf 319523) (lf 8560262142083443753096) (lf 141303419314385) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 15771877406) (lf 1335443) (lf 1335443)) (lf 11342766215) (lf 15906480325) (lf 2105577)) (node (node (lf 87420906365063) (lf 15033876576) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605737) (lf 1761367) (lf 3375385)) (node (node (lf 6715326495144419672198) (lf 17046683755) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311931) (lf 122610245099679) (lf 3359063)) (node (lf 8191210140077751713934) (lf 581699) (lf 132506789159081) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 13423108168) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 14966972615) (lf 208915598884924)) (node (node (lf 7674638256168252850312) (lf 12885917760) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 122060220711062) (lf 3457321)) (node (lf 119307817394327) (lf 69823350956091) (lf 193520556703776) (lf 3342691)) (node (lf 53330676293661) (lf 12027628456416746422278) (lf 130307833036972) (lf 10200834072))) (node (node (node (lf 40134925950983) (lf 11274715176) (lf 40134925950983) (lf 40134925950983)) (lf 4094042157) (lf 62128917192721) (lf 140754602934462)) (node (node (lf 3556974613) (lf 17046683715) (lf 3556974613) (lf 3556974613)) (lf 1387141674136125460) (lf 14967070875) (lf 3178813)) (node (lf 120407060603027) (lf 105015911309471) (lf 59930162520101) (lf 3375473)) (node (lf 106113677893785) (lf 12101424440460528091144) (lf 62129856913489) (lf 139648178307096))) (node (node (node (lf 110511187370117) (lf 548916) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 8855446076609906966728) (lf 3219847)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 101717107875993) (lf 69825498701903) (lf 3424585)) (node (lf 86441664369572614550798350) (lf 1441187619047604256) (lf 15570878630) (lf 3391869)) (node (lf 1368227) (lf 1794253) (lf 8892402629997261095088) (lf 131951865233436)))) (node (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 5436465223) (lf 1908921)) (node (node (lf 927837191354310790) (lf 16107618416) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446953) (lf 12618104422856248672278) (lf 3490073)) (node (node (lf 7896026205551489900678) (lf 17046683772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723839311925) (lf 140202699579551) (lf 3490135)) (node (lf 53328528793629) (lf 1630403) (lf 876643) (lf 105562780467216))) (node (node (node (lf 79187223900077411688054791) (lf 15033720928) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 876603) (lf 16040714383) (lf 69826438225983)) (node (node (lf 5570224147) (lf 14362001475) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 14564384969) (lf 3195179)) (node (lf 6789122479188201341064) (lf 69823216607263) (lf 141302345490593) (lf 3457381)) (node (lf 53330676293649) (lf 118210990497927) (lf 62129856700463) (lf 12215058456))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 132506252353743) (lf 17249067201)) (node (node (lf 86321931657363) (lf 13422592072) (lf 86321931657363) (lf 86321931657363)) (lf 105015777091751) (lf 123160135155916) (lf 3440961)) (node (lf 10478020867438799962132) (lf 140200551833775) (lf 59930162274341) (lf 3482023)) (node (lf 123708011454621) (lf 119311039013063) (lf 111225344864161882050265136) (lf 92369446043676))) (node (node (node (lf 110512261177481) (lf 15033172020) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 8855446076609906933904) (lf 3326211)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (lf 12953526441) (lf 69825364418591) (lf 3195211)) (node (lf 105014166282391) (lf 141300197744817) (lf 62129454227529) (lf 3506557)) (node (lf 55528088969221) (lf 1925327) (lf 1007735) (lf 10940039198))))) (node (node (node (node (node (lf 1106053) (lf 10603749406) (lf 1106053) (lf 1106053)) (lf 94569074278532) (lf 5436448837) (lf 1007699)) (node (node (lf 86321394720901) (lf 1015860) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 6107619411) (lf 3514795)) (node (node (lf 100615985488019) (lf 16107044964) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 123710025162959) (lf 3293521)) (node (lf 122606218076311) (lf 9445602264933595545776) (lf 16175145161) (lf 3441023))) (node (node (node (lf 13221568645) (lf 1491107) (lf 13221568645) (lf 13221568645)) (lf 10920940888539839889416) (lf 7449862223) (lf 8523849851)) (node (node (lf 114909770817679) (lf 109964048269376) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783057) (lf 122610110881943) (lf 3522847)) (node (lf 10330320810210796666888) (lf 95507501207548606221221916) (lf 9371950412022486253726) (lf 3375457)) (node (lf 53328528793617) (lf 6778560517) (lf 68727060930661) (lf 9664495632))) (node (node (node (lf 11208417415) (lf 1925283) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 62127843434513) (lf 14093884494345342271550)) (node (node (lf 29138736029715) (lf 1597540) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 15101272217) (lf 3309875)) (node (lf 7969822190145161560200) (lf 140200686117051) (lf 9445746397716005191888) (lf 3244397)) (node (lf 88521357598865) (lf 1646665) (lf 140203907735759) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 11275165736) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 132506252353741) (lf 17248952513)) (node (node (lf 17044108140563) (lf 139651399532616) (lf 17044108140563) (lf 17044108140563)) (lf 104465954168982) (lf 1826911) (lf 3178821)) (node (lf 6936696433977169445004) (lf 9371806279240076607646) (lf 13134568226422339960868) (lf 3424627)) (node (lf 7084274890716363292816) (lf 8560226109437932765320) (lf 132507192074449) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (lf 11745435815) (lf 14832771277) (lf 679987)) (node (node (lf 112710479093893) (lf 1597622) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622121) (lf 186922480205844) (lf 3457297)) (node (node (lf 118208171532423) (lf 16108052592) (lf 118208171532423) (lf 118208171532423)) (lf 104466222637210) (lf 123710025097375) (lf 3473749)) (node (lf 8191210140627843104918) (lf 9445602263833815416992) (lf 15638012073) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 14966989007) (lf 68727732019261)) (node (node (lf 7674566190327676371080) (lf 12885778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 122060287959190) (lf 3375401)) (node (lf 1261025489527685128) (lf 103916332482716) (lf 193520556818464) (lf 3490145)) (node (lf 53328528777241) (lf 1630279) (lf 68726792429645) (lf 139647641436176))) (node (node (node (lf 1122313) (lf 1335420) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 62128917192777) (lf 140203773386943)) (node (node (lf 1946361877) (lf 16107724912) (lf 1946361877) (lf 1946361877)) (lf 33538661834773) (lf 12765696389844703002650) (lf 3473717)) (node (lf 87421711769747) (lf 106115691307167) (lf 9445746396616225063072) (lf 3285391)) (node (lf 123705863954577) (lf 57729796874309) (lf 1974385) (lf 15771828248))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 123709085524113) (lf 3162371)) (node (node (lf 47830433718279) (lf 15772336214) (lf 47830433718279) (lf 47830433718279)) (lf 106115288719529) (lf 53332690001999) (lf 3342663)) (node (lf 8117414157133615890572) (lf 1441187619047702576) (lf 16040648871) (lf 3187075)) (node (lf 417827) (lf 12175328519692063703106) (lf 141303419117745) (lf 10469802012)))) (node (node (node (node (lf 1597587) (lf 131951999451166) (lf 1597587) (lf 1597587)) (lf 12282355879) (lf 13758931085) (lf 2105561)) (node (node (lf 96217938927759) (lf 1491044) (lf 96217938927759) (lf 96217938927759)) (lf 62125695672361) (lf 52232641372183) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 17047576702) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860085) (lf 140202699612319) (lf 3408215)) (node (lf 1318945) (lf 680003) (lf 15638012073) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 8560118005452542083208) (lf 16040714439) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 123709622509769) (lf 3506473)) (node (lf 101715094462601) (lf 35738356146207) (lf 141302345490653) (lf 3375461)) (node (lf 35736342700049) (lf 118211393167559) (lf 1957999) (lf 10939990040))) (node (node (node (lf 22541666164741) (lf 12215189544) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 101553901283135817486237712) (lf 140203706269886)) (node (node (lf 3557007381) (lf 17047249022) (lf 3557007381) (lf 3557007381)) (lf 1387137825643986964) (lf 122060556427418) (lf 3277119)) (node (lf 981886983952621714) (lf 140200551866551) (lf 59930430971973) (lf 3408241)) (node (lf 123705863938201) (lf 12101532526851584983048) (lf 62129722499121) (lf 86871887822876))) (node (node (node (lf 110512261111941) (lf 1597492) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 8265082710607389065360) (lf 3227907)) (node (node (lf 100615582834835) (lf 15033204832) (lf 100615582834835) (lf 100615582834835)) (lf 12416639145) (lf 69825498701855) (lf 3457353)) (node (lf 86441664369572614550765582) (lf 1441187618913386528) (lf 130857454583974) (lf 3416479)) (node (lf 1351717) (lf 1925325) (lf 9445818464107209818288) (lf 10469998620)))) (node (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 6376005711) (lf 1777849)) (node (node (lf 1187857) (lf 1491068) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 12618104419007622332438) (lf 3522841)) (node (lf 7896026205551422750854) (lf 68723839311917) (lf 140202699514015) (lf 3539287)) (node (lf 18144022437905) (lf 1613893) (lf 1007723) (lf 13087408144))) (node (node (node (lf 10134560903) (lf 819235) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 1712209) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 119311441666201) (lf 3244331)) (node (lf 7969714099905612644488) (lf 11732417495893935505438) (lf 123709890961617) (lf 3506533)) (node (lf 88521357631641) (lf 13490512007) (lf 13503521126143666798638) (lf 105563317338136))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 123709085573265) (lf 141304358904033)) (node (node (lf 86321931657349) (lf 13422649416) (lf 86321931657349) (lf 86321931657349)) (lf 105015777091735) (lf 123160135155868) (lf 3473729)) (node (lf 121506840682651) (lf 140200551833759) (lf 13134568226422340206660) (lf 3506545)) (node (lf 106113677861009) (lf 114912455614601) (lf 13577312605488510795824) (lf 10469408796))) (node (node (node (lf 110512261243017) (lf 819252) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 8855446076609772716176) (lf 3350935)) (node (node (lf 118208171548823) (lf 15033401440) (lf 118208171548823) (lf 118208171548823)) (lf 12953526425) (lf 105785658223678075989245982) (lf 3244363)) (node (lf 122606352326807) (lf 141300197744801) (lf 62129454227497) (lf 3539325)) (node (lf 55528894341157) (lf 1794243) (lf 974947) (lf 92369580261406))))) (node (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 7315529805) (lf 1007667)) (node (node (lf 95118293082253) (lf 17046683700) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 5839151123) (lf 3547567)) (node (node (lf 118208171532435) (lf 1015908) (lf 118208171532435) (lf 118208171532435)) (lf 12819341499) (lf 140202833862871) (lf 3375445)) (node (lf 122606218043535) (lf 9445602264933595545760) (lf 16175145129) (lf 3506559))) (node (node (node (lf 10000375941) (lf 12885426211) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929608) (lf 7449731087) (lf 8389615707)) (node (node (lf 97316510998665) (lf 117660629778496) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607919) (lf 119311441649815) (lf 3309861)) (node (lf 10330320810210796666888) (lf 106115557187741) (lf 1843297) (lf 3408225)) (node (lf 53330676293663) (lf 97926681079912863791333380) (lf 62129722662989) (lf 15771762704))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 53331750395977) (lf 141304358887647)) (node (node (lf 1677893651) (lf 1597547) (lf 1677893651) (lf 1677893651)) (lf 3557187603) (lf 14564270233) (lf 3375413)) (node (lf 1269787) (lf 106115691372719) (lf 9445746397716005191840) (lf 3342701)) (node (lf 106113677910169) (lf 57729259987013) (lf 17114718415) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 15771959336) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 123709085556881) (lf 17248821441)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 53332690034775) (lf 3227973)) (node (lf 8117288054694580748428) (lf 1581121) (lf 16040927431) (lf 3506547)) (node (lf 1335331) (lf 8560262138234951729288) (lf 141303419363537) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 10604019742) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 15906513101) (lf 13651140118577370775602)) (node (node (lf 17043571204103) (lf 13423263816) (lf 17043571204103) (lf 17043571204103)) (lf 62125695688745) (lf 186922480205844) (lf 3178773)) (node (node (lf 118209782210711) (lf 1015915) (lf 118209782210711) (lf 118209782210711)) (lf 1548349) (lf 140202833862815) (lf 3490133)) (node (lf 8191210140627843104910) (lf 1597507) (lf 16175145161) (lf 86871082516496))) (node (node (node (lf 1543577607) (lf 1597603) (lf 1543577607) (lf 1543577607)) (lf 6789194545579406164104) (lf 16040730831) (lf 208915598884972)) (node (node (lf 7674638247921714299016) (lf 15772155968) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 118761685827734) (lf 3408169)) (node (lf 1261025489527668744) (lf 1564735) (lf 1585320401457250336) (lf 3514795)) (node (lf 35736342732817) (lf 47834058006599) (lf 68726792429613) (lf 85772107743256))) (node (node (node (lf 22541666164743) (lf 17046683683) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 53331750363153) (lf 140754603065566)) (node (node (lf 29138736029701) (lf 1015875) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 14967087323) (lf 3506485)) (node (lf 102815008792731) (lf 140200686117039) (lf 13060772240729089523746) (lf 3309935)) (node (lf 123708011454623) (lf 44535120437257) (lf 62129856946257) (lf 131951596797976))) (node (node (node (lf 110510650499205) (lf 1490996) (lf 110510650499205) (lf 110510650499205)) (lf 3288719375) (lf 132505178546321) (lf 3187075)) (node (node (lf 47830836371463) (lf 131955757547606) (lf 47830836371463) (lf 47830836371463)) (lf 106115288719513) (lf 69825498701911) (lf 3375433)) (node (lf 1302559) (lf 1441187619047702560) (lf 15973810374) (lf 3219847)) (node (lf 811043) (lf 1695949) (lf 9445818464107210014928) (lf 10469859356)))) (node (node (node (node (lf 873787397950718084) (lf 10604216350) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282290311) (lf 15906480269) (lf 2105529)) (node (node (lf 113810124972175) (lf 1491051) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 12618104422856248672326) (lf 3424537)) (node (node (lf 7896026205551489900690) (lf 16107143280) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 35738221977645) (lf 140202699579599) (lf 3424599)) (node (lf 18144022470681) (lf 811075) (lf 893035) (lf 9664102416))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 13893165199) (lf 208915598770236)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 15101272279) (lf 3522857)) (node (lf 119309428072601) (lf 69823350956079) (lf 123710025179345) (lf 3391845)) (node (lf 53328528744465) (lf 13893181639) (lf 69826572574799) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 105564391079976) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 123709085573321) (lf 17249067249)) (node (node (lf 3556941829) (lf 117661166649416) (lf 3556941829) (lf 3556941829)) (lf 11363464594523139899412) (lf 123709890977949) (lf 3375425)) (node (lf 1286173) (lf 140200551866527) (lf 59930430971941) (lf 3441009)) (node (lf 106113677893777) (lf 12101532530700077023240) (lf 13577312605488510992464) (lf 10469269532))) (node (node (node (lf 92919001391241) (lf 13422362676) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 8855378520966094717072) (lf 3252619)) (node (node (lf 118207768879251) (lf 15033262176) (lf 118207768879251) (lf 118207768879251)) (lf 12416639129) (lf 69825364451415) (lf 3490121)) (node (lf 88521357615255) (lf 106115691389105) (lf 15973531814) (lf 3441021)) (node (lf 55528357437477) (lf 1695939) (lf 9445818464106941382832) (lf 139648446742556)))) (node (node (node (node (lf 9463472261) (lf 426019) (lf 9463472261) (lf 9463472261)) (lf 10920688686960707141640) (lf 7449747535) (lf 17248887001)) (node (node (lf 82209907429036952849072136) (lf 17047142526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 12618104422856248573974) (lf 3195163)) (node (lf 1253401) (lf 68723839311901) (lf 9371954918371161194702) (lf 3359067)) (node (lf 35736342749209) (lf 6778593349) (lf 1941739) (lf 109960827043856))) (node (node (node (lf 11208302727) (lf 1335396) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 53331750412361) (lf 14093884496544902529086)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 14564384921) (lf 3260715)) (node (lf 7969822190145161576596) (lf 11732696719070832476190) (lf 141302345474257) (lf 3539301)) (node (lf 88521357631633) (lf 14430101703) (lf 17114734831) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 117659019165736) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 123709085556937) (lf 141304358904001)) (node (node (lf 83572884127876) (lf 15772221512) (lf 83572884127876) (lf 83572884127876)) (lf 101717107859607) (lf 1008927827197264028) (lf 3506497)) (node (lf 103914386186381) (lf 7084410014100092207262) (lf 13134568226422340206628) (lf 3539313)) (node (lf 123705863905425) (lf 119310502125705) (lf 13577312605488242360368) (lf 12215091228))) (node (node (node (lf 6198790635083801870468) (lf 876596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 712787) (lf 3416479)) (node (node (lf 100615582834823) (lf 139653010145376) (lf 100615582834823) (lf 100615582834823)) (lf 12416524441) (lf 123710025195735) (lf 3293515)) (node (lf 122606352326799) (lf 141300197728433) (lf 57731139051561) (lf 3359103)) (node (lf 55528894275589) (lf 1925339) (lf 974931) (lf 10603626526))))) (node (node (node (node (node (lf 1335429) (lf 109961766567966) (lf 1335429) (lf 1335429)) (lf 1324083581831888902) (lf 7315497029) (lf 811091)) (node (node (lf 112710479126669) (lf 12886392896) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 22817685572) (lf 3358983)) (node (node (lf 118209782145171) (lf 17046683748) (lf 118209782145171) (lf 118209782145171)) (lf 12685107355) (lf 123710025162911) (lf 3391829)) (node (lf 7010483411371519295630) (lf 9445602264933595480224) (lf 1908937) (lf 3539327))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 100949364644900102929432590) (lf 8389615675)) (node (node (lf 97317584773257) (lf 123158187999296) (lf 97317584773257) (lf 97317584773257)) (lf 132503030849681) (lf 122609976533143) (lf 3211559)) (node (lf 1261025489527685140) (lf 106115557073053) (lf 193520556818512) (lf 3440993)) (node (lf 18143888220177) (lf 112713432342661) (lf 68727060930637) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 62127843418185) (lf 141304358887615)) (node (node (lf 3556941843) (lf 1925315) (lf 3556941843) (lf 3556941843)) (lf 11289668610479358230546) (lf 1008925627905540248) (lf 3391797)) (node (lf 10404224882845128286226) (lf 106115691372703) (lf 9445746397716005126304) (lf 3211631)) (node (lf 123705863954585) (lf 57729796874311) (lf 17114718383) (lf 10201366552))) (node (node (node (lf 110512261111943) (lf 131952670539816) (lf 110512261111943) (lf 110512261111943)) (lf 8707709976289488437388) (lf 132505178579089) (lf 141303419248833)) (node (node (lf 17044108140551) (lf 14362116182) (lf 17044108140551) (lf 17044108140551)) (lf 855785096552431766) (lf 69825498701915) (lf 3342661)) (node (lf 8117414157133615939732) (lf 35738356260897) (lf 16040927399) (lf 3252619)) (node (lf 303139) (lf 8560262142083443769480) (lf 141303419363505) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 10604077086) (lf 1597575) (lf 1597575)) (lf 12282306727) (lf 14832738501) (lf 8523800663)) (node (node (lf 43432789811215) (lf 14362787926) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446959) (lf 22817570836) (lf 3211543)) (node (node (lf 118209782145159) (lf 1925244) (lf 118209782145159) (lf 118209782145159)) (lf 35738222026805) (lf 140202699612375) (lf 3539285)) (node (lf 8191210140627843072142) (lf 565315) (lf 16175145129) (lf 9663963152))) (node (node (node (lf 2617319431) (lf 13422362659) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123428) (lf 14027448463) (lf 1711436586065690684)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 999917878962077846) (lf 3424553)) (node (lf 101715631349911) (lf 35738356244511) (lf 1585320401457250336) (lf 3539297)) (node (lf 53328528777233) (lf 47833655336967) (lf 110016382146554406048989228) (lf 86871619387416))) (node (node (node (lf 40133852209159) (lf 17046986878) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 62127843385361) (lf 140754603065534)) (node (node (lf 1677893637) (lf 1597564) (lf 1677893637) (lf 1677893637)) (lf 1387141674136125476) (lf 14832853147) (lf 3522869)) (node (lf 120407194837147) (lf 140200686117023) (lf 59930162520133) (lf 3342703)) (node (lf 88521223381137) (lf 12101532530700077023300) (lf 62129856946225) (lf 10201563160))) (node (node (node (lf 92919001325701) (lf 12885426228) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 132506252353681) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 14362312790) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953526455) (lf 53332690001951) (lf 3408201)) (node (lf 34636831121431) (lf 11806208975238779502624) (lf 15973810342) (lf 3375485)) (node (lf 1351843) (lf 1679555) (lf 9445818464107210014896) (lf 15771861020)))) (node (node (node (node (lf 4630585349) (lf 139648580960286) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 1908953)) (node (node (lf 927837190414786694) (lf 1925302) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 12617996332616565440534) (lf 3473689)) (node (node (lf 7896026202252887867526) (lf 139654083887216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738221977629) (lf 122609976598687) (lf 3473751)) (node (lf 35736342749213) (lf 1614019) (lf 909419) (lf 12214992912))) (node (node (node (lf 4765048839) (lf 15033172003) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034107016) (lf 16040845519) (lf 2089087)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 123709622509721) (lf 3162411)) (node (lf 119309428007049) (lf 69823350956063) (lf 123710025179297) (lf 3424613)) (node (lf 53330676293657) (lf 14430052551) (lf 69826572574767) (lf 10200973336))) (node (node (node (lf 40133852274697) (lf 11274838056) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 132505178595529) (lf 17249067233)) (node (node (lf 83417800140907063963435012) (lf 123158724870216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136010772) (lf 123709890863261) (lf 3408193)) (node (lf 33537319477269) (lf 105015642808479) (lf 57731139018789) (lf 3457393)) (node (lf 123705863938193) (lf 12101532530700077006856) (lf 13577312605488510992432) (lf 10940022812))) (node (node (node (lf 110511187435657) (lf 14362001460) (lf 110511187435657) (lf 110511187435657)) (lf 7449468943) (lf 8855446076609906966672) (lf 3293443)) (node (node (lf 87421443301511) (lf 15772418144) (lf 87421443301511) (lf 87421443301511)) (lf 106115288604825) (lf 69825364418639) (lf 3539273)) (node (lf 105014166282395) (lf 106115691323553) (lf 1908841) (lf 3473789)) (node (lf 55528894308389) (lf 1794255) (lf 9445818463007429755056) (lf 10603487262)))) (node (node (node (node (lf 10000343173) (lf 1335348) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 7449731143) (lf 17248755897)) (node (node (lf 97316511015053) (lf 12885450816) (lf 97316511015053) (lf 97316511015053)) (lf 106114751783081) (lf 103367511432038389123694614) (lf 3244315)) (node (lf 18143619768341) (lf 68723570810925) (lf 8265145767599913156766) (lf 3211615)) (node (lf 53328528793625) (lf 4899512325) (lf 1958123) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 1925155) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 62127843434569) (lf 14093884496544902398014)) (node (node (lf 84672462880915) (lf 15033983072) (lf 84672462880915) (lf 84672462880915)) (lf 8855301943827497320616) (lf 15101272265) (lf 3309867)) (node (lf 7969822186296669536392) (lf 106115691405495) (lf 123709890896033) (lf 3178861)) (node (lf 106113677910173) (lf 14430036103) (lf 16175194319) (lf 13087473688))) (node (node (node (lf 92918464454791) (lf 123156577386536) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 132505178579145) (lf 141304358772929)) (node (node (lf 85771907383428) (lf 131954818023496) (lf 85771907383428) (lf 85771907383428)) (lf 105015642742935) (lf 121510666272924) (lf 3522881)) (node (lf 88521223348365) (lf 9371810785588751548590) (lf 13134550210374361710628) (lf 3359091)) (node (lf 123708011454617) (lf 119311039013001) (lf 13577312604388730732592) (lf 105563585773596))) (node (node (node (lf 7379454313395251101828) (lf 1925172) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 745555) (lf 3449251)) (node (node (lf 118207768879239) (lf 876644) (lf 118207768879239) (lf 118207768879239)) (lf 864792845495894168) (lf 140202833862875) (lf 3342667)) (node (lf 122608365609119) (lf 141300197630113) (lf 62129453998121) (lf 3383707)) (node (lf 88255274414894044026257412) (lf 1053962173398220994) (lf 974899) (lf 12215107614))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5448dc7690e4d 0x49c48fc52b123b 0x188c31f492181a2 0x249623e84989247) (w 0x98612f826102c5 0x249e3168603090d 0x19fc34087750e16 0x15e42b187370e72)) (q (w 0x932494c5a3073a 0x18fa495c343069a 0xf8a496c5fd0c06 0x1c400a43e38b16) (w 0x197c2a5492f80ca 0x24ce3b987349263 0x125e24e85fd092d 0x127634886890e22))) (q (q (w 0x13bc24b49358256 0x24e628a84a8926f 0x1bb449dc77f0e21 0x24fe3b98770927b) (w 0x14ac31689418e4a 0x5ac18381529287 0x24ec348494582ca 0x12624a4c499128f)) (q (w 0xffa4a5c5ff0c16 0x12224a6c50909fe 0x3ec255494f88fa 0x254e3bf877c92a3) (w 0x18c431f89558ede 0x188c30784f912af 0x3c407b801492b3 0x1d4a4aec08312b7)))) (q (q (q (w 0x1754316895f927e 0x24de074893692c3 0x22c24b1c2fd10a9 0x5024b2c8fb0cca) (w 0xd2c1264967838e 0x130c46b434b8682 0x12fc3e24969898a 0x1c124b5c9690f82)) (q (w 0x25be388896d8efe 0x1dcc36b4971892a 0x258e17d896292e7 0x24644bac6591161) (w 0x25e63b686f892ef 0x1df44bdc77f0e45 0x18324bfc52f12fb 0x1b223afc6890ebe))) (q (q (w 0xd3c32849818ed2 0x26162c986209307 0xb8a4c3c6070abd 0x1dcc383498986b6) (w 0x1c424c6c7251317 0x263e294897b92f6 0x15c24c8c97b0929 0x26561db8993841e)) (q (w 0x1caa4cbc3b70ae1 0x266e36e89998e5a 0x25cc363499d8a5e 0x22cc4c48886933f) (w 0x19f436382d29343 0x26961db84ac9347 0x258c3da82f90f75 0x26a63b48708934f))))) (q (q (q (q (w 0x18ea4d5c5070955 0x26be24a89ad8c06 0x26c647184c111f9 0x1ee24d9c2fd10a1) (w 0x84402449b586b6 0x26de3bf86d48093 0x3ba4dcc1d10fa5 0x260416b40ef8d1e)) (q (w 0xda61b4868f8db2 0x9324ddc58d0c41 0x131443a49bd8552 0x2706234854a937f) (w 0x17ba3a8c77f0ea1 0x1c8437e49c3856e 0x271611d83eb0d7e 0x26ba4e3c20d05c9))) (q (q (w 0x1b02210c421084a 0xb9a360c23b0cf6 0xe124d7c347041a 0x18242af49c98692) (w 0x273628c89509397 0x10261f2840907cd 0x1b1a4e7c2570499 0x1cb436649d18ee6)) (q (w 0x122c16989d38e1a 0x131425e88d493ab 0x1ce43ac870a93af 0x157c4edc48b13b3) (w 0x277e4c6853093bb 0x1df24f0c3530499 0x278e1b889b7936e 0x12324f2c99f06e5)))) (q (q (q (w 0x27a616a89e78c16 0x1c324f5c9df091d 0x77c43749ed8e5a 0xadc11b49ef90f2) (w 0x74c0e888a693e3 0x74c0dd880a93e7 0x7bc0f8823293eb 0x27e628384ae93ef)) (q (w 0x27ee4fb8591108d 0x152235fc6bf0475 0x1df24fec1c70a1a 0x133c2a247518ea2) (w 0x162c108823493ff 0x103c1da83fe9403 0x280e2c583e907ce 0x10c4266840f07fd))) (q (q (w 0x134a502c5490a96 0xd6c0c7415182a2 0x3fc07a8014940f 0x1fe440280149413) (w 0x3ec07f80f50ff3 0x22ec4ad8808900b 0x208a402c805106a 0x2fa505c1f105ca)) (q (w 0x3cc00a417782ee 0xadc11a4a0d81fa 0x283444e4a0f8b22 0xed446a4a1191a6) (w 0x26043ba4a13877a 0x28563b487749303 0xb5a4c0c9810c61 0x285e0fb829913ca)))))) (q (q (q (q (q (w 0x1e7c40280770275 0x20160c981b9034a 0x2866476865511e1 0x286250dc2f5111d) (w 0x18c431a86230b46 0x64c02581429433 0x287e02583e8943b 0x18ba510c7530bbd)) (q (w 0x19543e64a2392aa 0xbd44364a258fa2 0x52514c7b7144f 0x1dc2515c0db01b2) (w 0x28be1b68a2d92e6 0x1b1c518c7730d59 0x15ec167821f1467 0x50a51ac1f70532))) (q (q (w 0x28344978a3781b6 0x3644974a0d81e6 0x28365068141027a 0x38424f4a3983a2) (w 0x1abc3b486d89477 0xb3a51fc373147b 0xb424c0c3211302 0x6943d74a418c16)) (q (w 0x29163b487149487 0xcdc1b84a478f06 0x292e3b486f09493 0x1643c44a4d8e4e) (w 0x29463b38672949f 0x1aba529c0010d76 0x1bea52ac7550ed2 0x29461f5800114a2)))) (q (q (q (w 0x248c31d83350b75 0x1dc43184a578c46 0x25043184a598cfa 0x1bea52ec53114b7) (w 0x18042ae4a5f8ece 0x188c2d18a2494c3 0x1252512c6310c6a 0x29963078a6389da)) (q (w 0xc643dd86590fa2 0x19fc3888775144a 0x121c38287090d12 0x1f3c3db87c7073a) (w 0x1dcc3774a6788fa 0x29ae1e78a698e0e 0x8da533c3ab14cd 0x7dc2af4a6d80d6))) (q (q (w 0x29c64be863e94df 0x29ce19b84f30a5e 0x63c0c4830906bd 0x19e633d867886bf) (w 0x121c33dc6070ab5 0x29d633e87070e6a 0x14aa53bc20f0f71 0x694279867d0e4a)) (q (w 0x43451287af0ee2 0x1eec3e887b90632 0x24a43e686630caa 0x12ac3db87c703ee) (w 0x1f3c53b87b50c26 0x1dba533ca670f86 0x289424a8a799276 0x1f4418c860f09da))))) (q (q (q (q (w 0x29ee33186550f76 0x6943dc89890f5d 0x29f624b852b01c2 0x29f427789b50f5d) (w 0x1a2433e87110e4a 0x194c512876f0ee2 0x14943dd86690632 0x1edc3e38a7b0c2a)) (q (w 0x18b24dac47d0f9e 0x188c24a8a7f94f2 0x19643e8860f09da 0x29ec3e685a3136a) (w 0x11f43e787b70f8e 0x18b42e6863a936b 0x1c8c3b787830a4e 0x1c4438a86890cfe))) (q (q (w 0x183c2768623092a 0x19643e887cf14f7 0x1cb438c4a8188fa 0x2a160fb821e9507) (w 0x26d43e14a878af6 0x15ac53387c1076e 0xd9c49149b58756 0x1dbc3c1852b0c62)) (q (w 0x1a2433f8a678e46 0x183c24a87110e2a 0x1eda544c62308fa 0x1dbc545c6310632) (w 0x122405b8146951b 0x1c241f5847f0996 0x19c433f869d0df2 0x295c31887470eea)))) (q (q (q (w 0x14ac21e81b106ce 0xcdc19886230a4e 0x1dc454540b79246 0x100405b87250cfa) (w 0xcdc3d7851107fe 0x1ef43e487cb1246 0x1f1a05bc62309c6 0x1dd45454147873a)) (q (w 0x51c24387090cfe 0x1c743be80b70bfa 0xedc3e08a8d0d12 0x1f3c3118a890f86) (w 0x198c32a87bb0fa2 0x138c1d583990b96 0x24a205bc9b50862 0x1f1c3da814783ee))) (q (q (w 0x1f343e78a770f6e 0x1c9453e44cb816e 0x1dc4344867d0e22 0x1f1c18c8a250ede) (w 0x18543e786690f6e 0xedc3e18a810f76 0x14941d584cb0f82 0x2dc3e689b509c6)) (q (w 0x132e0698488816f 0x1832338c5ed0f99 0x122424382cb0a9e 0x1f1c31186310c5a) (w 0x1a243b787050f9e 0x1c4c33e87610e22 0xeac276860f092a 0x14c234ec7b708fa))))))) (q (q (q (q (q (q (w 0x83c3da46f99282 0xb3c0fb871d8f72 0x18c43ba867f0d92 0x121c30586230632) (w 0x18c43ba867f0e12 0x157a4dac6230632 0x1c74512c1f70afa 0x1c2439b84870c0e)) (q (w 0x1f041ce87750cfe 0x1f1c34e87c3076e 0xe1238ec7d10f6e 0x9341778a57867e) (w 0x9e415b82b1042e 0x16842d187cd0bde 0x7c4318862d061a 0x15a4023871d0f96))) (q (q (w 0x1eec31180b70ad6 0xedc3e0839d136a 0x1edc3e3869d0f86 0x19c238ec7d10f9e) (w 0x18b421d844b0b42 0x19fc39287750a62 0x19c638387090cfa 0x83c39a8a250f69)) (q (w 0x14bc39287b90cfa 0x1ebc3c484f3089a 0x181c3d681bf03aa 0x19c4247848701a6) (w 0x26d43dd871d0326 0x1edc3e38623073a 0x1f0c1db87c10f9e 0x15ac2b487d10d3a)))) (q (q (q (w 0x266c1b64671816e 0xc640d2869d8a56 0xd241ad87bb0f5e 0xcb413f8a77042e) (w 0x193432787b709c6 0x2dc2b5804703e2 0x14aa05bc7cf0ce2 0xe7445146719322)) (q (w 0x2634295471d9152 0xe740cf848f0e6b 0x1464449888d0ffe 0x21b406884e3076e) (w 0x221c0db852a936b 0x223c49b87ff069e 0x1a2433e87110e4a 0x223a53bc7050e0e))) (q (q (w 0xeac53b848908fa 0x21b44da80d109c6 0x224c2d18898936b 0x15ac4da864e94ef) (w 0x267c1b649b5816e 0x14c2540c2d114fb 0x26d43264a8b8896 0x296c29549b58ad6)) (q (w 0x2a3e16c864e951b 0x9762fa825d0bd9 0x23b40cf80e91241 0x14aa548c8131102) (w 0x67c49b8a9392f6 0xc640db8a16952b 0x1ff4406880101a2 0xc6450b4a978ff6))))) (q (q (q (q (w 0x21dc45288e701a2 0x2a5c0cf8a9510ba 0xff4126825d1522 0xd6c263851f07b2) (w 0x10c4250834906a6 0x1884326864f09c6 0x26d41078213151e 0x15a40f885250756)) (q (w 0x193228fc0b70ad6 0x16c2250c6210942 0x85a4dac5ed04ba 0x18ba50bc2790452) (w 0xc641b98a91945a 0xbbc4528877036e 0xa2411485a1042e 0x2a5e0f885f50bda))) (q (q (w 0x8a410b82ef057d 0x28fc112422983e2 0x15fc0db82990632 0x2174452887700b6) (w 0x23b4447820f05de 0x28fe3118205152e 0x1bd254bc5a90c5d 0x2a6e3598a998e5a)) (q (w 0x15fc225822507aa 0x1a1434d4a9d8532 0x2a7e3bd812d0d37 0xe2c1c483270695) (w 0xc941c24aa1837e 0x2a8e154824d0696 0x2232552c4510a5d 0xe744478aa7876e)))) (q (q (q (w 0x2aa6244848f08fa 0x2a8a4e1c9c314ed 0x17bc4404aa3837e 0x121a555c5a10b46) (w 0x2abe43a8aad873a 0x21b2558c0cb0fb5 0x10ec2984ab3841e 0x2ade4d48774956b)) (q (w 0x180c2444ab9891e 0x1a0c3ba870d0c62 0x2aee36486cd0cfe 0x224c3bc89ed1551) (w 0x34418c8631157b 0x2aa44494abf8c46 0x2af60688abc9553 0x19ce33a86730001))) (q (q (w 0x18b42d089c3110d 0x15a43118abf157a 0x2acc44e820f0ad6 0x7dc4834675841e) (w 0xc6455d82d71387 0x19fc3848488957b 0xb443ba860b157f 0x1eaa560cabb0c62)) (q (w 0xa2415d821d00aa 0x16842d189170bde 0x1ab43ba862d120e 0x1c1c384867d0cfe) (w 0x2b0430582c90912 0xe744834ac381a2 0x23c41db8ac591c6 0x1c34247848908fa)))))) (q (q (q (q (q (w 0x270c16986cd0d06 0xb4a561c0d11586 0x1c3434186cd1386 0x270e30186050912) (w 0xf462478a6907a1 0x2af445989c31585 0x15ac2b4820510d6 0x2dc068851f0cea)) (q (w 0x85c17786209387 0x17bc2f6827907b2 0x239a561c04703e2 0x2b0c4768ac78b46) (w 0x18b42d08a63114a 0x1a2433f87110eea 0x182c24487050e12 0x2b2631183ab0bfe))) (q (q (w 0x18b42d18a6511cd 0x1a2433f87110eea 0x188c24487050e12 0x2b360fb88e69597) (w 0x1dd433f86c905a6 0x2b2c23e8ac70c5a 0x25bc5314ac78c46 0x2b2e23e860f0912)) (q (w 0x16845618ac711d9 0x1b2433f87750c5a 0x2b244528acd05a6 0x2b2c2b58569076e) (w 0x188c56083190756 0x24a42fa88ec9587 0x10a451f88e704f2 0xf0446a8acd0c42)))) (q (q (q (w 0x11c2928399098e 0xeac565856b0ad2 0x19d406889c31586 0x1c1a51fc0b70a3e) (w 0x123c1118a319462 0x240c563c39d0afa 0x34410288df00b6 0x18b40c98a9e9593)) (q (w 0x17bc17f85a1070e 0x2a7e13f82790426 0xe1c177827f042d 0xaec0ea838b159f) (w 0x16c3ce88a30fca 0x228a568c1f100aa 0x85a563c8a9158e 0x2b4e0f88a9f05de))) (q (q (w 0x2b5613f82790705 0x27ac3f5839d0fc9 0x1034239819303aa 0x17d42f7838b0876) (w 0x11cc2f64ad78a4a 0xaec12683f30b3a 0xb8c19f8ad70562 0x18842528ad5042e)) (q (w 0x14945688ac715a6 0x15a4023820503e2 0xc8418c830d0ad6 0x270c56186231582) (w 0x2dc28f867501a2 0x1222568ca3f077a 0x1c1c1698ad38c16 0xe2c5634ad78d8e))))) (q (q (q (q (w 0x2b1c56788a2958f 0x88c0c982890afe 0x8140f8812d043a 0x9fc13c8386958f) (w 0xa2454388d8959f 0x2b3c10b82ef0716 0x228c3f2879d03aa 0x1ab4563805500b6)) (q (w 0x2b2456b867d0d26 0x11c10281f115a2 0x2b041908319061a 0x3444e18ac30c46) (w 0x2b1e05b851f0cea 0x13cc48fc91f0259 0xd1c02d880d033e 0x188425282e311b2))) (q (q (w 0x112c4814ac985de 0x1a5433f87270a62 0x64c02d8a9f025a 0x2b2410b8ad5159e) (w 0x2b1c0fb88d91152 0xc3418c8ac3147e 0x15a402381f11582 0x34428f86750ad6)) (q (w 0x28fe4e18623016e 0x219c1e7843b0bd9 0x18b42d085a30aaa 0x19f433f86ef0eea) (w 0xe7424787070e12 0x6d42984a9f90c2 0x17b415d843b0f26 0xc642d088550bde)))) (q (q (q (w 0x1c943ba86310c5a 0x1c1c384867d0cfe 0xe74494848f10ce 0x216c54f886101a2) (w 0x2b2c51f885d076e 0xeac06889c30c46 0x147c33a856b0ad2 0x10342d849c3816e)) (q (w 0xf4a51fc5ef0bea 0x5340c54a9f8afa 0x2aac14482249587 0x1a0c3b886b30c5a) (w 0xf4c37786f50cfa 0x16c2be8623073a 0xeac428888510f6 0x19d42b58569040a))) (q (q (w 0x2aae4e180b70a3e 0x4842a985590445 0x1dbc243852b0c5a 0x1a2435587050e46) (w 0x13b45658a630e22 0x188c43b847d0c1e 0x2144442887b076e 0x48610283ab10ea)) (q (w 0x2b1e46c85a311bd 0x482564c0550255 0x147c33a89c31556 0x138c255451f816e) (w 0x4ac29580e10ceb 0x1dc433e86930e4a 0x2a7e02d8a9e9387 0x2aae43a839d10f5)))))))) (q (q (q (q (q (q (q (w 0x2b3e06883191581 0x19fc2f887271569 0xf4c31686f10b42 0xeac02d857d1386) (w 0x2b46360874e9387 0x2b56449839d1119 0x2aaa56cc4070c59 0x2b6e1db8623159e)) (q (w 0x83c42d839d10c1 0x11343ca4add95aa 0x246e48d86ae95bf 0x89435ac6850d69) (w 0x270c1e982890dee 0x21ec428857d00b6 0x184c0db83ab10ea 0x19a42b58569040a))) (q (q (w 0x2b6c292863706ca 0x2acc3118acf076e 0x9324e1c623159e 0x15f44284ab38416) (w 0x270c05b4adb8ab6 0x2b6c43d49c38a3e 0x1cdc24780d110ea 0x18b43ba867f0e12)) (q (w 0x168c331888095b7 0x219a570c87b10de 0x2152571c8df144a 0x2b8c33188a3144a) (w 0x15fc4814ae38b46 0x22a402d866307a6 0x2b8c4308ae591b2 0x19f434086ef0e72)))) (q (q (q (w 0x34424787070e16 0x181c56dcadb15c2 0x83c1db86230756 0x198c2d1886695c7) (w 0x2b92573c85510c2 0x34457382d30aa2 0x18b456d8ae10c12 0x1a0c37787750d9a)) (q (w 0x1c24386867d0cfe 0xeac57184870e0e 0x2b6e10783b70c46 0xe04571c32d0c79) (w 0x17f40c982890b9e 0x1acc2448531044a 0x1a0c3be87070e4e 0x1bd4344867d0cfe))) (q (q (w 0xf5437686ef0de2 0x236402d844b0afe 0x237a2e7c6230b46 0x173c4818ae5873a) (w 0x173e31b85250cd2 0xf56225857f07a9 0x23644818ae980b6 0x122430582d303ee)) (q (w 0x19fc37786c90e12 0x18b43b887750cfa 0xc3438e86630b9e 0x2aac56e80d11582) (w 0xeac56d8623040a 0x1a1436745cf876e 0x19fc3ba862c8d93 0x2aa4331870914ee))))) (q (q (q (q (w 0x294c11d4aa9910e 0x188c0688aa894a7 0x19f437783ce95b7 0x22043b885790896) (w 0x2b8455586630c5a 0x21d443d8add90de 0xeac2e78adb15d7 0x21d22e7c3b70c46)) (q (w 0x18542e74adb95ba 0x173e4e1851f016e 0xb424e1ca4d0a61 0x2bb63028add9576) (w 0x2b3e567831901a2 0x22ca577c85510a2 0x29ac2474af18caa 0x241c2bc844b073a))) (q (q (w 0xf3a535c8e3122e 0x1bcc45185790896 0x22bc247870b0d02 0x29ac32c88a90e3a) (w 0x1a043318af08d03 0x34456785cf0d03 0x147c1db80b70756 0x1aee35d823a95e3)) (q (w 0x2bce3168ab70911 0x18b257ac5f90bfa 0x1c143b784890c06 0x18143058af295ef) (w 0x2bee300855a95f3 0xfaa57ec57d1205 0x24fc37746fb8df6 0x168c1ce83cf0c5a)))) (q (q (q (w 0x1fc43f285790896 0x28b431a4aff8fd6 0x121c30186309603 0x2c0e33e87070ee2) (w 0x1ca43abc7590ead 0x2c1e29885df160b 0xf3a584c27f0ca5 0x2c2e2bc8531149a)) (q (w 0x2c2a586c44b073a 0x21bc44081b70896 0x21ec55586590caa 0x2bc42e78875110a) (w 0xedc05b83ab0a3e 0xe742bc83ce8b9f 0x246432a891495e3 0x2c3e06888829617))) (q (q (w 0x1a4a588c0e10955 0x2c563638b138ee6 0x2a1a58bc9330ddd 0x279c1694b198532) (w 0x1ab258dc6c70e0e 0x1a143ae4b1d9266 0x202342c6df0bbe 0x3441694b1f8042)) (q (w 0x1bce3ac86f29643 0x3445584b238d2e 0x2c8e591812c9563 0x123a592c08302d5) (w 0xdc2593c67d0e0e 0x15c3c94b298db2 0x2c8c1ea4b2b80b6 0x181431f4b2380b6)))))) (q (q (q (q (q (w 0x2cbe4c58692965b 0x19ae336866b0001 0x19b6470839d1209 0x7dc0968b131635) (w 0x220c48280d1073a 0x83c4348b1380b6 0xedc47081b71136 0x67c1a388149663)) (q (w 0x188458984a505c6 0x15a410782ef10d2 0x22c433183b711c2 0x2c4e44d89151662) (w 0xe745788b270ddd 0xeac441890501a2 0xedc4708b130896 0x220c0fb89049627))) (q (q (w 0x2dc2e78b12964f 0x19f438384888b9f 0x2cc63ac86b09627 0x194c48c4b338d2e) (w 0xeac24a8a6309c6 0x1c342444a638ad6 0x2c8459ac6cd0d06 0x2cde068847d0bfe)) (q (w 0x298c389867d15ad 0x11f444d82d9166e 0x2cdc5314ad781a2 0x2054532891906b6) (w 0xeac44d847d126e 0xa245438914926f 0xd1c1c283810cc6 0x6dc0cf88b1102a)))) (q (q (q (w 0x13b431f4a638326 0x2054196835b1232 0x49c07080e905c6 0x17fc302830d14c6) (w 0x1b143c18b2105ae 0x1a2433f86910d56 0x19fe06887110e2a 0x24da531c3490c9d)) (q (w 0x21a45938ad70cfe 0x220c482889b041e 0x173c05b820511de 0x7dc57c8b208cff) (w 0x198c48389170b46 0x2be249bc0d10cb2 0x195459088af0b46 0x24dc45488b303ee))) (q (q (w 0x21aa49bcacf01a2 0x1b3449b8aef0cb2 0x1224565870d0d06 0x2b6a49bc47d01a2) (w 0x221409086230786 0x21ec1d583650cb2 0x2a262768a888243 0x1c4456bc0e1092d)) (q (w 0x1c8c3fe86891312 0x1ff2344c52b152a 0x138c277865306b6 0x6dc54488850d12) (w 0xeac49b812110de 0x48610786150ad6 0x1dec344c6c91641 0x188c2d1862d15f2))))) (q (q (q (q (w 0x196433188f111da 0x34456781f7114a 0x48443b885d11ce 0x24de4478121841e) (w 0x2b2c44386591139 0x24dc43680d1159e 0x49a090c3ab0242 0x122249bc489165e)) (q (w 0x7ac5904a95965e 0xe6c2434adb83ce 0x286650c88e6966f 0x48405b4b398ee2) (w 0x2de33f851f0b9e 0x1b64090c7690d29 0x29922e7c1270a3f 0x285a33fc4ed1526))) (q (q (w 0x11f4532469583e2 0x2a4e4768917142f 0x223a4b9c9730e0d 0x1ffa59dc8a505de) (w 0xcc45684b3d81d2 0x18ec31f82750b76 0x2d0622588ec967f 0x1de25a1c51f0255)) (q (w 0x185417146838d06 0x7dc2be8222968b 0x2d263028630968f 0x1b1c3b88b4b85a2) (w 0x2d04509467d8cfa 0x263c24b4a13877a 0x6440ad818e9683 0x2d3602d8b4682b7)))) (q (q (q (w 0x16c54f8a9b168d 0x9341aa8652969f 0x221c107885486ab 0x1de43668b4a96a3) (w 0x2d564cd853096a7 0x226450b844b131d 0x24525abc4ed111a 0x158c22585a10bda)) (q (w 0x1dfc3768733079e 0xe742be8a170e22 0x21a44828919164e 0x184c32688ef11c2) (w 0x12c06083d096b3 0x24540a0813d0896 0x28721e8c66306f6 0x2c6c2978b470182))) (q (q (w 0x1cb43b987270d66 0x1bc437a86ef0ed2 0x1bd62be839d079e 0x34c09e81cf0fe5) (w 0x1cec2b14a1d8182 0x17c438685a10e5a 0x87c49682890916 0x2c6c3b986ad0f02)) (q (w 0x10ec22687a9143a 0x24641e886690dea 0x1924593839d0afa 0x2384434890509c6) (w 0x4045a2832d0956 0x15a41d58205097a 0x83c44185250ad6 0x2c2a1e8c0b705ea))))))) (q (q (q (q (q (q (w 0x1c4c1e78a170896 0x1c1c24346f58dde 0x15f437a8a1d8ee6 0x21a4482847d073a) (w 0x2aa37ac8ef11c2 0x16454e4b1b80d2 0x275c47688a50f3e 0x2a6c58c4b5b90ba)) (q (w 0xf4437a4b5d95e2 0x2d621e8c20f0756 0x12f41e084310852 0xe641d583d10c42) (w 0x83c2b58569008e 0x20521e8c0b705ea 0xd6c36c8371034a 0x1abc3298769065a))) (q (q (w 0xd9414c8b190cd2 0x2832357c5cb0a4a 0xa6c3f987a9039e 0x1aac3828a870996) (w 0x25dc50b87110efe 0xbd40f882050d5e 0x2922357c47d098a 0x6ec3d48815052e)) (q (w 0x1fcc5068193039e 0x1dfc36a87050996 0x198c50b88b10e22 0x7c435789151616) (w 0x1abe23e84c505ea 0x1c142658a390fe5 0x22c450b87110efe 0xbd41cc83ab12ee)))) (q (q (q (w 0x19fa37ac47d098a 0x28e60c988ef08fa 0x3843ac8717092d 0x192458c82e30d62) (w 0x1c5e27189191616 0x1dfc3f987050995 0x285c51c8711141a 0x11f437a86af0e2e)) (q (w 0x18844778869120a 0x7c410283b7098a 0x220c2b583990756 0x15a405b82f5041e) (w 0x112c5ae43d187a2 0x1abe449888d1132 0xd7c03a895d0155 0x6e43ff87dd0f2e))) (q (q (w 0x2d5c0c981a50362 0x18dc1cc83ab03e2 0x10a4218888f06ca 0x11c1cc83c1086a) (w 0x11f44ef84ca86bf 0x1c5e0c981428deb 0x4f21e8c3d11135 0x6ec09e495d8182)) (q (w 0x2b7251cca2b13bf 0x1fd2524c32101a6 0x4f256ec8171472 0x18c25abc0c10326) (w 0x1f7c19080d31572 0x1d44354ab98e3a 0x68c0fb81430f56 0x2bfc586892903a2))))) (q (q (q (q (w 0x198c06080d3122e 0x205c47188b30d02 0x2d663098615120e 0x2d7618c81a51519) (w 0x149c447844b154d 0x1dcc3898725142e 0x29dc44c862d0ee2 0x13cc5ae88870cc6)) (q (w 0x285a5afc6230756 0x1dc444787730e26 0x29dc09e862d01f6 0x2aa433181c50182) (w 0x184c30a83ab110e 0x34c2474aa98c46 0x2b5451c87090fba 0x1dd41db80fb0ed2))) (q (q (w 0xc645448631111e 0x188c5af87ff1552 0xe641d581f1113a 0x18541e880b7008e) (w 0x3042444aa98c26 0x138c0bf892d027a 0x34c560417f865a 0x1c240bf84ab0fce)) (q (w 0x1dd43b987690f02 0xc6454486310ee2 0x21ac0698abc82ff 0x28e40b6817f15ba) (w 0xedc56588a482ff 0x26843ef8ab901a6 0x184c51c83ab02fe 0x2b720bfc3990c2a)))) (q (q (q (w 0x5fc30286231492 0x5b407c8b45068e 0x5fe30986150732 0xc640d28a7d059d) (w 0x15744ec84889573 0x4f42d1857b0182 0x22cc331837b122e 0x181430086031572)) (q (w 0x241c0fb86130c2a 0x2aec16a4ab9865a 0x1fd457c8321157b 0x4f450685a30182) (w 0x22cc331837b122e 0x18541cc83ab16b2 0x23c256ec9070c26 0x2d7427184ef0956))) (q (q (w 0x184c5a28ab915ba 0x2ae648381f7102e 0xe740c98a0d11c5 0x132c243852b0fea) (w 0x1c443bf87050e46 0x23c423e84ef092e 0x21ac55c80e10202 0xe641d58907102e)) (q (w 0x289255cc6130c2a 0x16bc22981ed073a 0x1ae43a087030476 0x1d1c3a6876d0e42) (w 0xce420e85cd0b76 0x101412a83130346 0x149c31f863b0b2a 0x1e0c31686310a56)))))) (q (q (q (q (q (w 0x1da43b787230e66 0x125c38887150efe 0xce627986230c1e 0x64c0cc8a0d0fcd) (w 0x1dc43b987250a56 0x168c494862d11aa 0x239c33181f711da 0xeac5ae8339114a)) (q (w 0x38427986230732 0x66454643398202 0x1c7424344058642 0x1e14383892f125a) (w 0xc243968773017e 0x14ac1b0872b0e4a 0x4f409f819303a2 0x1f9a229c32d1456))) (q (q (w 0x4f41db80c11596 0x1f7c331837b15fe 0x2d145ae840508a6 0x184c30a83990756) (w 0x29fa381c4f30c46 0x2174544849715ce 0x1c0c07081010672 0x184c30a83ab09e6)) (q (w 0x18b219ccab90c46 0x204c3b787038b46 0x200438886630efe 0x202454484ed092e) (w 0x1cce31180e10202 0x168c55d8af905a9 0x1f4c409832101a6 0x203440084530cc6)))) (q (q (q (w 0x2a345ab8ac088a7 0x7dc31184530632 0x12ac4044453901a 0x2d1422984e309da) (w 0xce440687fb0e66 0x83c109817f1572 0x7c430a86131552 0x2dc02383990756)) (q (w 0x7b4568417f87a2 0x107413a860d0b76 0x9542e683130596 0x149c31d89230b2a) (w 0x1e0c3b2862d0c62 0x1da4396876f0e46 0x1c4438a87190efe 0x183c23e8a171596))) (q (q (w 0x4e219cc4ed0c46 0xf5406080e10096 0x1c44378894f092e 0x1dcc3bf87690e0e) (w 0x149c39287230e4e 0x17e44c843d58896 0x13bc0d28b5d0a56 0x18b42fc8494883b)) (q (w 0x1dfc2d187790e22 0x1cac39188a90e5a 0x228a229c47d0a56 0x1d403b885507aa) (w 0x28ac30a86130286 0x68c0cc87990fbe 0x107445784530326 0xeac0f8847d09de))))) (q (q (q (q (w 0x195405b80470732 0x10761e8817f0cb2 0x73c38ac2f51419 0x123c06987e7111e) (w 0x28643ba87690e12 0x1e7c03b83e90736 0x112c22889d711aa 0x1dcc39285310876)) (q (w 0x229418c81a51672 0xe640f8841d11da 0x196432a80b70ad2 0x1c7a20ec3d102fe) (w 0x11fc27d83eb12f2 0x1da41cd8709090e 0x286403b877507d2 0x11444eb88d50f3e))) (q (q (w 0x10ec20d84490896 0x23a445c852b0a62 0x85c14080a889f7 0x50c17a82fd0d2a) (w 0x235440280770106 0x1f9c0c981f113ae 0x1c660dc879f0362 0x239a38fc0831635)) (q (w 0x1c64225873395e2 0x13ec0d887e71456 0x2ce43b986ef0e4a 0x7c447688a50632) (w 0x13ee02383990756 0x59412c83070651 0x50a183c0af02d6 0x9e405282290c26)))) (q (q (q (w 0xd4c32940a58caa 0x8a60f88245042e 0x52c40681470ff5 0x1d4114832902ce) (w 0xc1c04280a50162 0x7c4515871f002a 0x2a743ec40a58cb2 0xd52114c04b00ea)) (q (w 0x2c4055827904b6 0x2943e982298452 0x6c40c981f1040a 0xd561ad8796860f) (w 0xd540c780f90f2d 0x10d426c83070f1a 0xfb41fb84310852 0xeac1e183c107f2))) (q (q (w 0x64c29280470732 0xd5432943078372 0x1c66140809686ab 0xbf43a0c07b0285) (w 0x131438a474d898a 0x1e2c3ce87970e2b 0x64c05b839903e2 0x59a3b2c1b90362)) (q (w 0x133426887d31456 0x11841ff86530a26 0xa0413f83290162 0x8f4122824704f2) (w 0x85a194c07703e2 0x7c451587150e9a 0x85a402c0470732 0x7c43a6814305ea))))))))) (q (q (q (q (q (q (q (q (w 0x168c3f5492f898a 0x1c243b487750c6a 0x201449780c10912 0xe641da80770652) (w 0xf4405b856b008e 0x256c0a58188925f 0x10a421a871f002a 0x201c3f2871f8862)) (q (w 0xc1c3b2892f0782 0x15ac023839903e2 0x196420e84fb08fa 0x2dc0bf86370caa) (w 0x64c1e883190ad2 0xe6438f43078362 0x1d9619488048e3f 0x204c3d3871f0782))) (q (q (w 0x6c40dc83070fe2 0x11c1cc81f10326 0x196432a80b70ad6 0x1fc2183c41d02fe) (w 0xe644978329100a 0xed405b856b008e 0x1c343968b528653 0xca4497c4cb01a6)) (q (w 0x2032194c47d07a2 0x1da43ba86350b46 0x204c3e984cb0e12 0x2dc19481c3039e) (w 0x1bd2194c47d07a2 0x204c40387d30896 0x24ba384c1c3039e 0x204a497c31908fa)))) (q (q (q (w 0x201a4adc7f10e3e 0xe640f8871f014a 0x10d42148431008e 0x1f4c11487e4814b) (w 0x1c24497895b014a 0x10c4214843509b2 0xf041fc83ed07ee 0xeac0f882050652)) (q (w 0x14942b580470732 0x195432c841d09f6 0x15a405b817f0c6e 0x29618383d10632) (w 0xcb43d1829d06dd 0x1cac39686dd0ca6 0x8a62258b0d0a62 0x1cac39686dd06e5))) (q (q (w 0x1e7414e84510a62 0xc642b583ab0452 0xe74481422987a2 0x1c943b98707090e) (w 0x1e9c46f844d0a62 0xe641e084310452 0xa5c1b94229808e 0x20142718b08886b)) (q (w 0x17e43f884950376 0x1c1c38886310996 0x1cb43b9877f0ef2 0xeac39587250e46) (w 0xd6c44c470988fa 0x1c2429584e30ca6 0x1e32384c3191026 0x14c4271845106aa))))) (q (q (q (q (w 0x1e5a1aac72b0a56 0xcb41ad836f053a 0xdbc14e878c8e23 0x138c329832d0e22) (w 0x1de431885f90ce2 0x1c241aa872d0dba 0xc6418380a50452 0x13ec23e856b0756)) (q (w 0x18dc32a8659083a 0x15a405b83d102fe 0xc843b287de814b 0x15ac02383990652) (w 0x8a61da83d1016e 0x6bc3ef8715110d 0x221a114c2290f32 0x20042b5865306b6))) (q (q (w 0x5fc32c80a5083a 0xf040c98228860f 0xc1c271843108a6 0x107427d80a5115e) (w 0x11c1cc83ab03e2 0x18dc1e880b70ad2 0x2960bf86590caa 0x1dda114c0f91311)) (q (w 0x1814358862f0eb2 0x168c18c8a351632 0xca608084aa860f 0x224c1aac1a51619) (w 0x273408087ff111a 0xca220ec4bd0956 0x107444c4453897a 0x112c409441d88a6)))) (q (q (q (w 0x149c29581a5100e 0x121c5a28ad489f7 0x1de438386310c06 0x1cac392872d0ee6) (w 0x129c28c864909f6 0x19541d5841d09c6 0x1bc38b44fb8632 0x1a045048b0d0182)) (q (w 0x85c17e84ab1152 0x22bc451865304fe 0x18dc0f88453083a 0x107625e86590caa) (w 0x1da43788af11151 0x228c22585270e4e 0x107427d84e3115e 0x195432c80a5076e))) (q (q (w 0x11c1cc83ab02fe 0x2961e880b70ad6 0x273443d83550ff9 0x1964440886f097a) (w 0x2a320bfc8750caa 0x1f6c1aac31d0362 0x3ec2558a3909c6 0x1c1c4968486883b)) (q (w 0x1c9439687730f0a 0xcdc0d2852b0e56 0x2aac20e87fd09e6 0x11c1cc81f10c2a) (w 0x2bac25e88850c46 0xeac0bf88850c46 0x2941e880b7076e 0x294109886c82ff)))))) (q (q (q (q (q (w 0x201438f83c0883b 0x6e43fe87db0f2a 0x7c40c981a50362 0x1c0a229c0470732) (w 0x192643d84fb8ef2 0x17e4340c72b0e5a 0x19c623e86710a56 0x138c54486531109)) (q (w 0x21dc1d584530ce2 0x1ac61ad886c8ca7 0x19c427787fd0ca6 0x1954440841d08a6) (w 0x15ac1d58a89110a 0x5fc43b80b707a2 0x29ec440441d814a 0x21bc32c8663110a))) (q (q (w 0xeac43b847d083a 0x2960bf80a507a2 0x275c476892911cd 0x7c41af821682ff) (w 0x22921afc89d008e 0xd7c43788b30672 0x284c399435f8756 0x1c4c5498a1713ae)) (q (w 0x18c43b887730dde 0x29aa20ec3ab0c46 0x107444287f501a6 0xc341d58325083b) (w 0x10761d5841c88a7 0xc34229824d064e 0x2a8c1b1445387f2 0x59c1c583850612)))) (q (q (q (w 0x19fa329ca2b03a2 0x221423e8acb02ae 0x1f9a338c32110ee 0x19c43ed87f50672) (w 0xd7c2298653083a 0x10a426c864d136a 0xfe41f683f70862 0x188425e84c50782)) (q (w 0xeac0f8821705fa 0x15ac2b480470732 0x2941e880b70a4a 0x21440c983d486bf) (w 0xce433f89bf1102 0x21721eac47d09da 0x21dc0bf841d959a 0x5fe25e83ab07aa))) (q (q (w 0x241c48b814710d5 0x5fc44283d591c6 0x1d442eb417f898a 0x114e2db828d0c76) (w 0x10a432689b502fd 0xf041fc83ed0862 0xbd431084bd098a 0x15a40238399041e)) (q (w 0x2941e880b70ad6 0xce4544886e8ca7 0x4dc0588b5b0ce3 0x5fc25e82fb026a) (w 0x13141e084290bea 0x4d61cc83ab097a 0x22a44518147115d 0x1abc436413790de))))) (q (q (q (q (w 0x286c1db8853026e 0x188417d8a3f0ce2 0xa041d58205026a 0x82c023827f0c9e) (w 0xd7c11e824704f2 0x15ac05b80a50ca6 0x245a09ac3d10ad2 0x22cc51f8907060e)) (q (w 0x4de31082fb110a 0x10a42fa861b02fd 0x4dc25e84c50782 0x82c327813510d6) (w 0x8f4123827904fe 0xf44052865306be 0x11c1cc8205016e 0x2272052c56b0ad2))) (q (q (w 0x23f4261862105ea 0x193421883c0816f 0xe6431084a1098a 0xbd417e8216826b) (w 0x2dc327827f026a 0x193a05bc04703e2 0x11c0f8821704fe 0x122c4b98370826b)) (q (w 0x22643cb847d053a 0x304443888f065a 0x64c00a80ad017e 0x152c1cd83a70826) (w 0x253422e8a0307d2 0x8fc1258309147e 0x143408c835d0132 0x193c0f884bf09fe)))) (q (q (q (w 0x8ac32684310782 0x1a5409a820b05f2 0x11c1cc856b0ad2 0x224209ac0a51122) (w 0x15ac09a864d0a0a 0x4d62b58a8f014a 0x9741b4829911f1 0x9340fb8319033a)) (q (w 0xd4c42f88a71016 0x7c4107834906b6 0x224447b827f065a 0x21e447d88f301a2) (w 0xf0c1ec84bf12d6 0x193c32684310782 0xe6409a86210942 0x2942b58569008e))) (q (q (w 0x29405b889d026b 0x2d3a09bc5690ad6 0x12fc48388e3073a 0x287c10e417f8c42) (w 0x17b44da82890822 0x238a115c4690bea 0x2c6448b822b169a 0xb5c36387730d5a)) (q (w 0x241c18c81f701a2 0x22cc489861b1232 0x21ac442817f05de 0x1f4447e8137041e) (w 0xeac10280b7026a 0x2de052856b0ad2 0x8144358307120d 0x19944598661122e))))))) (q (q (q (q (q (q (w 0x2dc05288fd1232 0x4d4107889c826b 0x2adc2434135910a 0x23ca09bc39d0c6a) (w 0x23ec1028879060e 0x1964453865511f2 0x2dc09a8657014a 0x8ae2e7837282ff)) (q (w 0x97618e81a906e5 0x2242184c1bb0e99 0x195c0bf885f041e 0x2de05280b7026a) (w 0x4d627c83370c7d 0x5fe17a80f905c5 0x15721aec3211581 0xf46169835f8c12))) (q (q (w 0x1b843b486cf0e6e 0x18c21ecc77b0eea 0x104e4a78411956e 0x17ba250c32101a6) (w 0x262206c5f5081a 0x16c112456b8502 0x21da329c57f0b9f 0x3408946af8952)) (q (w 0x32c4a746c78022 0x1c1e3a885dc8d9f 0x44a384cb2f0249 0x21b2388c0050006) (w 0x964160471585c2 0x1c5e1c4838504fa 0x122a38fca6907ad 0x1c260ca80cb0e12)))) (q (q (q (w 0x18bc395ca150e6d 0x140c25447338ac6 0x1d9608384ac8ea3 0x24943b8c96f0911) (w 0x16c02a879c900b 0x24945588770925f 0xc9c126477188fa 0x1434328494d864a)) (q (w 0x1046208848892b7 0x58c0b584d502a5 0x54e0ec838b04b6 0x122a092ca950249) (w 0x2684400425b8e3a 0x25ce311841092df 0x25be07080e912dd 0xe2a4bcc0cb12e5))) (q (q (w 0x11c172499183b2 0x10cc2e449a1808a 0x282625a86209407 0x27a23aac7690ea9) (w 0x25324f4c0d30642 0x28361c4838b068a 0xa94126894d14ad 0x18ca509ca0d0562)) (q (w 0x28662468a15956e 0x1cda50dc3a10b56 0x1cac2ae47378ed2 0xf261e485dc943f) (w 0x1df24ecc9d90ab5 0xac41a5477d92da 0x122a4b6c3850716 0x28ae1e1847d1556))))) (q (q (q (q (w 0x282a51cc5070a91 0x140c2a44a578202 0x135c2a54a6988b2 0x13f426a854494d7) (w 0x1c60388a3694f7 0x15d253fc5a30c5d 0x2a3e10285b30756 0xd24327856705c1)) (q (w 0xe742d187329527 0x246427c88149547 0x1b2c4f44aa991de 0x15a417249e98e16) (w 0x2ae60808569895a 0x126410280e105c9 0x2b36300863e9597 0x27a4568c7590e71))) (q (q (w 0x50400f813c95bb 0x2bae2c0862095cf 0x1d543784af98cc2 0x113c1eb85df0de3) (w 0x9e41c4475580b2 0xe2c157834a84f3 0xac41264aff870a 0xe141c5833f068a)) (q (w 0x2c361d585709613 0x1cb430486cd05a9 0x121c39c870d144a 0xe744f480d30eb2) (w 0x84c170473983ee 0x2ce619f824c9637 0x2492185c14d0615 0xd241704b4d948e)))) (q (q (q (w 0x273e13d89ce969f 0x177a5a9c03f0ae1 0xf5a4afc62d12be 0x9f43274b57889e) (w 0x2d6e495838916b3 0x257a33cc6790001 0x1641eb4b5d8c46 0x2d86196838496bf)) (q (w 0x2d8e1a2827905c1 0x63a5b2c21505c9 0x183c09a4b678126 0x2dae19b895896d3) (w 0xb821acc35913c1 0x141425549e18506 0x14001811a96db 0xa6414b87a68237))) (q (q (w 0x2dc618e8b6a96df 0xdbc36fc6e10dbd 0xa040c74b738f0e 0x177a140c35705ce) (w 0x291c24c4b75889e 0x188c523c4f9026a 0x188c3184b778c1e 0x1e2414d87cc96f3)) (q (w 0x1ea414d891496f7 0xf402080a896fb 0x240c14d87a296ff 0x46400581149703) (w 0x4661ab8b1a822b 0xcae11e82450655 0xdba402c47d1009 0x22ba1b7c5a31602)))))) (q (q (q (q (q (w 0x2dcc09a4b838536 0x2dce30783370c46 0x1a0e38686830c69 0x1882386c3210e71) (w 0x188c55147398b0e 0x1a8e37086a29547 0x248a5c2c4c315f1 0x2ae43104a239446)) (q (w 0x12a42b2864c970f 0x26ee25f89ba9713 0x1b9209ac6230269 0x1b961d283eb14be) (w 0x278e09a833713c5 0x15aa52fc4f91245 0x10438c456b8082 0xf061cc83c08083))) (q (q (w 0x85a1d4c3970751 0x167c2e4421783e2 0x16c62ce85b08b93 0x273a101c1ef0405) (w 0x167c501471983de 0x26ee33089ba939f 0x81a2d7c5950b5d 0x7ac163420783d2)) (q (w 0xe961c783a4858f 0x16ea1d8c3910761 0x16642a645bb8b2e 0x7fe0f381fe8a9b) (w 0x28024d7c109135d 0x213c5084a0180ce 0x4d630781349407 0x2812508c60f14bd)))) (q (q (q (w 0x34c1ae4a05872e 0x297e0e48afe86bb 0x1082551c5791545 0xa6c3aa442189ee) (w 0x278e30789e28eab 0x20a9c23f02a5 0x19bc00046778cee 0xe634380388003)) (q (w 0x8ea337c6b70475 0x1af411d46878d72 0xb1e36182c68477 0xfaa35bc6fd07d5) (w 0x1c0421343eb8dfe 0x1536398854c884f 0x183235cc7610c19 0x1dfc01c460d8ec6))) (q (q (w 0x109e3bf84268073 0x1a2a35cc7730d71 0x1da4306468b8eb2 0x1a6639686988c1b) (w 0x19ba350c6e10d41 0x1db4000466f8ed6 0x1a1e3b686868003 0x1ba2354c7670d51)) (q (w 0x1d2c11d46bd8ece 0x19de39086768477 0x5235bc7210d6d 0xfd400a46c3918e) (w 0xe5e1cb801487eb 0x52370c8290029 0xe3400a46e9918a 0xe661cc8014871b))))) (q (q (q (q (w 0x521f7c3ef0029 0x216400a43fb87f6 0x1bfe46180148dfb 0x52380c8b70029) (w 0x233c00a47219142 0x1cc646980148e5b 0x523a5c8cb0029 0x222c00a47599176)) (q (w 0x1d8e3df80148ec3 0x523b3c8bf0029 0x1e6c00a476990e6 0x563f180148ed7) (w 0xffa009c01307fd 0x241ff476d905a 0x3e00783fe8013 0x1b0a1ffc8430ed9))) (q (q (w 0x79437046c39086 0x1ba642086e88dc3 0x26ba1c6c82b0719 0x7b42a6476d85d6) (w 0x1bf640d86fc8a9b 0x1c023b9c83d0dfd 0x209c39047019062 0x1cb6425872c8e43)) (q (w 0x1d2a398c84f0e61 0x20d43ac474b908e 0x1d8641187608eb3 0x1d9a3b1c7b30ec5) (w 0x207c3b447679072 0x1dae3c8876a8ed3 0x108200ac7d70029 0x69453944218c1e)))) (q (q (q (w 0x1d562bf87548eff 0xf420a9c32702a5 0x3cc39043d183ee 0x7dc2b1479181fa) (w 0x7dc4e582ce8f37 0xc5c18c87f28f7f 0xb141618a528fc7 0x274449987be9053)) (q (w 0xdcc33e86d68f7f 0x89a33ec0d3062e 0x20b659388e100b2 0x1b2439b835f059d) (w 0x168c317877b0eea 0x3a1afc1f70af6 0x80a42cc4ff0a12 0x162c500823304ae))) (q (q (w 0x168c5ba48738422 0xebc339488b853a 0x121624c8497090a 0x1f6a450c3371139) (w 0x1bf245bc319063a 0x1da245dc0fd01e6 0x15ba45fc0fd01e6 0x29542ef48c3841e)) (q (w 0xa6c02a8451044e 0x231e568855c918b 0xb3c465c6010d96 0x168c0fb857b06be) (w 0xa8c1578b38919f 0x233a469c38b070a 0x2a2a1afc35f0c0a 0x38425648cf836e)))))))) (q (q (q (q (q (q (q (w 0x272e49f8634935f 0x18b2500cb0106e5 0x24cc49f855d0c02 0x120423f8a5094a7) (w 0x2956065848e94a3 0x27aa539c44b07ad 0x2cbc2474aff8196 0x2dd60658b39825a)) (q (w 0x2c1a4e1c9c307ad 0x138c2584b8b8892 0x262c4f382d0971b 0x2bb45604b8f93a2) (w 0x2bb6102821e9583 0x2e4615782a30499 0x2e4e220844907d5 0xdca274c4e90a55))) (q (q (w 0x79c10f4b958532 0x1a6c3ae4b9783d2 0x2fe08280be9733 0x4345cdc34705c5) (w 0x2e7e273852a973b 0x2e8644e834f0ffd 0x2e841a38349102d 0x31407181269743)) (q (w 0x254c496848881c7 0x14ac39287231316 0x2e962d985dc9747 0x17625d3c6f107ad) (w 0x4c39045d99732 0x2ca5ccc009001e 0xe741eb4ba98106 0x1b40594bab80b6)))) (q (q (q (w 0x11242984bad8106 0x134073812a8893 0x7b42ae883a975f 0x16c0954bb183ce) (w 0x2ed61db84a89767 0x156a5dbc10f0e61 0xe5446088cd0b46 0x188c53f4bb9871e)) (q (w 0xc8e36883229777 0x18b2368c5a314a5 0x189c3184bbd8b36 0x9ac137863c977f) (w 0xe4c1c7848684d7 0x43c083872c84df 0x2ef62ca8bbc9783 0x2f0e0f481e70445))) (q (q (w 0x2efa128c2510c69 0x2bec3164bbf8622 0x4b2201c5ab0806 0x1a425e2c053019e) (w 0x160c4cb40398072 0x17d24cbc91711c6 0x5240b84bc78b7a 0x5c61a483828293)) (q (w 0x2f262cd85970c75 0x20525e5c3b70ad9 0x2bec3174bcd86b6 0xae015839695f7) (w 0x2f3e188832f06d9 0x12220a4c26d0291 0x1dca05cc0c50172 0x9b60048013001e))))) (q (q (q (q (w 0x89a128c25304a1 0xaa129c12d1666 0x22b45cc402b83de 0x226415d87969733) (w 0x1d263a485ba97a3 0x2f4e3d582bb122d 0x156a5eac33306e1 0x2b8a5ebc5950b32)) (q (w 0x1d3c2dd4ae38b66 0xa2c14886be97b3 0x1704109856e97b7 0x24007875897bb) (w 0xf5a5efc8eb0026 0x2f862978a4d949a 0x89219ec6d30679 0x43c2564a3d947a))) (q (q (w 0x11fc2434be38772 0x48436c836c88ff 0x147e28f812c97cb 0x190632185f90c81) (w 0x193a321c69b1789 0x2f9e32e82b11256 0xf9a5f4c72b0ab5 0x2de25f5c583076e)) (q (w 0x16f43264a2f945e 0x19ca5f7c65517db 0x2ebe5d780e3178a 0x7d418d85ad0e65) (w 0x2fce3118a8c97e3 0x2a441b64bf589e6 0x13c427386b69523 0x2f0c58e855e89cf)))) (q (q (q (w 0x26ba58ec1e703da 0x266c29549af8756 0x2bf62bf8afc9337 0x894599cb330255) (w 0xac4152824c9787 0x2fde48e852e8563 0x1c942944bf9825a 0x2936526852697f7)) (q (w 0x156a5fec5a314e9 0xaec1c54bff9266 0x4c007874a9803 0x2e4c2984c039216) (w 0x11841d383e8980b 0x1186312862c874f 0xf92603c06107cd 0x85a204c4090752))) (q (q (w 0x30262b8856d0506 0xe9a594c1211651 0x11b41f343a780da 0x8c1f0406180c2) (w 0xea41f04c0b87ce 0x2e0e14b8b82981b 0x303e295898d0911 0x14aa608c9530c79)) (q (w 0x25f431d4c139332 0x188c31d497d8a56 0x305e1d584a8982b 0x262c2d583a1124d) (w 0x1a4c0934927927e 0x306e28784a89833 0x18dc2b680b70add 0x307e18c862e983b)))))) (q (q (q (q (q (w 0x11421884a70781 0x13841f884da9843 0x13862de8a6289b7 0x1634611c6630c41) (w 0x142c22a8548984b 0x1cdc33d848c984f 0x30a631a87751352 0x2e9e2278ba71115)) (q (w 0x286630086071431 0x276a615c9ed0919 0x2864319855b0c06 0x2f9e2de8be693b7) (w 0x30b625b80fb1355 0x12625a9c03d16a5 0x1012617c52b12f6 0x1e02202c4f30c46))) (q (q (w 0x2a32618c62314b2 0x262c26583210c06 0x61a619c52b0e4a 0x2a4c3104c358126) (w 0x30e605282e4986f 0x12b261dc1010959 0x19543104c3d814a 0x260e32c8982987f)) (q (w 0x2532620c4510bbd 0x2c1a5adc32716b6 0x50a621c29d08a2 0xe92622c13d0076) (w 0x18d2371c66b0dc6 0x138c32846f98df2 0x312633184e0988f 0x2492625c3270701)))) (q (q (q (w 0x6c437a4c4d9276 0x15b4052856e989f 0x314e1d58a1698a3 0x4e262ac5c70c9d) (w 0x248a62bc0db00d2 0xa144f04c598c1e 0x40c08486fc93c3 0x168421d85f298b7)) (q (w 0x29561ce8a548be7 0xb8a62ec213169d 0x317e1a486510946 0x31861928b911541) (w 0x318e2d982890bad 0x109a538ca710a55 0x24ec2da83ad0842 0x131c310442192a6))) (q (q (w 0x12e41db83e0884f 0x319e307880498cb 0xe02630cc6114bd 0x562634c1c91722) (w 0x30443b74145828a 0x31ae23485f682b3 0x255e311832112ad 0x122a636c4bf0e71)) (q (w 0x24ec24d4c6f93b2 0x31ce1ce848e98e3 0x5ee0bd818302c9 0x60e18d825106e5) (w 0x49a128c4690a91 0xd7a63ac6cd0d32 0x19942a24c778632 0x2dd60d58b7498f3))))) (q (q (q (q (w 0x28da63cc1df18f1 0x130c63c4a3780de 0x44605e811098f3 0x4fa4a2c08b1289) (w 0xedc1f24c7b80f6 0x30366058c0c98fb 0x22e4382893b142d 0xe4c1c884bd090e)) (q (w 0xe3c5374c7f871e 0x116c2a44a6f872a 0x320e364873c9903 0xbec26181df0279) (w 0x26ae25a89aa990b 0x321e0e180750271 0x4f2644c4b91769 0x14aa645c2fb03a2))) (q (q (w 0x67c2954c8d834a 0x324614b8370991f 0x130c17d86650c41 0x32564998bb89927) (w 0x12a264bc1cb0a91 0x18ac2ad4c99877e 0x10c25c84ac8c57 0x10c25a84ac9937)) (q (w 0x1bba64ec3bf0ae2 0x74c2a24c95992a 0xc64341826e993f 0x233446085a310e2) (w 0x328e2d985729943 0x161c1dd8b530811 0x2b445dc4b538006 0x9bc464870b0af2)))) (q (q (q (w 0x329660e88c10b7a 0x23042bc8c95079d 0x14aa64ac38f0722 0x13444ff4ca78326) (w 0x27fe0ce836c89a3 0x32a6117827f0711 0x9ba54bc31b152d 0x9be5dc873b13da)) (q (w 0x232264bc50d192d 0x16243104cab8b1e 0x161c17d8620995b 0x32c618c82ce995f) (w 0x32ce460857b1771 0xedc6048c9b0ae1 0x25fc3204c9b8b0e 0x329665288d092ff))) (q (q (w 0x14aa65ac08302c5 0x83c1724cb789de 0x32ee44481011973 0x222265ec46907d1) (w 0x83c1194cbf85ea 0x3f403281409983 0x32562258c949987 0x2784662c659139d)) (q (w 0x32846288993113e 0x15dc2bd862110ae 0x325445a84c504de 0x9be44485cb1182) (w 0x198c32a867111a1 0x16041c88621119a 0x22d463f8ca48ce3 0x23242c08671098a))))))) (q (q (q (q (q (w 0x9be44482f504de 0x30f2338c10105c5 0x22e444484bd0202 0x222408082e504de) (w 0x9be13788b9197e 0x23241838cbb10ad 0x18846498661113e 0x22f426188cd1182)) (q (w 0xb94102887104de 0x15a444482f50202 0x9bc45e84c305ea 0x12322b4c8890202) (w 0x215a61ec38f0726 0x23045378bb91956 0x74c3f04a6f8aee 0x30f406080d3027a))) (q (q (w 0x30f6261888905ea 0x1c402583d31169 0xe3c1c881d30286 0xe4c069848c98ff) (w 0x36c63f448d871e 0x3cc1c6848d0fc2 0x2a644f68c3d01fa 0x130c2bb8a6f0e76)) (q (w 0x222417a826f117a 0x1ec45a438d90e2 0x15e442b80f912ce 0x4d45dc8cb31006) (w 0x1dbc3ba89530e6e 0x234418c862314fe 0x198432b889f1192 0x21c41c686211926)))) (q (q (q (w 0x130c46685691172 0x22f4460888905ea 0x1ec1f4426f84de 0x8c014813e871b) (w 0x123601f8c3a8047 0x13042b4c07b0281 0x215e0c981408fc3 0x227e2c580730465)) (q (w 0x1261df80910091 0x26f213ec27d0b91 0xa8411a48b9853e 0xa41d4420b8416) (w 0x132c0cc87348543 0x250e311894291a3 0x25f24dec2f31309 0x6dc5214a6f8c46))) (q (q (w 0x31c06a86789487 0x3c00987629773 0x3a61ec7cb0012 0x300a63fc45508ba) (w 0xb42601c90b0012 0xc8431848299052 0xc7c3184c958c46 0x11340d1852e9943)) (q (w 0x8041558230994b 0x12dc257406b80d6 0x2d6c1c242318202 0x79c0f58cb08557) (w 0x1d7c3918526895f 0x112c23e860f09da 0x131425e882f1066 0x2d6e31181ed03d6))))) (q (q (q (q (w 0x872655c1011041 0x68c14d8aa51236 0x1a4037878f1032 0x7a441080f30dc2) (w 0x13b401d804b03ce 0x2082658ccab1066 0x32ee3fb8cb381f2 0x74409e81431962)) (q (w 0x1f544c0881c9963 0x188c5ad8cb11303 0x213441b8849108a 0x196433282fb0cc6) (w 0x12ba5adc1e703d6 0x29f640e831914fa 0x32c641281a5066e 0xbd409e81bb1301))) (q (q (w 0x188c41081e703d6 0x299a4c0ccb10fee 0x13b423e875f0c1a 0x260425e88330c1e) (w 0x20940f681eb0c46 0x260617a88208c1b 0x1b7c1b983171039 0x1e3c03a881894cf)) (q (w 0x2122658c29d0532 0x18360608b5b0c1a 0x207418c89e5095d 0x4f465fc19313cb) (w 0x331e65888490182 0x206410e8a33095d 0x79c0f482fd103a 0x28cc3098cc69467)))) (q (q (w 0x2d6c412804b1962 0x212432a88450182 0x20ea519c60d109a 0x33264178cc79252) (w 0x33360f38ccb898a 0x20946668cbf0275 0x34c40e4cbf96b6 0xbf409c81cf0faa)) (w 0xa7414c878f1032 0x21144248a33197e 0x2094306884d0caa 0x306c0c116b6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,7969880750134456926341),(21,108312969494662),(28,84929621543246900267909127),(32,113260906021007),(36,64985998519938045824794759),(48,72846340893919642727358599),(53,8560068465856640852101),(56,65289410679057909577621637),(82,13356032097),(91,13356032126),(92,186918654631955),(95,968361341395042451),(113,1261025489930362899),(119,14462382474972792766470),(136,6715326496793754263686),(138,963870386419859607),(140,101167352111263),(141,963870386419851397),(144,3449113),(146,3025410157021814226952),(154,14093884498192089227295),(155,4612172462717984645180),(162,10478448724796764299284),(163,4612194980715517354025),(164,3189390417520020448685580660267959151621275666),(168,999920078253432979),(169,5192853989889966027088791220682898),(172,14056991008397483425854),(173,67103537305263849730130062),(184,77380661164111953577566384),(187,7047381403118297317523),(189,67405731727066671241920652),(191,104465886863513),(193,14020966716623856967712),(255,10773348927599370608644),(257,11544076420),(259,161631296610310),(261,8892375579808369025160),(267,819750800968704134),(276,1148519072331456665),(277,19647258394216945212899348),(280,8302034750497363517593),(285,14794766160564486242338),(296,77380144799411771631280288),(297,257506036793989633953746812936),(301,12544686795606588915732),(302,11806479192864883712025),(304,6383316631413488566420),(309,14093884496544902029359),(310,1053962173398220900),(311,1253443),(316,77378373754333815083688096),(318,1144046262788145329),(320,67102172214685994126139542),(336,13691822229),(341,5192928278684144918924048632905885),(344,8892384591956164354210),(355,1819486138784964626),(387,37783101282017120117661734),(388,7416352313389977116820),(389,855787295844065437),(401,117268165960611931365933084),(404,999917878961954969),(405,12685009052),(412,4686035998007800414261),(414,14757962747159198941214),(421,8633945526239057166495),(426,4612235510914549817373),(428,9408893424920318804130),(430,68727664451613),(431,4612194980714644938793),(436,160950945671151468505186172948),(439,309519165702284252952962400288),(454,70125667467947571225632921),(459,887298196832829572),(460,896305396087570564),(466,11953940561512800755716),(467,8560262140434175893637),(468,13691822212),(472,1468216364308684806),(480,963883583378350214),(484,911158025127196106314228301833),(488,881506399244266231986032812052),(490,76775644883496626086191157),(492,115154169283443240294711316),(497,7674750867053080813704),(501,15053020595190753755202),(503,923326993851793540),(506,932334193106534532),(509,986377388634980484),(511,119860593524899),(513,114861087508177387602452557),(514,4686035998005518393373),(516,8560262138234951237764),(518,9445818464106941358256),(520,563017029134024724),(521,563017029469569044),(526,963862685005815845),(528,1022576860013884418400430186569),(531,77379812753510446111588504),(538,11806208974137992675345),(548,1585329197751574560),(553,2576168112700828905866535981408297),(560,208915598770267),(575,22817759300),(578,65969876167093161302309371872576454660),(582,7969961814377993674887),(587,1540282755446259734),(590,1265563178176659478),(592,563017029469511709),(599,1387177409069359139),(613,186922480082973),(616,9445746396066468855963),(621,15034196124),(624,1153061708514205879),(627,122408425186410819356295234),(628,1585320401255530527),(637,1927609368179515493),(655,1445673074249859080),(678,224307083763778),(692,65289410679062857581273238),(693,113260906135695),(727,13429734148748914294828),(728,15906472108),(733,1648379043718479918),(740,1144046262788145326),(743,89464347903039054343880729),(748,84931208287543697500405808),(761,9445818464103182475345),(774,9482315587099579146261),(789,881451091441421184915596673085),(800,1720444884026638398),(801,1950081180787482629),(804,1927609368179515444),(809,89464679944432381115809817),(821,14351864145614343290884),(822,13422788677),(823,14352044302795457003554),(824,968378385838825625),(825,14647012050793696116740),(826,118761685434463),(827,14942159955973048942596),(828,15089733908562725355524),(829,13134568226422340083780),(830,4611978781543446609949),(831,4685909891720340357152),(832,1589839396126728244),(833,187475122028604),(834,11843318661460032880688),(835,14499618255385133416482),(836,1950087779065298969),(837,3481873),(839,1445688469291827220),(842,833265998501306502),(844,3514649),(845,3547417),(846,3579091724402914983968),(848,3547421),(849,3547423),(852,3252519),(855,999917877820309556),(856,140200551637044),(858,3547433),(859,14942340130748496445506),(860,15385134061506068627506),(861,14610298719827390726178),(862,3252551),(863,14905446625006743552034),(864,15089914065743839068194),(865,129202415255684),(867,963859941059395735),(868,3547445),(871,186922815430681),(872,15385147569556574478372),(879,3547457),(880,80273342496803),(881,2028429149014349121198275170451460),(882,2150183033198643116711202311913476),(884,80273342496875),(888,3023177),(889,3481929),(890,3579060207451256389661),(892,4612172460518827065376),(893,14610298737421724516418),(894,756685010740740136),(895,729663412976517220),(896,900800198816596040),(897,1711436586065731685),(899,14130714927699528908848),(900,24785488198921455625486344),(902,37782658474595356214894621),(904,963857191877664901),(906,104465954029620),(907,5192891141994123632034088530215056),(908,1053947328648847525),(910,109964048244800),(911,12581147876616525348872),(912,864771401797632064),(917,3121509),(918,80273342496892),(920,1143994578694602878),(921,309521886043808464727020372004),(922,187473242865696),(923,3449189),(924,140751985516728),(928,65289410679062857581273236),(932,1783487032539594798),(933,1080944183911415920),(934,905316444572688532),(936,1013428677844263110),(938,4169450589554852831249),(939,3481969),(940,963850593599782998),(943,15237560108916392214578),(944,100065357119620),(945,684627416702812184),(946,972895730301067411),(947,1008886589873487968),(948,80273342496820),(949,657604719426961424),(950,869295344739147911),(952,5755915627436295004182),(953,80273342496868),(958,3137877),(959,38387896309796549140422687),(968,7084373967159050666048),(973,107598382910851808959569961),(991,126034354072493372836585513),(1008,68009493773195773224362134),(1009,85766269542453),(1020,711649014467035166),(1026,531476438914875412),(1044,419245489656327939787882393938688118669316),(1046,89467889907615574369050641),(1067,7969822186296669437985),(1068,9408893443614701092999),(1081,7416419872880536379524),(1093,911161652015335430037306875921),(1103,7416419872882549883013),(1104,1144014365272825887),(1115,85770296107069),(1116,8633945523490613698722),(1117,6752265019837868179496),(1119,824242854582845492),(1121,130857454461097),(1122,279807093712985176152765308945),(1123,15680218908594258329636),(1125,11400641839687277518884),(1127,12987016787980630630425),(1128,3579091733748159602717),(1129,5192876272810820787439669213397137),(1165,2892073),(1166,2892057),(1167,3579091706258489769992),(1168,3579091717803831664662),(1169,14093884498194169839678),(1170,1540295950055694358),(1171,229256563826765),(1172,563012082606874660),(1173,9408893426020367302818),(1174,1720444882952806462),(1175,900799093062967305),(1176,77077323026176458423279776),(1177,3416421),(1178,28412966809682178847457288),(1179,369312763308326932),(1180,1148536666665377990),(1181,3383639),(1182,2810185),(1183,3416445),(1184,3121505),(1185,4686036004055785652256),(1186,4462669916623847844076646281920645),(1187,2810137),(1188,10367601645863683375126),(1189,1540282755446104086),(1190,8633945525139679756445),(1191,22817726484),(1192,999917878961758361),(1193,3383679),(1194,3137917),(1195,38388006990259340922232861),(1196,4686035992508564471839),(1197,1153061707440439455),(1198,7969822190145161576469),(1199,37783433377477285340905520),(1200,37783433377478385121165392),(1201,101715093749800),(1202,141295566454848),(1203,68010047175512486482985096),(1204,119307280056392),(1205,119303454654488),(1206,5192893616363044919269152202686623),(1207,58035228310822711600554007),(1208,12581210934708829569094),(1209,572025877656207380),(1210,141304357945408),(1211,141295700901952),(1212,4686035989759650930713),(1213,2892119),(1214,38387896309803697107091488),(1215,38387453493361538668937248),(1216,12416393251),(1217,140202632290463),(1218,1153040265353035945),(1219,13134550210373355077668),(1220,1148519072331456662),(1221,3416405),(1222,2892117),(1223,1544788004810915872),(1224,77379554359467531004412061),(1225,127556637876393),(1226,1044953324540321961),(1227,9371914354632258617416),(1228,3514721),(1229,176478126587936),(1230,1445708813008764960),(1231,2629941),(1232,109413756493959),(1233,1878030185027371028),(1234,118761685852310),(1235,101709120864280),(1236,3449173),(1237,123709487833238),(1238,14093884494345342271571),(1239,118761684787223),(1240,9371923354684687646792),(1241,101715093651496),(1242,77380144857965164930662604),(1243,3137857),(1244,7121168378863580069916),(1245,132506252288184),(1246,1153040265353027753),(1247,119307279859764),(1248,77380144799410672119652512),(1249,31435650338658765123092488),(1250,2150158270771006118241827568320546),(1251,828762948092739719),(1252,77380661164111953577566368),(1253,229256563884092),(1254,1148536666664984729),(1255,1144046262788087982),(1256,3416373),(1257,2793781),(1258,3025572302003441532948),(1259,119307279974472),(1260,12581165904211053658180),(1261,940872212773717115897454755860),(1262,31435797993681095894532116),(1263,65288783377167763232702612),(1264,131403989049519),(1265,38388006850631808615448607),(1266,562985690770726944),(1267,186921540542484),(1268,15643401961846073491485),(1269,436893148883714068),(1270,3514709),(1271,725163659089150004),(1272,72846340790327503502999688),(1273,725165861937872960),(1274,725165861937872926),(1275,1044936279962443912),(1276,8302007728899599098006),(1277,7416419872882348327024),(1278,77380661308242536426627225),(1279,11806208975238779363353),(1280,4612172442925298745376),(1281,1143998428126150782),(1282,633896030576569881606447734944),(1283,77077212179048040338997390),(1284,1153049063056924856),(1285,12349366422),(1286,5192876272810673208979631618916509),(1287,72845197092194933510815880),(1288,14093884498192089202719),(1289,5192893616363044901254203937390749),(1290,1535796200598241340),(1291,1540300898059345990),(1292,4612172461617533386772),(1293,37783433323419794349195284),(1294,27985068100),(1295,14056905430107817787428),(1296,15348200035464847687728),(1297,314474553411886585107184074812),(1298,107598124629397786098835497),(1299,12416393268),(1300,12415565848),(1301,1531271706961149972),(1302,3121473),(1303,4686035980413936566304),(1304,2793769),(1306,279804976653788186214161260582),(1307,65288783422205409042309253),(1308,77379554463065167451390111),(1309,103368729025237493637333062),(1310,11843278096073809510408),(1311,77380144857965164930400428),(1312,1387154318989631508),(1313,711652310518341665),(1314,3449175),(1315,314473646569808295661580574742),(1316,68723033915421),(1317,3449161),(1318,31435650401713008532815880),(1319,5608458756888971116553),(1320,262468376417292007190525165572),(1321,15385147566807795408932),(1322,1531279403542355993),(1323,968375087236669593),(1324,229256563998780),(1325,194072191909948),(1326,4612235510913610252320),(1327,633896029395852146902847185041),(1328,13134635782615975370788),(1329,1153061708312879287),(1330,12618144956902162448454),(1331,15975173128198878920733),(1332,77380144799408473029337248),(1333,77379554463061318959366301),(1334,70124486732194071404748933),(1335,38388006990268139364401184),(1336,38387896309796550079922208),(1337,99136086640987943144554504),(1338,1878060425221546052),(1339,131953610170477),(1340,3121495),(1341,77379554476576516559077533),(1342,562985691710251040),(1343,14020088513050473963580),(1344,19647332235247982129446932),(1345,3514711),(1346,89464348029142593159110694),(1347,89464680070535919931039782),(1348,4686035998007800414273),(1349,1585329197751541792),(1350,4612235510914549776416),(1351,7449665575),(1352,37783433354935644885319712),(1353,9445881511750328058039),(1354,18858262548),(1355,14020088513050473668653),(1356,3514697),(1357,2695465),(1358,279803768023161519357078847496),(1359,99135643779503741924089881),(1360,633896029395834128106291191965),(1361,38388006967745191814332452),(1362,12987016787982039646225),(1363,118210856140872),(1364,1144031963700494431),(1365,13422338100),(1366,186923755389001),(1367,1531333831247413300),(1368,10469187605),(1369,8633913990596103823522),(1370,193528073035808),(1371,3121493),(1372,8597155634078012596377),(1373,169882935590932),(1374,4611956263545444007956),(1375,28253503508),(1376,68723503702036),(1377,67102393593621030745907350),(1378,139651399532613),(1379,1080973870121197640),(1380,10330361346455935041553),(1381,846806604210942188389648711719),(1382,14093884494344604074046),(1383,68723839246361),(1384,3481957),(1385,22817431572),(1386,13423263813),(1387,1540314091997552710),(1388,1711436586065436741),(1389,169328347734041),(1390,13171538255968993574941),(1391,648571678091714612),(1392,1157493831026343988),(1393,14094388937636923261046),(1394,1080973869248716869),(1395,7969822190145161576581),(1396,99136086609449551411879961),(1397,140753663361208),(1398,10921224649951651635236),(1399,864783495820804121),(1400,12101573074642065236038),(1401,563017030879035412),(1402,68727463575572),(1403,226507784814612),(1404,132506252411064),(1405,940942028867007175288410374204),(1406,131948442361897),(1407,3579028675655385718809),(1408,176480005750844),(1409,229256563556412),(1410,3023201),(1411,34156139369260888378179616),(1412,5192893616363044919269153611989152),(1413,141295700902000),(1414,15570616391),(1415,8321703957),(1416,122060287959063),(1417,27985068052),(1418,2531609),(1419,2924873),(1420,89464680070542517336350758),(1421,104465954169007),(1422,3837377668280098250760),(1423,7379454324941129851014),(1424,1387137825643986969),(1425,279803768023161506162335227924),(1426,66497856775238581375606917),(1427,8321835045),(1428,1265547233580154912),(1429,756683907134595081),(1430,14093884494344268267571),(1431,2793753),(1432,3481897),(1433,1337586683192983560),(1434,20737310740),(1435,22818627666),(1436,306262368525123592),(1437,117660160016448),(1438,819741999438700567),(1439,519972560624373217060127971893758233247778),(1440,29319919505397767626555414),(1441,1445673074249875464),(1442,141299996352662),(1443,89464237222577360865640456),(1444,208915598377011),(1445,14020912673427993042964),(1446,1724943534777884694),(1447,1148524020201087142),(1448,105564323971112),(1449,14497161351),(1450,176478126473248),(1451,99136086640974748669059080),(1452,1153061705091522735),(1453,1157531217375166499),(1454,38388006967749042185568304),(1455,99135754491495030840434705),(1456,9445602263833815285823),(1457,9445602261634725044384),(1458,101167351906439),(1459,67102393539577835217404049),(1460,14093884496542821785631),(1461,4686035992508765798431),(1462,1148541614534877334),(1463,1080943079768596521),(1464,4686035992508765560861),(1465,314474552120375782775898505247),(1466,436886549196644360),(1467,38388006850641155605127190),(1468,208915733127228),(1469,8855121781692070961176),(1470,1080943083728019497),(1471,6494006103054195196039),(1472,1080943082117406761),(1473,1080969466973855761),(1474,132506252148889),(1475,9445705861468651970713),(1476,9445881511752274477271),(1477,34156139369260888176853024),(1478,118210788769887),(1479,1878038432035807252),(1480,8633945523490613641361),(1481,123314603042287727034376258),(1482,11806425149670160670752),(1483,1333122667527872547),(1484,981897982156210240),(1485,869295895434485910),(1486,968380035106267295),(1487,1585336894333083680),(1488,106115690905630),(1489,4685909895567288565780),(1490,13577880060690558484528),(1491,2535581006341135180018942040219656),(1492,62870636594536924620849285),(1493,99135754586074471641456665),(1494,62871559003799854209179781),(1495,983009018435119846320362479641),(1496,195720318353443),(1497,10330505466592283009046),(1498,122060287959241),(1499,76774722469722402436710526),(1500,15089733919009159684102),(1501,14020097521898996146236),(1502,25502392427),(1503,208915598417979),(1504,968374535333118076),(1505,257506036793998641153001570312),(1506,1261030437799796741),(1507,9445881516150992011440),(1508,1720444884563615838),(1509,130857454723273),(1510,1148522920621867038),(1511,11806479192865621934111),(1512,869294795519819792),(1513,9371815281487770419216),(1514,11806208967541325561887),(1515,1603340298196131908),(1516,1837530228068040750),(1517,122105418783587037975224354),(1518,132506721902767),(1519,981902380337037398),(1520,257520848090832965900827885576),(1521,972895730502393991),(1522,1265547233580253216),(1523,9408924973757881524386),(1524,14056905430107817787460),(1525,8892303539258976182408),(1526,140754603090142),(1527,17114734814),(1528,309521885896220983196318539817),(1529,4686035998008270094368),(1530,4686035998005988163615),(1531,1265564827913945120),(1532,29319919473846178935898120),(1533,1873550777608962080),(1534,15385147569556574478404),(1535,15385071003414905503812),(1536,77380144655277889709932689),(1537,1080983771162443888),(1538,1010265461698437987236273733664),(1539,70125667467947571359654023),(1540,1044943977416294534),(1541,8560262142083443769477),(1542,8560262142083645120710),(1543,436900846404632596),(1544,15237582629114894729278),(1545,235851754487840),(1546,14093884498194169970782),(1547,122060287959111),(1548,1873515038850072596),(1549,1148538315999994054),(1550,17114710248),(1551,14020088513050138124341),(1552,122608969900183),(1553,1085495068042207416),(1554,1085486270942552248),(1555,77379554463060768935116959),(1556,37782916828106974120345620),(1557,235850747641876),(1558,123709487833241),(1559,35666890770368059538669590),(1560,210565000568892),(1561,4612122919271846379549),(1562,57430433512784046031290513),(1563,9445881502404479221943),(1564,896317493198635105),(1565,972895730301067417),(1566,981897982155882520),(1567,1148550411701649592),(1568,111225344855152483302244369),(1569,34156139369260887371415569),(1570,7969822190145161560199),(1571,140754602672223),(1572,140203907358903),(1573,58337681387912967379746973),(1574,1860051523598999574),(1575,3579060207452061868061),(1576,15973810273),(1577,1540340482491293783),(1578,140754602672303),(1579,55616491367525793297211525),(1580,14093884498192559169598),(1581,6752265023136403062824),(1582,1148524020201087151),(1583,77380661272213188645421239),(1584,633896029395834120409508454545),(1585,13577880095875534782568),(1586,1044953325010231492),(1587,572008835561209876),(1588,4746561749540568281227065086435473),(1589,77380144848956865694474416),(1590,140752589496504),(1591,32644834507279763241467924),(1592,15237542077474378661910),(1593,186923755315220),(1594,1391629878721429524),(1595,4612194980714980483113),(1596,1013431976714576025),(1597,65289410679062857111486612),(1598,8560262145931734450312),(1599,8634089656273023344775),(1600,77379554490087314904318097),(1601,2924853),(1602,1013416029299327124),(1603,55616823417926319323906193),(1604,14899929289),(1605,7969862720892540469396),(1606,1585320401457127455),(1607,1585320401456848921),(1608,11806208975237504303121),(1609,127558449897625),(1610,1711437685778194461),(1611,77380661308242536426627217),(1612,122060287959175),(1613,118210990358696),(1614,127558450077831),(1615,77379554490089514531528857),(1616,1711436586065240109),(1617,127556637737071),(1618,12986944728737324982289),(1619,193524851810398),(1620,5192871321050516035932785344807072),(1621,118207768879139),(1622,140751985377449),(1623,1153040265353109657),(1624,5645320741830841999395),(1625,87421443301411),(1626,56825417187140972093513861),(1627,1585320400987095071),(1628,101167352062102),(1629,84122773250078),(1630,72846340934460285912645768),(1632,8560118013149324804232),(1633,65289410679070554162667655),(1634,9482707449202274214062),(1635,563012080727523363),(1636,900788652534431779),(1637,8006576047459993419811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465857,get4 s1465857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299c3bd8a7f1075 0x64c0e987d5063a 0x260409f813d1962 0x2114424884d0c46) (w 0x20dc26186610cae 0x3045ad88250c1a 0x28ce18c881c8c1b 0x278c0d080690f1d)) (q (w 0x3cc41987f70dc2 0x2134410810101f2 0x2792533c03b0cae 0x1fdc5338837034a) (w 0xdb24f2c8491966 0x2da43c386df1466 0x20cc31181a5066e 0x20dc4268cbb1956))) (q (q (w 0x211433086551092 0x2d6c41289e51962 0x28ce257881c93cb 0x12bc4244a679092) (w 0x18d42e9852c9957 0x195441b884509de 0x4d41b9884d0cae 0x254c4cc86d70ef6)) (q (w 0x1b1436689d10d92 0x20cc42484af0632 0x50c0c988210202 0x32cc3fb898113ca) (w 0x1b322e9cb5b104a 0x21244c0c4af1826 0x20cc41b81a509de 0x20942e984bd0986)))) (q (q (q (w 0x207465987f716b6 0x16ea2e9c0c10c1a 0x83c170460d8e8e 0x27965f281268e8f) (w 0x57e058815f0159 0x18b25adc32d02fd 0x20ec2d18bb10e56 0x271e08789c68e57)) (q (w 0x79c5f2c39d0abd 0xa6c5cb4cb183da 0x3f407986e09967 0x32ee0cb836c8dc3) (w 0x4b24d6c9ad0931 0x12340a04cbf80aa 0x333e0e28384999b 0x122668c2890705))) (q (q (w 0x1ab45cb404980be 0x163c663884480bf 0x11f435c4b9783ce 0x18ea663c1ed03d6) (w 0x14c2669c62309da 0x168c5d84cd5889a 0x1543c74bb19076 0x15bc21983c099af)) (q (w 0x32de0cf8cb699b3 0x334c29385d10e55 0x1e04392862309da 0x1964665862099b7) (w 0x324c41b8cdb109a 0x168c41d4ccb83ce 0x337e2de8c1c99bb 0x1c143af8623109a))))) (q (q (q (q (w 0x131441d882f155a 0x11f40f681eb0c42 0x1f542778c3299c3 0x7140e888370fee) (w 0x30ce40e819303be 0x7ac19080d31579 0x2af2671c81d03ce 0x2af640e81e703d6)) (q (w 0x1e3c10782b50469 0x2e5c2778c2f0346 0x1fdc0a184c3106e 0x38437080f900de) (w 0x20bc41082f508fa 0x30cc55e80c10e9a 0x1b8641082f51972 0x16042c98cc91089))) (q (q (w 0x198c6704b9783ce 0x2722664c82105ea 0x1224311884d0ba6 0x2114665898b198e) (w 0x1b841868b971992 0x208417a847d1866 0xd2432c82aa8dc3 0x331c3ea8623109a)) (q (w 0x21146658c3319c6 0xbd441f81e51992 0xd2415549c99042 0x20fc0f28623109a) (w 0xaac35c805e8557 0x7ac02fca0d0512 0x1f540f6883f03ca 0x1ae466d42ab99c6)))) (q (q (q (w 0xaac32c884d0c46 0xbd423e81ed03d6 0x15dc37088191042 0x30cc4e48581108a) (w 0x20dc332805e8557 0x30cc67187d50556 0x7b441f81e503d6 0x206441082f508fa)) (q (w 0x17e4e485770dc2 0x211440c8a351075 0x7a431085810b12 0xaae40e831903d6) (w 0x24a4422858119c1 0xaac262882f1076 0x209441082f503ce 0x174c55e42ab80be))) (q (q (w 0x17c412881d0632 0x2cd456d405f8556 0x2d3a155c81d01a2 0xaac3d846e1841e) (w 0x270202fc47d00be 0xc3416a42ab8982 0x1d0626087409383 0x27264178cb11075)) (q (w 0x2b6c16985d30f61 0x174e40e81e703d6 0x333a02fc05f1091 0x10ac2a54a3585ee) (w 0x88466b87b0957b 0xe14144813103aa 0x132c3ea894d0706 0x1cf439d86b513da)))))) (q (q (q (q (q (w 0x188440c857b1762 0xb84549883b041e 0x20fc0f281e905c6 0x31742fe881d03ce) (w 0x208432c82ef0692 0x212402f860f109a 0x794270884483cb 0x183c42688210cb2)) (q (w 0x160466f41e580be 0x1dec3648a328443 0x20ec424831914fe 0x79441285f9103a) (w 0x183c4268221108a 0x260441b405f80be 0xcb432884e30a0a 0x207402f883314fa))) (q (q (w 0xb6c41041e59092 0x14145b686210ca2 0x138602f8833096a 0x1ec43fb84bd1399) (w 0x20dc0f281b7034a 0x79602f883309c2 0x20bc6588c831465 0x212441d85770b1a)) (q (w 0x138432a81e489c3 0x13863bd8b7883cb 0xc6425787d58d92 0x21240f2884d103a) (w 0x64c21d89ea83cb 0xc342d0838b0bee 0x1b2456882d50ac2 0x344639870f0e16)))) (q (q (q (w 0x20dc3d8882f073a 0x12d425e84b91076 0xadc2c782f90c42 0x20740f681e703d6) (w 0x2094331805f1066 0x16c58e44af83ca 0x1ec4417839d0afa 0x188425e84b91076)) (q (w 0x2094331805f1066 0x12be257881903ca 0x20823fbc3ab07c9 0x79441284af05de) (w 0x12be56d881c83cb 0x18d20f2c58103c9 0x21242d188218632 0x20740f288451076))) (q (q (w 0x272241bc6c90ef6 0x32c241fc5770b26 0x20bc0f288450af2 0x20cc31084b91076) (w 0x3374316498180be 0x196442688490c46 0x211417c883f1302 0x1dec3658ad103ca)) (q (w 0x20de41b88250d92 0x20ec424857b1761 0x1b2c56881e5108a 0x174c41bc8371032) (w 0x20fe41b84ae8ba7 0xe2a4c0c83714cd 0xc34144878f03b6 0x2064167821f1966))))) (q (q (q (q (w 0x2ec439e86b50b12 0x7ac0f482fb1092 0x20740f2884503ce 0x20942e98577106e) (w 0x12bc3d841e99302 0xf920f4c83703d2 0x158403d83b70736 0x15e439b8819105e)) (q (w 0x18b439587750af6 0x20ec42685a30c46 0xbec31088490cb2 0x79c41f87b1097a) (w 0x211402f883303da 0x209202fc1e903ca 0x207441b805f1956 0x796037814280bf))) (q (q (w 0x284a0f3c46f1471 0xc341c541e985da 0x7b624683ee83d7 0x153210fc26f0f79) (w 0x103c150426f872a 0x12608580488543 0x222a105c5850415 0xc43943958af2)) (q (w 0x15362be8baa895f 0x2bfa2b0c29f1951 0x15e45d345d38356 0x108627b84208e57) (w 0x11e23c7c60f1359 0x334a23cc47b07da 0x19c257447b8c1e 0x108621f8420895f)))) (q (q (q (w 0x10fe1f280290811 0x1ec64978a4f0f81 0x17162e285090c99 0x121a3dec1fd05a5) (w 0x11f41ce871f8e3e 0x1b8e02f86e29033 0x157a40ec9d305ad 0x1942412c2d31906)) (q (w 0x251c492482f86b6 0x182c2084833824e 0x168c37c48378c0a 0x240413646f98896) (w 0x18c106823284db 0x2c00180de9077 0x262c56c8486907f 0x1a3406b4845927e))) (q (q (w 0x23c206bc05f0cd6 0x205a335c4f309de 0x19ae335880909da 0x29fa346c97b092d) (w 0x6bc3e9484994c2 0x68c3c5484d8f1a 0x1e72426c84d0332 0x112c22888dd1722)) (q (w 0x222e1788cb890e7 0x2492497cabd0a89 0x25ee293894792f6 0x1224247839f14a1) (w 0x151a4c0c05f0b4e 0x256a4d6c46309ae 0xbac370434f869e 0x272649983d08dc3))))))) (q (q (q (q (q (q (w 0x19024e6c31b0c61 0x13d431d47078e0e 0x1bac1d849d38c52 0x13d427b89c49467) (w 0x1b7c1b54a4f80be 0x116c0044a618ef6 0x6740954a6788ca 0x17c59f4a7d81d2)) (q (w 0x602f8000957b 0x19e2528c05f14a1 0x17c339467980be 0x19de02f86768ce7) (w 0x1b0235fc05f0d7d 0x17c35d46c180be 0x19be02f866e8d77 0x8ea343c05f0d0d))) (q (q (w 0x17c242423b80be 0x271602f89c4890b 0x2eba56cc05f17b5 0x17c4144adb80be) (w 0x17e02f8bb89053 0x27fa57fc43b0bed 0x17fc59649ff866e 0x1afa596c2d1163b)) (q (w 0x4044454b3f8cee 0x694279869c972f 0x1ec11b469d866e 0x29411a4ba78b26) (w 0x1afc34f81489757 0x1c1a0a4c6770ce6 0x112c2ee469f8896 0x2ebe2728c0e8e0f)))) (q (q (q (w 0x4c004800f0ecd 0xb2c06b4bb191ee 0x153c05a80350d72 0x1254492801b02ae) (w 0x122424386310c5a 0x1e0c4c5893f148a 0x188c537847b0f02 0x183c276847d043e)) (q (w 0x106433c83ea82af 0x6c1d080b5006a 0x121c24a89250a4e 0x262c52289990912) (w 0x11f43c087830f0a 0x26422a7c60f09da 0x154450c4991929a 0x12aa5dcc60905aa))) (q (q (w 0x7dc1694bdb820e 0x8d4010822e9867 0x12843028a488043 0x15cc0f88ab29907) (w 0x600080ee9567 0x674077c0e91065 0x32ae05a80d69953 0x32c627584e50df5)) (q (w 0x2d2a659c2f305c5 0x2d2e49f89d101a6 0x183c27c80e90931 0xd241a389131022) (w 0x2046382893b112e 0x2044245839d1201 0x130c46e8c3d01a2 0xff41fc83f3097e))))) (q (q (q (q (w 0x185c6284cc788fa 0x331c4754cc98b3e 0x21fc66488f7096a 0x36402286c2998f) (w 0x1f2c0a1814101b6 0x814025805b0aea 0x27a454382270fde 0x1e6c39e8ad10d6a)) (q (w 0x21942d1839d03ee 0x1624487890b11ba 0x9b42bb85810b0e 0xa2443f8cc70c42) (w 0xff41fc83f30b3e 0xdd61bc837706ea 0x31621bbc20f0ae9 0xaec485457589da))) (q (q (w 0xfc1e046c38f4a 0x2a1e0fb82268f4b 0x167c2b780470ad9 0x1bec35e83b0808f) (w 0x50405d81428d7b 0x16a62d489c4998f 0x1a52664c6590c9d 0x15bc34ac62105de)) (q (w 0x332e2cf8b530b0e 0x333e112820505c1 0x188c356893f0c59 0x167c1ba8cc91226) (w 0x9b42c0890b0b46 0x333c1fc83f307fa 0xa2444b82ef121e 0x219402d857706ea)))) (q (q (q (w 0x1a52667c8dd0b12 0xf0447b8665096a 0x15bc2b6804718a2 0x1a561fc859f199e) (w 0x23dc33284bf1995 0x167c34a858718a2 0x28ce33c8a328d2b 0x210c439844d0d85)) (q (w 0x2b5a125c8dd0496 0x30f2361c2e90756 0xff41fc83f30d2a 0x324c6288bb08d2b) (w 0xc341af887e9087 0xbec3328385121e 0x2ec4125895e90e7 0x243c43985a30c46))) (q (q (w 0xb04136886503b6 0x244c2bb85871216 0x332442185810b12 0x91c2cf82410512) (w 0xfe41fe869506ea 0x167c421424b87e6 0xdd61fe83f907e6 0x324a1f9c0db0271)) (q (w 0x11bc2f643f98b0e 0x167c62888f70cc2 0x3641cc43fd8b3a 0x1a560e7813b01b6) (w 0x90415f83fd0579 0xafc2c082470496 0x90612582470482 0x230a125c59f18a1)))))) (q (q (q (q (q (w 0x12fc1e042bd8b3e 0x162415e42bf896a 0x259a120c241112e 0xff603d84c101f2) (w 0xf9a421c99f06d5 0x12ee25d887380ee 0x256a489c1b706e1 0x11f4556499f86b6)) (q (w 0x332e08684b095af 0x2402667c2cd06e5 0x21fc102890f060e 0xbcc43282ef115a) (w 0x167c12085ef1216 0xc1e2cf856f0b3a 0xbe42b78047042d 0x23da023c59f048e))) (q (q (w 0x2b3c3e5424798a2 0x11c456887f05fa 0xd7c4328307121e 0x22b443f89010632) (w 0x242c183890f008e 0x16742cf82410bde 0x7644088388808f 0x3441ce87ef0916)) (q (w 0x11f443f89011906 0x12fc25a88dd11d6 0x1f2c487824b11ee 0x11c310824106ea) (w 0xc1e13889c4808f 0xc641af82bd10c9 0x240443f8047115a 0x167c12085ef1216)))) (q (q (q (w 0x11e44b890f0b3a 0x11c2cf8665048d 0x91e15e88968483 0x242c123835f10c9) (w 0x21fc18c80470cc2 0x22b4487824b11ee 0x8da023c9010482 0x51c485424183e6)) (q (w 0x161c2c0886511ba 0x243c43f80470b12 0x29417340479202 0x13b42934247868e) (w 0x2e3a15ec44b0497 0x2c5c1e7437581a2 0x266c1b9459d8ab6 0x1f2e55b8aac8b3f))) (q (q (w 0x7dc16747ef8c5a 0x157c02582409023 0xb0c167424187ae 0x3441ce8b8e90cb) (w 0x11fe1ce847e90ff 0x2b6244bc66f0e7d 0xa4411348ad8cee 0x16c1eb48dd83ea)) (q (w 0x394075867891d7 0x2406029867291ef 0x271431383130c5d 0x243e17583889217) (w 0x266e19a83310d7d 0x2112487c347121d 0x1bc1f9484588fa 0x261e1ce898687e7))))) (q (q (q (q (w 0x4a258bc1b91921 0x892669c04d01d6 0xec61d88031006e 0x106e211841b0bb9) (w 0x13dc24a841f1829 0x335e2d6862e8847 0x88c1138269040d 0x135426b8b9899b7)) (q (w 0x337e02a822699bb 0x18ba01bc0370445 0x76440546278c4e 0x5340c34ce1837e) (w 0x1ff44c4888499c7 0x7dc18b82d699cb 0xb1e33b82c699cf 0x7ee18a81fb05ad))) (q (q (w 0xb8a66bc31b19ad 0x33ae1768ce98692 0x932676c2150ae1 0xb9419f834503e2) (w 0x1d7a677c04705c6 0x1752678c59b0b32 0xfaa679c419083e 0xbb409e4cf58c52)) (q (w 0xa4c14686ba99ef 0x21961898864851b 0xcbe19783330d75 0x227448b81d103d1) (w 0x11c3e8884f0fea 0xcce0e387d283d3 0x88a018c031006d 0xc424d8033005a)))) (q (q (q (w 0xc6164875e805b 0x194201bc1f105c1 0x1441e942c98692 0x3f4396475f875e) (w 0x33ee14b878899f3 0x932495c0471255 0x11c502424d808e 0xd2e023834a940b)) (q (w 0x28fa550c0471541 0x11c4a64a3f808e 0x26d602389b4929b 0x25b2506c0471419) (w 0x11c38c496d808e 0xd6602383588e33 0x297a584c0471611 0x11c0044a5f808e))) (q (q (w 0x234e02388d28013 0x3a5c8c0471721 0x11c009400f808e 0x216602388588027) (w 0x2f9a158c0470561 0x11c5094be7808e 0x31a60238c689427 0x22e2630c04718c1)) (q (w 0x11c63f48b9808e 0x299e0238a6698ff 0x2aca4c8c0471321 0x2d40004047808e) (w 0x3c43964001843e 0x7440ef87e89567 0x33fe004876899fb 0x177a680c10905cd)))))))) (q (q (q (q (q (q (q (w 0x19bc1914d038532 0x2400987608647 0x130403b89669a0b 0x3426009872c9a0f) (w 0x117422a8c7f0012 0x22bc0df87f09a17 0x343e4c58aac9a1b 0x33843f481cd0fa5)) (q (w 0x344e0078cfe9a23 0xaa44954d158026 0xe2268bc3850716 0x26e268cc92b1172) (w 0xcfc45c49b9838a 0x1ee268dc38b070a 0x1ff268ec86d01a2 0xb3a68fc7af01a2))) (q (q (w 0x1d43ce4d218c0a 0x240078d089a47 0xc3c18a86be9a13 0x1f1406888789a4b) (w 0x348669086309a4f 0x34a63e680d11101 0x2ac43d680d30f6d 0x21ec06887c69563)) (q (w 0x1fde3fb849a9a57 0xcce4fa83330fd1 0x34b60dd81c30f15 0x34b43e981cf0f19) (w 0x1f4e03a81428f1b 0x15cc21d82891749 0x83c2c583e30042 0xae42c8823487c7)))) (q (q (q (w 0x34b62d18562974b 0x1b1e0f886c705c9 0x345c19283271a31 0x24c0544d198cbe) (w 0x36406d87669a5f 0x26e40dd88009a63 0x7040ec88009373 0x34d60e687fe9a67)) (q (w 0x214c3ee8d19110d 0x74c3ef4d199046 0xd441264d3783be 0x280c0a0435786ae) (w 0x26c44718a3700f6 0x312e1548c4a9363 0x4f269cc0d50001 0x3c00a4d3b81b2))) (q (q (w 0x346269ec0090026 0x554448888703b2 0x34fe0f9855c9a33 0x20326a0c4c112cd) (w 0x226a6a1c807155a 0x34643ee4cf999f2 0x25bc5d082e29a33 0x1e2a4b7c0e901c2)) (q (w 0x34126a2c1d303ba 0xcfc1264d05801e 0x13b408f852a9a8f 0x34d669a88909a93) (w 0x4e2106c20d1a01 0xd2a680c06301ee 0x28d41c58d4b8552 0x351e1a28d46946b))))) (q (q (q (q (w 0x19e2260c4c11985 0x22326a6c0c5019e 0x35026a7c8910e82 0x199c5094d4180f6) (w 0xd5c561824c8ccf 0x9ae135836a9587 0xf8a6a8c5b70bad 0x1d8c1d58d5380e6)) (q (w 0x355607081030936 0x8ba137c26f0d71 0x253235cc0210406 0x346c506829f853e) (w 0x132c1908a149aaf 0x3566261813c942b 0x356e07c81c70279 0x21e46aec4c30ffa))) (q (q (w 0x2abe4d48aae9abf 0x8b43ba807310f6 0x58c186825916f2 0xd5c0c082610112) (w 0x424081876905c2 0x207c23e820f0113 0x30465c82618382 0x336666c85709ac3)) (q (w 0x273c2b74d638b12 0x1ff46b08ab09acb 0x30427684f91abe 0x357e44184ed10f2) (w 0x74c2618a37117d 0x358c4d085709ac3 0x12441e185891acf 0x35ae25f89849ad3)))) (q (q (q (w 0x21d432882df1ad1 0x356216fc6571ad6 0xb7c65c4d5983a6 0xd6c3a342df910a) (w 0x35b644287fd1ad3 0x35b22eecb050bb9 0x138c16f887909de 0x1cb26afcd5f160b)) (q (w 0x1ff26b7c0fd01e6 0x11f40708b7704c2 0x98644180c11972 0x1ff40db80f90f6d) (w 0x183c0708b77185e 0x24926b8c47d1972 0x183c54189991a92 0x21e46b888829a93))) (q (q (w 0x9866af82611ae3 0x3044418b711ab9 0x9846b88ab10fb6 0x16244c942619abe) (w 0x195c6b58cb91842 0x22026aec88505be 0x17e43818d718442 0x6943928c2f127e)) (q (w 0x38407c87fd191a 0x32e4441887b08fa 0x35ce6ae8879110a 0x125c6bac3ab1325) (w 0x3840748ce49aef 0x121c55585931aee 0x1c94391898b1276 0x1edc0db847d0a56)))))) (q (q (q (q (q (w 0x9846ae88791ae6 0xa7c68d42619abe 0x338433283470712 0x13b427c88790ffa) (w 0x346e6b08c8499c3 0x10bc30e856b0041 0x20c0548a0d0166 0x1c8c6528795056a)) (q (w 0x1bc51b87fd1276 0x38445f80f9124a 0x346c43c8cb903a2 0x183c0e8874d10ea) (w 0x19946ab40a999c2 0x954191456b83b2 0x18c4316830304ea 0x220c3118923182a))) (q (q (w 0x21e46a487790f0a 0x338405487b70ad6 0x21bc30780c102aa 0x1ff407c8c848153) (w 0xc8e27684f910f2 0x130c0ef81e5117d 0x6643fe41e5990a 0x187607080f9185e)) (q (w 0x153c0cc8999173d 0xd1c62c87fd0f0a 0x220c171887b065a 0x79443c861d10e2) (w 0x2a43ed8ab10646 0x207c23e860f10de 0x1b8443740a98182 0x2a613080a9110a)))) (q (q (q (w 0x10420f2c0e916ed 0x1caa130c623063a 0x35aa191c39d00ae 0x5e404444118cae) (w 0x220c38a8b770ffa 0x226070881f08fa 0x5e6100889f1ac5 0xb7c3918c8d10f1)) (q (w 0x15bc6bb864b1276 0x1c541ad87fd0b12 0x3840448b05110a 0x5e406e4089841e) (w 0x1ff407c810906ae 0x1244441871516ee 0x11f405d80e1103e 0x36c08940dd8112))) (q (q (w 0x16244c989a10732 0x207c248871506b6 0x22406e88850176 0x15a2044c2e5041e) (w 0x83c04440dd898a 0x11f413088828113 0x18d42d18d7082f3 0x22dc24489ed0ef2)) (q (w 0x221423e888310f6 0x2a404487db02f2 0xe0c57185ee8113 0x220418682b70b1e) (w 0x168457085a30c62 0x27b457989530ef2 0x21ec24486230e0a 0x11f4307886f1106))))) (q (q (q (q (w 0x5e4370888482f3 0xbcc054808910de 0x2a63e58b788113 0x15ba0bcc0791749) (w 0x6e466a42df8b82 0x13bc0d28c2e8a9f 0x1876237854a8ad3 0xdba325cb4d16d1)) (q (w 0x3c43b0436f853a 0x1f2e3e5863095c3 0x2b8e2c786610c41 0x171e2c485c71839) (w 0x2c1603780630e59 0x4f43b980f11019 0x32c25a6c80d1a02 0xea41f44b9f8ce6))) (q (q (w 0x2e9620483ed0852 0x2ab2642c0631ac5 0x67c6174ca5931a 0x16a62d385a899ab) (w 0x80a670c0f10ed1 0x8d412b8d630006 0x135c0094d018466 0x27642434d1b89aa)) (q (w 0x27b430084fa93b3 0x35762d1848713b2 0x21b266ac4ef19a9 0x2ca409540898112) (w 0x357e6b888849653 0x2b8a6b0caad10f5 0x69c49b4d738986 0x27661ce89d89aef)))) (q (q (q (w 0x359a6bcc4c51309 0x9fc16f4d67841e 0xb7e0ec894d0712 0x324a6bdc2211109) (w 0x216467f4d7d8b12 0x216626b84d51a36 0x33fe26a8d1b1a25 0x20a4135c33504d5)) (q (w 0x1b2416b81fb03fa 0x2e3c36b87810e1e 0x11f409b4d138916 0x20826c0c5a31aff) (w 0x360e26589ed0ef2 0x35fe2d183191afd 0x15ba6c2cacf0111 0x3845bb4c6398c6))) (q (q (w 0x356c3f888131ab2 0x130c23e80c101a6 0x364031874a9b0f 0x28dc07c8d5b0282) (w 0x2b942454d8983a6 0x1e04070898b0fc2 0x36244098b6916ee 0x361c13087f103a6)) (q (w 0x245c44c84c308fa 0x1d346ad8d428fc3 0x130c29283331a9e 0x1dd44d4847d1b02) (w 0x3604471433394fe 0x2da43fa81d30e9a 0x11f42d18d830666 0xc6453f876f12a6))))))) (q (q (q (q (q (q (w 0xa3c6a843338112 0x353e0608ac095cb 0x22418c87e10666 0x4f40608c6e8667) (w 0x28dc4d88a03073a 0x168c6c187f503a6 0xccc3008623122e 0x1494044847d0986)) (q (w 0x3ac02781288667 0x21fc6898693009f 0x32e23f0c47d073a 0x2b3c3e649b181c2) (w 0x1ee2689c0890cc2 0x24ec23e849b1aea 0x1f042c98a7f0ede 0x32e43dc4d5181a2))) (q (q (w 0x35fc6a880e101a2 0x11f457980890632 0x36143e84d518b46 0xccc6898d510c46) (w 0x8ba199c6610cae 0x1d5c2ae81f318c6 0x83c3ba87770e6e 0x22742d18a7f0b12)) (q (w 0x17e42fd860f122e 0xc6433086570666 0x347456043338112 0xbcc17e80890632) (w 0x35bc6ac43338666 0x34c3f981d3146e 0x3402631c4c30182 0x16241078c85990a)))) (q (q (q (w 0x192a680c4910786 0x23841fe88151552 0x246430784911a02 0x192c070888a8c97) (w 0xeac24a464b9136 0xff403d8aa907ca 0x122c1cd866d0b26 0x1b14366893b13da)) (q (w 0x11f42488c6305a2 0x226c26189190c1e 0xff6044864b0c0a 0x5046ac80d91609) (w 0x2aca325c1d30986 0x35bc44d46c581ee 0x74c51b864b1567 0x22426183fd0fc6))) (q (q (w 0x15bc1da85c887fb 0x46610789930232 0x124440a8aa91951 0x462325c9190c1e) (w 0x1f8447081198b26 0x24643078661119a 0x195c04480d10c96 0x122c08c866c98c7)) (q (w 0x181416886cd13da 0x344325847d18c6 0x19841fe87cf0112 0x328a631c6570666) (w 0xeac1b3863d041e 0x183c23e849b024e 0x162434d893b12a6 0x19b4245870f0e0a))))) (q (q (q (q (w 0x1c121b3c0d108fa 0xc624589dd0062 0x328e32b86610231 0x15443398ae50d75) (w 0x1b243ab82d30f7a 0x3ac387870b0c12 0xd9c245803101ca 0x233423e8ca30cda)) (q (w 0x34432589190c1e 0x198448a83fd0f9e 0xc3c18a86570666 0xf22018c08918c6) (w 0x4a424d828f0b6e 0x24ec2108757138a 0x1c1438585a50d36 0x19b42458c6f0e1e))) (q (q (w 0x183c466847d11c2 0x224068864b0232 0x180448a83fd0f9e 0xfaa147c9190c52) (w 0x26c4147436791ee 0x318c18a830f0062 0x22419986570cc2 0x226a018c3331136)) (q (w 0xc6199803105e6 0x356462280f30ee5 0x1fac26181d3146e 0xa3e06080d31a56) (w 0x3644b380630ee5 0x28dc4068b4d01f2 0x1fac2618b6b03a6 0x359a031c47d04c2)))) (q (q (q (w 0x198408c84910b12 0x18c3e381e5101a 0x195c483828f0632 0x18e449847d0112) (w 0x241403182f31125 0x11439640318062 0x4664f6894e80c7 0x32ca130c20f1ac5)) (q (w 0x28dc396428f86ae 0xf261798cb88667 0x202a1fec0f715c1 0x2a32210c8fd16ee) (w 0x15462b481a50bf2 0x16965bc8a791249 0x19ac2a888170c1e 0x108623e84910842))) (q (q (w 0x11f444980a91139 0x13b42d240a98632 0x16de18c889d0b4b 0x16dc314c60f1139) (w 0x195421080f91122 0x108607080890632 0x83c60e864705c1 0xc646c088d70b26)) (q (w 0x23cc47c808905fa 0x131449d87f68b6f 0xe6c403876f0b26 0x35746c0806f1042) (w 0x203440987f90b46 0x22418c847d0ad2 0x154627785508f7b 0x16242d18d3f1981)))))) (q (q (q (q (q (w 0x1fde31887750e6e 0x204c3fc806f101a 0x1ef42fc85fb0aa2 0x3e407e80f30b6e) (w 0xbf4044831908fa 0x1f722dbc42101c2 0x1ffc3dec88d0612 0x1dd44d484890182)) (q (w 0x168c6c08d831042 0x22418c85511132 0x29e6070889308fa 0x22423dec0c10f79) (w 0x108433485b714f2 0x2afa210c03106ca 0x2de401a87751a72 0xc6423e8a890d3a))) (q (q (w 0x1ec6a7813e8b6f 0xbf418c88e3098a 0x16de2db85a494f3 0x22418c80a914f2) (w 0x222c4488629023a 0x3232314c4210062 0x1bbc5784a7989de 0x11f453b8136957f)) (q (w 0x310a09bc0890632 0x321c3ce4ae18372 0x131463d4af19a86 0x12240608ae115e2) (w 0x168c41087751352 0xbf4044847d1132 0x24fc4104137826e 0x4dc53c8a770e4a)))) (q (q (q (w 0x222c44888930112 0xc421086290caa 0xc456787c4826f 0x3552210c1370112) (w 0x1dbc3bb893b0eae 0x3604410839b0f82 0x4243e685a31aba 0x15a43e887af0caa)) (q (w 0x2b3c18c80e10b4a 0x1696179847d0112 0x32e22dbc3190b6d 0x2b3c3dc82f30b4a) (w 0x2b843c445a58112 0x1f343fb85a300f2 0x1ee43e0865505e6 0x17ec30787cb0fa2))) (q (q (w 0x2b3c3e385a50bf2 0x11f418c81370842 0x15a440a41378112 0x32e423e80e101f2) (w 0xbf409b803111f6 0xeac2288b408843 0x73c20484ef0f52 0x1d3408d88150326)) (q (w 0x164c07084910612 0x18a08dc07b098a 0x46c05d843f01b6 0x238403d84c50b26) (w 0x4dc210889a80c7 0xd661ac82e08237 0x2c1467c8cc10402 0x16241078cb901e6))))) (q (q (q (q (w 0x46c30789191136 0x46e09b884b05fa 0x19b41d58d530e59 0x126c08181090736) (w 0x1d5c40a8b0b0916 0x13bc276898b1276 0x20cc34986910d2e 0x11f406880e1024e)) (q (w 0x46c3e781b70112 0xbcc018813711f6 0x102609b889b0792 0x1e41448c410f51) (w 0x15643368cc1045e 0x1d5c590848b03e6 0x1a4c34b89d11316 0xbcc65c80e1024e))) (q (q (w 0x2c2c44d8589041e 0x6dc20485ff0c1e 0x241408d87cf01a2 0x22423e813711f6) (w 0x6ec1f940318062 0x40c084872c8237 0x34dc51b87de826f 0x2494389898b0996)) (q (w 0x200445984f90c1e 0x199426186570f22 0xfce07c80e108fa 0x1e14508832d0e8d) (w 0x183c27c89251506 0x229c405865911fa 0x32e407080f907e6 0xfce10c89630112)))) (q (q (q (w 0x3572204c665110d 0x10244484421873a 0x20121f9c03107e6 0x2bca204c0d109f2) (w 0x34423e85a58b46 0x195c45988a90c46 0x2243dd8661115e 0x18a61f986650062)) (q (w 0x188c57985a311e5 0x196433188fd11f2 0x11f431488a71a4e 0x25e21f9c3f30062) (w 0x3a420446298642 0xd1c625828e8813 0xfcc4b247cb85f2 0xad45d643f38062))) (q (q (w 0x9d444b85ae8fef 0x248c451839d0626 0x18c43168ca108f6 0x21143c2874d090e) (w 0x2a0c0c9898b127e 0x249461780c10e26 0x13b4311847d100a 0x8644d38cb8908b)) (q (w 0x1eec422888701c2 0x17c2422c8b30112 0xa3c2d9843b055a 0x221c400847b0a4e) (w 0x38407489530e4a 0x2014382898b0b42 0x2114068848915e6 0x172c2c7862309da))))))))) (q (q (q (q (q (q (q (q (w 0x22423e86691166 0xc445888270a4a 0x1d3445145f187e6 0x25ec06081930896) (w 0x211623e8805185e 0x222e454871d1ab9 0x1f7c4dc8613146d 0xf0c445489781a6)) (q (w 0x22bc458888b88fa 0x22a41cd8d5c92c7 0x228c2c984c507ca 0x24ec24d83ab12c6) (w 0x1bc44b84890e0a 0x200407b80f10e42 0x11f4070884509de 0x8644d388af1162))) (q (q (w 0x32e444348458f76 0x22410c89a7108a 0xc42f8865507e6 0x35741cd83e2908b) (w 0x222c45188a900e6 0x22bc08481030e42 0x122438587570caa 0xbcc23e80311162)) (q (w 0x38424d83ab110e 0x2004382893b0be2 0x12244c58725196e 0xfcc044847d01a2) (w 0x221c1e48031108a 0xad45d443e38062 0x1bc3f887a70be3 0x34c0c981a30876)))) (q (q (q (w 0x30bc4bd88130e96 0x3e407e80f3100a 0x13b465c847d01c2 0xbe404487cd122e) (w 0x1e22422c6630cb2 0x112c22887c10fee 0x25ec55881930876 0x1f442768805185e)) (q (w 0x1db407c81030ec6 0x17c23b6c0e108fa 0x1f94380879d00de 0x17c607e80f30e9a) (w 0x188c23d85cd0c59 0x1e142f887d10fef 0x10ec2258451127e 0x34c3898a830326))) (q (q (w 0x2494617897b0182 0x3843b6866b100a 0x348a2f8c47d0922 0x28ca3b6c1390e9a) (w 0x3b433f8a6f0b6a 0x1d343b688070346 0x1734579488b88fa 0x225e23e862308f6)) (q (w 0xf8c4b1c2f91971 0x196404488450be2 0x2bda2f8c3f307c6 0x10fc06083ab18e2) (w 0x2b142c984c50e9a 0x1bc48385a31aba 0x71407b80f10e62 0x11f424884ed0cd6))))) (q (q (q (q (w 0x1fdc47140f181c2 0x112c3a6893f0f0a 0x3043898a830326 0x20144928c2f12f6) (w 0x1ee4070847d01e2 0x196433185f11132 0x241a078c3f307c6 0x374471847d0842)) (q (w 0x1244276866b038a 0x1db23fbc65905f2 0x3040c9844b08a2 0x11f44028c2f12f6) (w 0x254c2d9847a8edb 0x11f42108892908b 0x1c9444b852692f3 0x1224382898b12a6))) (q (q (w 0x34c3de489788fa 0x222c0e887dc8f7b 0x31c06980d50f7a 0x1db44bc88970182) (w 0x2243fb889d05f2 0x1ee41f983e30cb2 0x198c2f8889901e2 0x2382078c21f07c6)) (q (w 0x28dc2f8c4c5057a 0x245417c80f319f2 0x24123b6c1d10cc6 0x1c4c4c5847d155a) (w 0x132c3f9876d00c6 0x1c4c49d898b0e46 0x22423e80e1124a 0x1f3c1f18663122a)))) (q (q (q (w 0xc4078897709da 0x258c44d406387e6 0x18e1f180f100c6 0x1fc407087cb1131) (w 0x13b464a88051a1a 0x1de442389171026 0x11f4068848913da 0x1db6276889681e3)) (q (w 0x6d43dec4510a61 0x18d42d189068fef 0xbe45d08381061a 0x1fdc3d582b50392) (w 0x32dc078876d102e 0x262c4f687250ef2 0x3c6068847d0912 0x13b406880e11009))) (q (q (w 0x198c03180f112ee 0xc404483e30cb2 0x6fc3e5476d87e6 0x132c0d587348f57) (w 0xbe43b68cb88e6b 0x18c078889b07c6 0x2241f186590cc6 0x1c0a031c3f30062)) (q (w 0x7cc45485a3143e 0x7ce3c8806f1982 0x34457a85a31151 0x22bc65c81f30f76) (w 0x22cc443865505e6 0x16244bb85fb0bf2 0xde61bc82e083e7 0x344092819f102d)))))) (q (q (q (q (q (w 0x280c39887d10206 0x8d4010804b0076 0x32e410780e106f2 0x7cc17c8659113a) (w 0xfcc031860f0b12 0xc6018808908fa 0x169c2d186e70749 0x122441080d500be)) (q (w 0x3b44c5893f1606 0x13bc64685510e4a 0x149a031c31908fa 0x1bd2076c489131a) (w 0x65449b4125835e 0x149c2d985f283e7 0x188c276847b0c5a 0xf8e4f684ca86f3))) (q (q (w 0x4246b143f38d9a 0x293a2a8ccb9041e 0x20cc1988335052a 0x154214ac9e50456) (w 0x15461798d6b0922 0xbf46b945f38062 0x1db626b8c3c8deb 0x2243dc8acf110d)) (q (w 0x2dda2f9c5f30dea 0x11f43dd87af1362 0x1f8440647cb85e6 0x11f418c81e51006) (w 0x1f8606886230c1e 0x3a427c8c4d0e09 0x11f43f0880104b6 0x201a12dc0d10c1e)))) (q (q (q (w 0x1f2c12d88a303ca 0x306212dc08908fa 0xc64074819d06ea 0x22cc40b8ac501a2) (w 0xbcc6b5825b0fa2 0x96e37a80310112 0x221c23e81e50ffd 0x17cc12d889d0f72)) (q (w 0x12fc128425b8dea 0x96e110825a84a3 0x226a1bac19d024d 0x344018864b0aa2) (w 0x154604486f50f9e 0x19b22f9c99f1135 0x122c44d82f31ad6 0x67409386931316))) (q (q (w 0x15442f9881501d2 0x96c45887cf01a2 0xc4044847d0dea 0x15462618cac84b7) (w 0x10843e345f385e6 0x11f42f987cd0f82 0x96c01882f31ad6 0x154617e855084b7)) (q (w 0x96e12d87b90062 0xc412d85510f9d 0x16241798d6684b7 0x35ac2f9c4910aa3) (w 0xc43f0c2f30f97 0xbcc6b585509007 0x200c6c288869117 0x1f8444d425b84b6))))) (q (q (q (q (w 0x5fa12dc03104b6 0xf0c2a847e186b6 0x183c2db48038922 0x225e11087d08b6f) (w 0x25ac2f98d790b6e 0x163c31080891006 0x15424b1c03105e6 0x35a43e849799af2)) (q (w 0x1f3403185b70f5e 0xf0c4c28d7912d6 0xbcc01880890be6 0x1eea031c963043e) (w 0xbcc248806312f2 0xd4c38c40638062 0x11ec66082351166 0x264c17085b307ba))) (q (q (w 0x83c2a8862118a2 0x122438289530b12 0x18c0688d85114e 0x22423e849105e6) (w 0x35e2031c25b0062 0x88444c425b85fa 0x22423e84210152 0x96c3dc40a9911a)) (q (w 0x2b3c44980310152 0x18c44380630112 0x2a612d85f280c7 0x226c03180310f9e) (w 0x88448c45b780c6 0xf0c2a8889a92c7 0x192a4bcc0630922 0x8d438c835306a2)))) (q (q (q (w 0x264c17083dd1982 0xc417989bd041e 0x22445885b701a2 0x18c4bc88e10b26) (w 0x25aa031c0631136 0x16242a886210786 0x2a821a8c2f90922 0xb7c1c5429f853e)) (q (w 0x324c3dc42df83b2 0x253468b43538b12 0xd441a988908b6f 0x22721a8c0630062) (w 0x25341c543538442 0x168457f464b83a2 0x2ee44ed82418482 0x192c3fa80d30642))) (q (q (w 0x314411085c1109e 0xe7417c82b706f2 0x2b44379870f0d92 0x1c944f687790e16) (w 0x2ab438289531316 0x16da38cc47d0b12 0x1c6444c45b783a2 0x18c01880890be6)) (q (w 0x11f41a884210786 0x12441e18589084e 0x149403182f90062 0xc84341471986a2) (w 0x20c42db49798996 0x171c56389790fca 0x16cc0ab88e30442 0xbe423e825b18a2))))))) (q (q (q (q (q (q (w 0x1b843dc45b78b12 0x31442d981570fa2 0xd4438c85890b6e 0x55e03180310112) (w 0xc8450a8bb90481 0x2b44379870f0d92 0x9061ce848b0e16 0x8be0f781f1045d)) (q (w 0x188c12085510fb9 0x163c15b80d108fa 0x9061e1849105f2 0xb7c120880306a5) (w 0xadc31084c7045e 0x47417c84910b1e 0x10243ff42418786 0x183c19283850682))) (q (q (w 0x1584010820285bf 0x26441c4823d04fe 0xb7e0ec82df1172 0x11f416f86290fb9) (w 0x180450a42df85f2 0x227453b8d190ab6 0x122c3858ad10432 0xc9604480d108fa)) (q (w 0xb7c00681f11ac5 0x188426385f3064a 0xf0c1ce82410b12 0xbe41b280310922) (w 0x2240ab811d00c6 0x12442a8888c8483 0x264c1ee823485bf 0x90416f4325841e)))) (q (q (q (w 0x1fa46888d568483 0x11f430786290812 0x1b8447e42df9072 0x35ac44882f905be) (w 0x18c17c80310482 0xc92120c08902ae 0x131c1a982df856e 0x163c15b83790c42)) (q (w 0x18c17c80310922 0x1c144a98525023a 0x27b43bc898b0e4a 0x55c06882410912) (w 0x3c21a8c08908fa 0x32b2204c3650c1e 0x18dc2044561898e 0x168c57a80f08813))) (q (q (w 0x10240688365122e 0x1ffc63087dc81e3 0x1fdc65b89790f2e 0x1b8453b88231132) (w 0x262c392835101e2 0x55c06882410912 0xbe4018808908fa 0x96c2a840f180c6)) (q (w 0xc444984910f8e 0x324c3e3415781e2 0x17cc449424191e6 0x23621a8c0f10786) (w 0x22322dbc8f31ad6 0x16da2e3c8911ad6 0x18c17c803106a2 0xadc1bc435181e2))))) (q (q (q (q (w 0x1c9438289530812 0x12244f687791316 0x32b21bcc47d01a2 0x1b84449440985f2) (w 0x55c1a88379120e 0x18c018808901e2 0x1f3c054889a81e3 0x1f2a054c0f10062)) (q (w 0x18c018889b05f2 0xf0c2b0415781e2 0x251c55243518922 0x75440a87a901d2) (w 0x1fcc6ab81bf0326 0x11f416f89150e6a 0x164c276860f1096 0x238444d82f9130a))) (q (q (w 0x4740ab88fb06a2 0xbe401880890152 0x2462018c0f100c6 0x3c4018889b0dc2) (w 0x1a141b5403180c6 0x2a60d18aa480c7 0x1522078c35705d1 0x3a41ba41578986)) (q (w 0x144c28d8d0485bf 0xdd606987f486a3 0x6fc5508d4b0709 0x144e48d822686f3) (w 0x2d7a28dcca50a4d 0xc344694561889a 0x17ce2c088808b6f 0x32fa314c1b51591)))) (q (q (q (w 0x31843f54685836a 0x1c6641e87a3101a 0x336c11386a90519 0x13e40ca88328d53) (w 0xf4239ac60f01d2 0x1c3c38586c915a2 0x1f2e177886c87a3 0x15ca401c3d10911)) (q (w 0x12fc44649478b7e 0x131442d497b9122 0x6bc607498d8f6a 0x262c2288bfa934f) (w 0x174431d49b189de 0x2a0c39187850a4e 0x10c2b845d19276 0x27dc45c82349373))) (q (q (w 0x27de03d89f69173 0x15c250fc7250a4d 0x3c3804a4f9aca 0x34d2007c0130012) (w 0xd1c01b4a7781d2 0xbac10486b89507 0x2b1e58a82d68413 0xb5a4a3c3b5128d)) (q (w 0x1c4c3648b8f0aae 0x26dc58e4ac98e36 0x2bc61028b46936f 0x34ea57fc57b07a1) (w 0x1c466187311406 0xd5c1714b05913a 0xbd407c8140962b 0x1540d98252963b)))))) (q (q (q (q (q (w 0x1ab4389802c969b 0x2dae1d58c08805b 0x5025c7c04d0255 0x2ea60e78071117e) (w 0x2ee60db805b17f1 0x152a591c1b71645 0x5fa5fdc4c303a6 0x26741b94c1986ae)) (q (w 0x2c9606d8b24933b 0x2a02421c84305ad 0x274459649b7936e 0xdac36a86d712a6) (w 0xff607c83fc9503 0x20ea4a3c583128d 0x183c4e9483b85e2 0xd3e32f834e93a7))) (q (q (w 0x37232fc2fd174d 0x198412840dd85fa 0xe4e1c98a5084a3 0x1b8a06bc21f01ad) (w 0x87c65546e3871e 0x28ce1c88a3294a3 0x199a2b5c2ef0ad5 0xbac6ab466783b2)) (q (w 0x2a627980a8965b 0x1af21c7c38f0dc9 0x71451a43918722 0xc962c583248d7b) (w 0x2eba2d4c5950b51 0x2f2455e44838906 0x28d61908b4a8dcb 0x1cd217bc2f70d79)))) (q (q (q (w 0x18dc4b746bd8196 0x25be0748cd48e6b 0x122a4c0c5951301 0xeac1f04abd873a) (w 0x2e9e26286209697 0x2ebe17e82f30f71 0x4b25e4c5790061 0x4f2620c1b300ae)) (q (w 0x27d407c8cc31a62 0xcb442149f59016 0x12c1cd8cbc9887 0x16d62da8a329897) (w 0x2b0e1ab8b671585 0x2ca24dbc9b706d9 0x1ab2594c0550366 0x7042a34b678f7e))) (q (q (w 0x21b406987dc989b 0x1f94069887498c7 0xdd61ba888498df 0x24cc4a98acd0abd) (w 0x291a2afc6ad0d56 0x2c3453246ab81d2 0x2ad42fb4a479276 0x2ad6084873094cb)) (q (w 0x170410587a5008d 0x83c1ac4047848a 0x91607b8ce08417 0xd663e6807b11bd) (w 0x1e96428857d10f5 0xb4a4a4c949024d 0x2b3616280e518ea 0x20a224ec49d024d))))) (q (q (q (q (w 0x7ee0fd82d703fa 0x81a0fec9d11391 0x9c434386a7005e 0x2712017c30f062a) (w 0x177429742078516 0x16c2258bf8861f 0x17760f882e4862b 0x1a9e35482c305a5)) (q (w 0x1a9a414c41f1465 0x2c52353c6c90d6a 0x1144c949c98bba 0xcf2130c58904c2) (w 0x9ec126433d8476 0x254c2d9878e84f7 0xeac39185731276 0x28ce2768b410a5e))) (q (q (w 0xcb42d986c30ae5 0x291c301892d0c76 0x15ce4a9893b09da 0x3302361c3991325) (w 0x1b0c16d83570402 0x932523c1090206 0x34940fd4b0d84be 0x1b1e54186c6962b)) (q (w 0x1f7a4dbc337136d 0x83c2b94a839a66 0x107c3a44bf98c1e 0x183c24b878f090a) (w 0x125e0758b8e890b 0x1e3c24c82751259 0x89a242c60f090a 0x2cc436e8749999e)))) (q (q (q (w 0xa6409586970d32 0x237c2bd88d8925b 0x254c2424afd95fa 0x15fc49644859276) (w 0x1ad43a4492d80b6 0x124c29747498dbe 0x1d2437b872f15d2 0x112c0db8299125a)) (q (w 0x267237bc57f00b6 0x1e4a3a4c44b0532 0x32e2496c299053a 0x2aa4cec2f101e6) (w 0x1b045ec40ab8122 0x2e3e6a382e295d3 0xb425ecc2fb10dd 0x1a444e8893b1296))) (q (q (w 0x18a2638c1270d26 0x1766228829b0bb2 0x252627c81951291 0x5c2638c0e918e1) (w 0x304094417185d6 0xae615c823498eb 0x31ee222843d07d5 0x321e19a828b06e1)) (q (w 0x4e2153c2a70499 0x14c47b405d80ba 0x18ec13a85ba9943 0x126401a83908b77) (w 0x40c55a4391892a 0xc5e18b8cba956b 0x328e22b845f0011 0x32a607481950255)))))))) (q (q (q (q (q (q (q (w 0x2c8a655c29b19bd 0x144c29746f78dee 0x6e414b844d00b2 0x340c2ac82268a27) (w 0x2cc4225829914e6 0x1c1a2acc7570de6 0x1d4c54283cf151e 0xf3e22586ad0dde)) (q (w 0x29ce2bc839d17f9 0x162e1db858b0ae1 0x12b2591c3191521 0xb6c3284cb3897a) (w 0xb6e25a85050c42 0x32ee08080d10f91 0x23fc63b8ceb1155 0x1f241108909121a))) (q (q (w 0x32ec1e480d110c6 0x244444a88e910fa 0x242449488da9977 0x7dc11089a5121a) (w 0x182c4ee4ccf91fe 0x7dc2be839d104a 0x236c66dc8ff19ab 0xf244318ccf0972)) (q (w 0x333e48888950b32 0x2f5c39d89ed091d 0x8844848579073a 0x31dc4554bd791b6) (w 0x337e17982ef10c6 0x18845e586450951 0x328c486890919be 0x161c25c8c0b1836)))) (q (q (q (w 0x1ba447f8bd7076e 0x22546678107021e 0x23a465d887d1222 0x19c617a867097af) (w 0x2422651c59b0e05 0x307c4558ca30cc6 0x1e0449f88ff10fa 0x165c2cd85950c82)) (q (w 0x19d44868671065a 0xbd45c384bd0202 0x21f2338c895097a 0x19d63c0893f183e) (w 0x236a5c3c4290951 0x21f406883b718e6 0x165431687751352 0x12d4254890d0b36))) (q (q (w 0x2f5c33887c911fe 0x335446d4ca391d2 0x16642c4858710c6 0xbbc310887d01a2) (w 0x67419b8b229977 0x22ac65d88fe9647 0x166c2ca887d1646 0x19d43204b23921a)) (q (w 0x165433288ab066e 0x243459185970b36 0x141c40784b50f92 0x2f5c3388ca309c6) (w 0x2e6a33ac89511d2 0x34466d4b2385de 0x250c486486390c6 0x332c4074b9b8b2a))))) (q (q (q (q (w 0x1eaa651c4e309e6 0x1fb44558cbb821a 0x67c0d581b7101e 0x218c4208ca31736) (w 0x91a2ccc87d0b32 0x2b3c455824785de 0x13cc407810d121a 0x91a3f6cb9b10fa)) (q (w 0x6dc40788ab021a 0x236c2cc87ed033e 0x16660868b22848f 0x67c0db880f1156) (w 0x243427189428fdb 0x49a407c5950952 0xedc407486381a2 0x23d412384b90fda))) (q (q (w 0x2f5c33887c90cea 0x15b2123c89511d2 0x168c4a146718b0e 0x1fb61778c228ceb) (w 0x203e0d583211519 0x23a647d86611229 0x16ba383c57f0e0d 0x134c0094b9b880e)) (q (w 0x308e2c78c3e97af 0x175e2d1857b0bad 0x16fc25289a10781 0x26862b7857105ca) (w 0x252213cc27f04f1 0x12a24a4c60f01d2 0xece28184b30766 0x30fe59587b110b5)))) (q (q (q (w 0x123a640c5031901 0x1a6c067812d002e 0x5e392898b0e5e 0x328e0878107072d) (w 0x333e0c18bbf0d75 0x336e3ca807710e9 0x1d8266fc3990951 0x72c0f34ce18fda)) (q (w 0x27fc62087f90ed6 0x34443f86d70d26 0x1d8c17a876083cf 0x3384390831903ce) (w 0x1dcc1db87690e02 0x160457c85710e5a 0x215a0f3c4b50cc2 0x30e465948578096))) (q (q (w 0x33863318a129873 0x3382680c3190d39 0x267a686c2f503a2 0x25341c2499f8cae) (w 0x345e0d984349a27 0x330617985891981 0x1b0a68cc4b515c5 0x83c119883b00de)) (q (w 0x24da178c99d05e2 0x163c4f8483b88fa 0x348e5f7891893e3 0x21d442887a511d5) (w 0x181c55e48eb9556 0x7c42b84d2599aa 0x345241ac835076e 0xffa287c5150a1e)))))) (q (q (q (q (q (w 0x16345d343ff89aa 0x8be15b822e8a2b 0x1c0088a570ec1 0x195428a4a57801a) (w 0x211c63b883c9a67 0x88469cc84b1a6b 0x1da417e86fd0e42 0x44003800d14ae)) (q (w 0x20e40f38a4e94af 0x90c0f887f90d3a 0x1da418c8a57109e 0x3400380110e42) (w 0x1d8417a8a0a83cf 0x3ec00680070022 0x34d437e41e783ce 0x1c00885810b12))) (q (q (w 0x1c840f3881f001a 0x212c00680070022 0x17741fe836083cf 0x443b082f5006e) (w 0x924121800d000e 0xc641b540378442 0xbf42c489f68493 0xd860f8800d1ac6)) (q (w 0xdc1b08d390df9 0x1c843d981e70ed2 0xde00680070022 0x33620f3c4d707fd) (w 0x305a1b0c1f1001a 0x3040a143ff89c6 0x27de33185148d3b 0x2b3c40f4a0b85f6)))) (q (q (q (w 0x293e1b280371096 0x295e2258a73143d 0x8b266cc0d11a49 0x12c10d881b05f2) (w 0x1d4c2ef83d70512 0x29cc49485a30dde 0x209c22581f103de 0x212c1ce8579149e)) (q (w 0x3400380110ee6 0x15bc66286208437 0xdc17d85870ae2 0x8b612181f10f66) (w 0x1dca121c601118d 0x1c008884b0b46 0xa6412948c7801a 0x11f44014929836e))) (q (q (w 0x67c4a14a4f81a2 0x43442787f909e6 0x1b1c5a7884b118e 0x443b082ef0bba) (w 0x4740f8800d000e 0x212c5678768909f 0x1c42788c78e42 0x8b2427c011001a)) (q (w 0x20c442787b3098a 0x35aa10dc5cb0436 0x1d82116c66505f2 0xbbc008800d000e) (w 0x20e433284bf0e72 0x28241b0484f8436 0x33cc223890a9413 0xf4c1eb82690526))))) (q (q (q (q (w 0x50c0258b47044e 0x20ac23f8d250182 0x1cf435a81f71082 0x1ddc49987531532) (w 0x27b466c87b315a2 0x15e42d1879b0e76 0x27a43eb81d9073a 0x1da40fb879b15a2)) (q (w 0x19941ce8a090c2e 0x168c42787010af2 0x1dcc10d88391096 0x9a600680070022) (w 0x340f884911ac5 0x1d6425a8cac8527 0x86c41c86650526 0x440068007109e))) (q (q (w 0x1d8210dc2691036 0x44003821b05de 0x44463421b801a 0x86c01b800d000e) (w 0x462058544801b 0xdca10dc3191581 0x32fa134c29d0366 0x43456142938366)) (q (w 0x111e25a84a887af 0x12de25b80fb13f1 0x12b430bc1010ec1 0x206e28284468faf) (w 0x1d8a415c587001d 0x213e25e8841959e 0xe6425681011081 0x1da44278769001a)))) (q (q (q (w 0x1bf2420c72d0ec2 0x31442c487730a9a 0x254c52586410b66 0x112c29787230e4e) (w 0x213e66f84b90e02 0xe6432085b306ed 0xe643eb4377801a 0x341cc84ac8faf)) (q (w 0x19da30bc4bd0c2e 0x1722463c0c5019e 0xa0e2b8856d0506 0x85a109c2130ec1) (w 0xfd431b82830b12 0x84c2e5800d0732 0xa3402689008427 0x2a1411182c50586))) (q (q (w 0x336210bc1f71866 0xa3602d8b471462 0x1bf42c387010ed2 0x1d8c1028213041e) (w 0x18dc14187730c2e 0x172c006839907ea 0x2e6417782e08427 0xcb41f783fb1082)) (q (w 0x1d8400683f50426 0x13cc0cf884e8427 0x4343b187f90a42 0x341fa83fb0202) (w 0xb0e29282130c6e 0x1482162c0931299 0x149416184b11646 0x21045cc86370732))))))) (q (q (q (q (w 0x341f783fb07ea 0xf4466c882a8587 0x341f783f507f6 0x185e06885a30aee) (w 0x54380898b14a9 0xddc2b5822d0f02 0x1dcc3b186170dfa 0x12b431087690202)) (q (w 0x199425a872d09c6 0xbbc1618bb1088e 0xfd44208b990732 0x84c00683ef07f6) (w 0x64c49040158ec2 0xb8c1c284e301c2 0x19641a482ef0592 0x1d840688ac1061a))) (q (q (w 0x5439887690e5a 0xfec1fa88411732 0x20aa109c00d07de 0x18843b984e314ae) (w 0xbec25e872d19be 0x206c5d88213187a 0x21045cc83990cb2 0x341f783fb07ea)) (q (w 0x9b200ac0150e62 0xfec1fc872118ee 0x84e00683ef07ea 0x293a161c0d11005) (w 0x1d8c3b985a30af6 0xfd400a8bdf0426 0x1cb400683fb07de 0x12242d18afe8427)))) (q (q (q (w 0x11f4068872d0ee6 0x545ef84c50ec6 0x341fd83ef07ea 0x2bcc121870a86ef) (w 0xa6c2ef42438912 0x50c03b876b08a2 0x30f469e82fb03a2 0x90c06080d101a6)) (q (w 0x31dc3688b990ea6 0x1dcc2d1857b03ee 0x545ef847d0e5a 0xfbc1fa82131762) (w 0x3c1bb800d07f6 0x341f783f507f6 0xf9403c84768427 0x3437f437787c2))) (q (w 0x1cc4370876087f3 0x2b3c5798b990c46 0x168c262876301a2 0x84c37e800f07f2) (w 0x543968bdf08fa 0x341fa83ef07f6 0x7f3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1106912743459423043588),(4,119860593524869),(6,1335409),(7,981897982156275784),(8,77379554490087315038904480),(9,119860593524883),(10,968354193227153521),(11,194065949990917),(16,8560118009301034123397),(17,7969880750134456926341),(21,108312969494662),(22,1030001779834429645858621652999),(23,32038932580277570557501449),(24,92915846938711),(27,12886237208),(28,84929621543246900267909127),(32,113260906021007),(35,4888635183343413297380962224930985),(36,968366839288701063),(39,10330568534578782437383),(46,55616491349509745386070151),(47,1842008535035191302),(48,72846340893919642727358599),(49,279807093712908628154984661040),(53,8560068465856640852101),(56,65289410679057909577621637),(68,92915846799412),(82,13356032097),(84,12987079847173117173777),(85,62870046294216368882516103),(91,13356032126),(92,186918654631955),(95,968361341395042451),(107,15717068780756244143063044),(110,905316444572688534),(113,1261025489930362899),(118,436900846405025812),(119,35666780058348179897393172),(120,6752283041383941660822),(136,6715326496793754263686),(138,963870386419859607),(140,28790415380),(141,55616823417928518548504709),(144,3449113),(146,3579060207451256365073),(154,14093884498192089227295),(155,824246153117728892),(162,10478448724796764299284),(163,4612194980715517354025),(164,1753254225954763819422961832527388271059811970501207703556),(168,999920078253432979),(169,5192853989889966027088791220682898),(171,9445746397715199426713),(172,14056991008397483425854),(173,67103537305263849730130062),(175,62870636581021727692275848),(184,77380661164111953510400169),(187,7047381403118297317523),(188,8892235968219517862033),(189,67405731727066671241920652),(191,104465886863513),(193,14020966716623856967712),(242,38388006850641155605127193),(243,1013431426018992285),(244,77380624270589716464893976),(245,9445602261634255159357),(246,4381532850569854018338797873340548),(249,3025405655621411454996),(253,51177428023221085793878941840464576518),(254,126034501659974902867107860),(255,10773348927599370608644),(257,11544076420),(259,17614096554156082120668583234478899241),(260,70124818805116444597387433),(261,9408668240540165546146),(262,7010591510957722427527),(265,44130736737882997088755753),(267,3434717673673645988339221014867557638708862996),(269,68723839246356),(271,548888),(272,2089201),(276,1148519072331456665),(277,19647258394216945212899348),(278,123708548587689),(279,8892375584756775329955),(280,8302034750497363517593),(285,1806001728584532012),(288,1044941223133708312),(289,37782916828106975059673108),(290,716156463525953588),(291,876630),(292,11806479192865823432752),(293,1585336894333050960),(294,102266259734690),(296,1085491220154228896),(297,257506036793989633953746812936),(301,140750978621593),(302,11806479192864883712025),(304,963880283702370455),(308,11806425149670160539665),(309,945882908765622199109221318703),(310,119860593524836),(311,126045569787493270894034994),(316,9445602261634188107936),(317,860289795288826018),(318,1144046262788145329),(320,67102172214685994126139542),(321,1144046262318383302),(326,3726571094801937383449),(327,6752283043033209102486),(329,10330469437794794242065),(330,11601985134574935690565726045623189746478552875025),(335,633883637758609121719283343517),(336,14832672917),(339,8892168410377017901201),(341,77380144799410671112683673),(344,1085473625552068770),(348,72846340749786860317974664),(350,12987079847173117632585),(351,1013429226996031622),(353,32644834507270965202067481),(354,58337644395336281235792015),(355,19949416080169151068422148),(356,1153061707239137463),(365,77380661339772682090504343),(367,10330568530181138620436),(376,8560113501852780478617),(379,77378373745318368619258009),(387,2150158270771006118244577152696359),(388,7416352313389977116820),(389,855787295844065437),(391,279807698175895012607363776544),(394,279803768797938268057018507284),(395,11806208975238309601309),(401,37783101282021518969348113),(402,8006792252682398990505),(404,999917878961954969),(405,12685009052),(407,14610298723676822274079),(409,4381456087406237375484702779031676),(412,4686035998007800414261),(414,38085074311363110877102110),(421,869299742987010207),(423,140202833617055),(424,1148540514217672863),(425,16174727294),(426,4612235510914549817373),(427,860288145685758111),(428,8855198339041673674776),(430,68727664451613),(431,4612194980714644938793),(432,127557711757475),(435,2150158273491163044391430960373764),(436,160950945671151468505186172948),(439,309519165702284252952962269201),(442,139648446742549),(443,39881545947237950569739523907477078185),(444,633883637721715633571864240285),(454,70125667467947571225632921),(455,262473514794756239832910438404),(456,56826890406610085869815131187368788040),(457,3911083585281550499844),(458,111225787599526599590420497),(459,887298196832829572),(460,896305396087570564),(466,11953940561512800755716),(467,8560262140434175893637),(468,13691822212),(472,807226369961993509482862608425),(473,123709488226505),(480,963883583378350214),(484,12282306710),(487,69122147950622895157057390199055974441),(488,103064911087296948547690516),(490,76775644883496626086191157),(491,4503227301542266204636248473313425),(492,115154169283443240294711316),(497,235850747519005),(501,15053020595190753755202),(503,923326993851793540),(505,169880049852445),(506,932334193106534532),(508,65589612766918081335853109),(509,986377388634980484),(510,87421443301508),(511,118761684983879),(513,114861087508177387602452557),(514,4686035998005518393373),(516,140751985451177),(518,9445818464106941358256),(520,1148541613527990441),(521,563017029469569044),(525,13577312602189103489072),(526,963862685005815845),(528,4612194982366664081481),(529,945889557857643590370040889423),(531,77379812753510446111588504),(538,11806208974137992675345),(543,8560262138234951344264),(548,1585329197751574560),(553,2576168112700828905866535981408297),(560,208915598770267),(572,1080987069898621072),(573,14093884498193632993367),(575,186923755462729),(577,436899197472735252),(578,8376949636931509700628817631166468),(582,7969961814377993674887),(587,10330568516987066195975),(590,28412966809682178847457300),(592,563017029469511709),(599,110513268007047),(603,1013428126947205273),(605,70125630574459423940616337),(608,68009493773203469805756551),(613,186922480082973),(616,9445746396066468855963),(621,15034196124),(624,237503035449404),(627,122408425186410819356295234),(628,1585320401255530527),(637,1927609368179515493),(647,1148540514956050484),(649,257520848090801436303577874449),(650,1153054009248383129),(653,3726679203735734452297),(655,1445673074249859080),(678,12101519019901194674201),(679,1585320400047841297),(680,117661167444137),(684,8620303887436636415292257262182408),(687,6024190124721673658816294224904228),(688,99135754568056224505733137),(692,35666890738840112227147798),(697,1022608596899517753901556965463),(698,14093884498192760496190),(709,118210990252198),(716,118210453495967),(718,267426484283635819374929559620),(719,3579091724402780667936),(722,4612235519711112740884),(724,309519165997544756919495245870),(727,13429734148748914294828),(728,15906472108),(730,314470926228392185669124931588),(731,633883637574137173534135427133),(733,7748786679091591310113872567451711),(738,140754602959055),(739,9445561728137626910792),(740,1144046262788145326),(743,89464347903039054343880729),(744,849265254846080673927710646366),(745,436893148883689497),(747,111225787599531549271654441),(748,2292184664666116030800542027661329),(750,101167352012950),(760,871575377527897519046815129687),(761,15637282868),(774,1765472634030112814),(782,77380144799410672119316625),(787,1711436585125773371),(788,10330613552982870114321),(789,881451091441421184915596673085),(800,1720444884026638398),(801,1950081180787482629),(804,1927609368179515444),(805,633883637574105654933947916441),(809,89464679944432381115809817),(815,905320293467455641),(819,72846082535910472508784797),(821,1144031963700273247),(822,13422788677),(823,1751958533056086060),(824,15973556422),(825,1787965337157812228),(826,38388006967745193425223712),(827,1823994134176776196),(828,1842008532686258180),(829,13134568226422340083780),(830,4611978781543446609949),(831,4685909891720340357152),(832,1589839396126728244),(833,187475122028604),(834,10330613552982870097937),(835,1769972931565568044),(836,1950087779065298969),(837,3481873),(838,1589822351347335190),(839,1445688469291827220),(842,4381493223491685054086858595696774),(844,3514649),(845,3547417),(846,7969822190145161461781),(847,2576145827361938038853907807453232),(848,3547421),(849,3547423),(851,71946757446618506615026601004711870470),(852,6003873049170144345216839091027974),(853,314473646569808295661580574745),(855,999917877820309556),(856,140200551637044),(858,3547433),(859,14942340130748496445506),(860,8560118009301235474598),(861,1783483730447679532),(862,572004983512473625),(863,1819512527466643500),(864,1842030525603495980),(865,70124449807176877095305348),(866,716156463525953660),(867,7896075759443122610328),(868,3547445),(871,186922815430681),(872,15385147569556574478372),(879,3547457),(880,140200686051497),(881,30225949719762040749342724),(882,7748194942241508022840100198555692),(884,80273342496875),(888,3023177),(889,3481929),(890,132506252026009),(891,2292152471877090238220027570757657),(892,37783101282034713646039072),(893,14610298737421724516418),(894,756685010740740136),(896,900800198816596040),(897,1711436586065731685),(899,111225344864155832655675433),(900,24785488198921455625486344),(902,37782658474595356214894621),(904,963857191877664901),(906,104465954029620),(907,5192891141994123632034088530215056),(908,77378373727266028099174416),(910,109964048244800),(911,3837292106486395731976),(912,864771401797632064),(917,309519165702320285048851537928),(918,80273342496892),(921,309521886043808464727020372004),(922,77075810226458299862294551),(923,3449189),(924,140751985516728),(928,68009493773195773224362132),(931,104465954169001),(932,279803768797938281253037219872),(933,1080944183911415920),(934,905316444572688532),(936,1013428677844263110),(938,4169450589554852831249),(939,3481969),(940,963850593599782998),(943,99135754523020228232028167),(944,100065357119620),(945,684627416702812184),(946,972895730301067411),(947,1008886589873487968),(948,80273342496820),(949,657604719426961424),(950,68010231796101449700802584),(952,5755915627436295004182),(953,80273342496868),(958,3137877),(959,38387896309796549140422687),(966,725163654659670032),(967,115465033918161135642271766),(968,7084373967159050666048),(973,107598382910851808959569961),(978,92366023761972),(981,58337423065934243514523798),(984,900803498021822473),(990,1585329197751205905),(991,126034354072493372836585513),(997,12953526324),(1001,65288783422205408773832849),(1002,169883070341180),(1003,65289927088808932613865604),(1008,140200014766233),(1009,85766269542453),(1014,1085495068042207415),(1015,4612235516962333671497),(1019,1585329197751148561),(1026,531476438914875412),(1031,37783433305411991298613273),(1032,11363649245956354228265),(1036,3837377678728076271624),(1038,1535760461839237140),(1040,1711436585125814325),(1042,257522057164172478927826354196),(1044,4095501482570561929220),(1046,89467889907615574369050641),(1047,1153061707239055519),(1049,35666780058348179494715412),(1050,127556839039062),(1051,68723503685652),(1053,391830761445179412),(1055,10470203527),(1057,19647332235247981995261972),(1058,15238087035022408949847),(1060,7708197100478707265419444872511524),(1062,711654512695975969),(1067,7969822186296668594185),(1068,77077323039690005949947956),(1073,1261037034869563414),(1074,1387177408666705956),(1081,70125667467947571359719569),(1087,15385039461172331847705),(1093,1153045214027767977),(1099,132501352726552),(1103,7416419872882549883013),(1104,1144014365272825887),(1110,2150098845719447346883892655210500),(1115,85770296107069),(1116,70124818818631641123307656),(1117,6752265019837868179496),(1119,824242854582845492),(1121,130857454461097),(1122,279807093712985176152765308945),(1123,1823994134646661126),(1125,11400641839687277518884),(1127,12987016787980630630425),(1128,3579091733748159602717),(1129,633883637721715641268445642897),(1134,89464348029149190027550728),(1140,141295566585952),(1141,12101964924643285827609),(1147,15089828501747556081668),(1159,77378373722804219242872991),(1161,11806353092076257017881),(1165,2892073),(1166,2892057),(1167,3579091706258489769992),(1169,14093884498194169839678),(1170,1540295950055694358),(1171,229256563826765),(1172,2292169806059659504054935750869000),(1173,1148524020670759074),(1174,756683909819277361),(1175,9445746396616225054880),(1176,77077323026176458423279776),(1177,3416421),(1178,28412966809682178847457288),(1179,369312763308326932),(1180,1148536666665377990),(1181,3383639),(1182,2810185),(1183,3416445),(1184,3121505),(1185,4686036004055785652256),(1186,4462669916623847844076646281920645),(1187,132505044328614),(1188,38386604875545515579875348),(1189,1540282755446104086),(1190,869298643609600157),(1191,22817726484),(1192,999917878961758361),(1193,3383679),(1194,3137917),(1195,38388006990259340922232861),(1196,4686035992508564471839),(1197,1153061707440439455),(1198,7969822190145161576469),(1199,37783433377477285340905520),(1200,37783433377478385121165392),(1201,16174268540),(1202,141295566454848),(1203,68010047175512486482985096),(1204,119307280056392),(1205,119303454654488),(1206,633898145016036472503902929055),(1207,4353868498393568108569),(1208,12581210934708829569094),(1209,572025877656207380),(1210,141304357945408),(1211,141295700901952),(1212,563009332552572957),(1213,119309226213448),(1214,38387896309803697107091488),(1215,38387453493361538668937248),(1216,6896328784407565434853040624664582),(1217,140202632290463),(1218,1153040265353035945),(1219,13134550210373355118628),(1220,1148519072331456662),(1221,3416405),(1222,977373482948296728),(1223,1544788004810915872),(1224,633893309312739995191453434013),(1225,127556637876393),(1226,1044953324540321961),(1227,9371914354632258617416),(1228,3514721),(1229,14905541226988472623148),(1230,100616656593043),(1231,140202833535135),(1232,72846340898422691659702438),(1233,1878030185027371028),(1234,118761685852310),(1235,3579091733746548899857),(1236,3449173),(1237,123709487833238),(1238,77380144799411770892746909),(1239,118761684787223),(1240,103065095523204790260850705),(1241,101715093651496),(1242,9445818464106941382860),(1243,314465182133594508309072961556),(1244,127556637614215),(1245,132506252288184),(1246,1153040265353027753),(1247,119307279859764),(1248,11364045558875070693396),(1249,31435650338658765123092488),(1250,262470492037476332793191841836),(1251,968375087236718727),(1252,828762948294140054),(1253,229256563884092),(1254,1711436586065338413),(1255,1144046262788087982),(1256,3416373),(1257,1720444884026613847),(1258,3025572302003441532948),(1259,119307279974472),(1260,3984965149814424223817),(1261,940872212773717115897454755860),(1262,31435797993681095894532116),(1263,65288783377167763232702612),(1264,131403989049519),(1265,38388006850631808615448607),(1266,19647332235236435579551764),(1267,186921540542484),(1268,15643401961846073491485),(1269,436893148883714068),(1270,3514709),(1271,725163659089150004),(1272,8892199939422498881672),(1273,725165861937872960),(1274,4543794602070257120942235593736222),(1275,1085478024068399257),(1277,7416419872882348327024),(1278,77380661308242536426627225),(1279,11806488200064943775769),(1280,4612172442925298745376),(1281,1143998428126150782),(1282,77379554463061318557016224),(1283,77077212179048040338997390),(1285,132504641609881),(1286,633883637574137181230851162269),(1287,72845197092194933510815880),(1288,14093884498192089202719),(1289,633898145016018457555637633181),(1290,4612235516961058365469),(1291,1540300898059345990),(1292,4612172461617533386772),(1293,37783433323419794349195284),(1294,27985068100),(1295,228704928907344),(1296,15348200035464847687728),(1297,314474553411886585107184074812),(1298,107598124629397786098835497),(1299,12416393268),(1300,12415565848),(1301,1531271706961149972),(1302,3121473),(1303,4686035980413936566304),(1305,574454353335840346384149774358),(1306,229256563433501),(1307,65288783422205409042309253),(1308,77379554463065167451390111),(1309,103368729025237493637333062),(1310,11843278096073809510408),(1311,9445818464106941120684),(1312,1387154318989631508),(1313,711652310518341665),(1314,3449175),(1315,574461911188572574482120761480),(1316,68723033915421),(1317,3449161),(1318,31435650401713008532815880),(1320,15717068780757343856017412),(1321,15385147566807795408932),(1322,1531279403542355993),(1323,4612194980717128302665),(1324,229256563998780),(1325,194072191909948),(1326,4612235510913610252320),(1327,77378373745326614956466321),(1328,1715907196317302832),(1329,1153061708312879287),(1330,871587167801756670391388741664),(1331,1013429776952729733),(1332,77380144799408473029337248),(1333,77379554463061318959366301),(1334,70124486732194071404748933),(1335,38388006990268139364401184),(1336,38387896309796550079922208),(1337,1878069771674361929),(1338,1878060425221546052),(1339,58337386136381010359820311),(1340,1585320400987365407),(1341,77379554476576516559077533),(1342,10330568530181138620424),(1343,14020088513050473963580),(1344,314465182133603519358027825172),(1345,8301899612812734611484),(1346,89464348029142593159110694),(1347,89464348029142593159110664),(1348,4686035998007800414273),(1349,1585329197751541792),(1350,4612235510914549776416),(1351,7449665575),(1352,37783433354935644885319712),(1353,9445881511750328058039),(1354,18858262548),(1355,14020088513050473668653),(1357,2695465),(1358,279803768023161519357078847496),(1359,99135643779503741924089881),(1360,77378373727307818400473245),(1361,38388006967745191814332452),(1362,12987016787982039646225),(1363,118210856140872),(1364,1144031963700494431),(1365,13422338100),(1366,186923755389001),(1367,1896125401064423476),(1368,10470227989),(1369,84122774044796),(1370,9371770235597569949822),(1371,3121493),(1372,8597155634078012596377),(1373,169882935590932),(1374,1531279404146696212),(1375,15348200031614946320454),(1376,68723503702036),(1378,139651399532613),(1379,1265544484197007380),(1380,12654939368054990479380),(1381,846806604210942188389648711719),(1382,26296092093637178211598355),(1383,68723839246361),(1384,3481957),(1385,22817431572),(1386,13423263813),(1387,186923755429961),(1388,14905446628855839596585),(1389,119996218070693340481052697),(1390,13171538255968993574941),(1391,648571678091714612),(1392,4169450606599229415441),(1393,1085491219751436457),(1394,111225861386506744799698991),(1395,7969822190145161576581),(1396,33854018603818425759678508),(1397,140753663361208),(1398,10921224649951651635236),(1399,864783495820804121),(1400,89466672318906876014436360),(1401,563017030879035412),(1402,68727463575572),(1403,226507784814612),(1404,132506252411064),(1405,940942028867007175288410374204),(1406,131954817966121),(1408,176480005750844),(1409,229256563556412),(1410,628938829367652237558332727422),(1411,34156139369260888378179616),(1412,633898145016036472505312231584),(1413,141295700902000),(1414,851282595832701090),(1415,8321703957),(1416,122060287959063),(1417,27985068052),(1418,67132261031769992436841700808414363654),(1419,11806353092076256960529),(1420,89464680070542517336350758),(1421,104465954169007),(1422,7969817686545936883848),(1423,7379454324941129851014),(1424,1387137825643986969),(1425,106115154305174),(1426,66497856775238581711151237),(1427,8321835045),(1428,19647332181198187853430801),(1429,756683907134595081),(1430,77378373722800370482413725),(1431,2793753),(1432,3481897),(1433,1337586683192983560),(1434,20737310740),(1435,22818627666),(1436,306262368525123592),(1437,117660160016448),(1438,819741999438700567),(1439,262463237744553761983627837444),(1440,29319919505397767626555414),(1441,1445673074249875464),(1442,141299996352662),(1444,208915598377011),(1445,8560262142083443753031),(1446,257511174986999933356833144849),(1448,105564323971112),(1449,14497161351),(1450,176478126473248),(1451,99136086640974748669059080),(1452,1153061705091522735),(1453,100615985504319),(1454,38388006967749042185568304),(1455,99135754491495030840434705),(1456,9445602263833815285823),(1457,9445602261634725044384),(1458,101167351906439),(1459,89766579484054497595400233),(1460,14093884496542821785631),(1461,1044935180383469639),(1462,1148541614534877334),(1463,1080943079768596521),(1464,4686035992508765560861),(1465,314474552120375782775898505247),(1466,436886549196644360),(1467,38388006850641155605127190),(1468,208915733127228),(1469,8855121781692070961176),(1470,1080943083728019497),(1471,6494006103054195196039),(1472,1080943082117406761),(1473,1080969466973855761),(1474,132506252148889),(1475,999917878962168015),(1476,9445881511752274477271),(1477,34156139369260888176853024),(1478,118210788769887),(1479,7121271975400181088406),(1480,869296994543485073),(1481,123314603042287727034376258),(1482,11806425149670160670752),(1483,118209782292633),(1485,13429734148748914237484),(1486,968380035106267295),(1487,2150175607069896720337864199553028),(1488,106115690905630),(1489,4685909895567288565780),(1490,8560262141533687447684),(1491,1153049061446058137),(1492,4381498181901893452196299326685236),(1493,70125040170548928336429153),(1494,62871559003799854209179781),(1495,12416524312),(1497,10330505466592283009046),(1498,122060287959241),(1499,76774722469722402436710526),(1500,240188780329932567419241570324),(1501,14020097521898996146236),(1502,25502392427),(1503,208915598417979),(1504,968374535333118076),(1505,257506036793998641153001570312),(1506,1261030437799796741),(1507,9445881516150992011440),(1508,6235508461952616292425),(1509,130857454723273),(1510,1148522920621867038),(1511,11806479192865621934111),(1512,869294795519819792),(1513,9371815281487770419216),(1514,11806208967541325561887),(1515,8191345273908451557523),(1516,101715093749812),(1517,999917878961954963),(1518,132506721902767),(1519,981902380337037398),(1520,257520848090832965900827885576),(1521,972895730502393991),(1522,13134550210374361751588),(1523,1148550409084084386),(1524,14056905430107817787460),(1525,8892303539258976182408),(1526,140754603090142),(1527,17114734814),(1528,309521885896220983196318539817),(1529,4686035998008270094368),(1530,4686035998005988163615),(1531,1265564827913945120),(1532,124830150988712312585330775),(1533,9445746396615687774361),(1534,15385147569556574478404),(1535,15385071003414905503812),(1536,77380144655277889709932689),(1537,1080983771162443888),(1538,1010265461698437987236273733664),(1539,70125667467947571359654023),(1540,1044943977416294534),(1541,8560262142083443769477),(1542,8560262142083645120710),(1543,436900846404632596),(1544,15237582629114894729278),(1545,235851754487840),(1546,14093884498194169970782),(1547,122060287959111),(1548,824253300681728153),(1549,1148538315999994054),(1550,17114710248),(1551,14020088513050138124341),(1552,122608969900183),(1553,1148550410627645609),(1554,1085486270942552248),(1555,77379554463060768935116959),(1556,37782916828106974120345620),(1557,235850747641876),(1558,123709487833241),(1559,35666890770368059538669590),(1560,210565000568892),(1561,11363649242107862130708),(1562,57430433512784046031290513),(1563,9445881502404479221943),(1564,7932928714642126192737),(1565,972895730301067417),(1567,7379454317793766481929),(1568,10330505479785952739345),(1569,57728606233573243255816212),(1570,7969822190145161560199),(1571,140754602672223),(1572,140203907358903),(1573,72846340934460285911605257),(1574,77379554490089513994674333),(1575,3579060207452061868061),(1576,15973810273),(1577,1540340482491293783),(1578,140754602672303),(1579,55616491367525793297211525),(1580,14093884498192559169598),(1581,6752265023136403062824),(1582,1148524020201087151),(1583,77380661272213188645421239),(1584,77378373727300121617735825),(1585,12215091221),(1586,1044953325010231492),(1587,572008835561209876),(1588,477902286077402023408285507729),(1589,77380144848956865694474416),(1590,140752589496504),(1591,109961632350229),(1592,232759023736076107085248667668),(1593,186923755315220),(1594,1261089810957910024),(1595,4612194980714980483113),(1596,1013431976714576025),(1597,123314344747334449559576642),(1598,8560262145931734450312),(1599,1013429776953188487),(1600,77379554463065167384281233),(1601,68725315641373),(1602,70125593644933131707662489),(1603,11806488200064071442464),(1604,14899929289),(1605,7969862720892540469396),(1606,1585320401457127455),(1607,1585320401456848921),(1608,11806208975237504303121),(1609,127558449897625),(1610,1711437685778194461),(1611,77380661308242536426627217),(1612,122060287959175),(1613,118210990358696),(1614,127558450077831),(1615,77379554490089514531528857),(1616,123615875086324775648419849),(1617,7932987261437885997188),(1618,194070580969545),(1619,193524851810398),(1620,10330568511489306730504),(1621,89464680084040120937947153),(1623,1153040265353109657),(1624,119687567288493311217205314),(1625,118210788794518),(1626,56825417187140972093513861),(1627,1585320400987086873),(1628,101167352062102),(1629,64986884071750421441667229),(1630,72846340934460285912645768),(1632,100616656683144),(1633,65289410679070554162667655),(1635,7969822190145161552008),(1636,140203706032318),(1637,999917328065290399),(1638,534855083523314630902685024391),(1639,980563370873363782897716543520),(1640,9445602264933595545649),(1641,10330568516986596392967),(1642,3726683695788543254548),(1643,14020088513049668362285),(1644,12544240873820591038489),(1645,689126064366452752),(1646,8302030241949530955840),(1647,67103352950414751847989380),(1648,72844901903756807286030493),(1649,57430876234641815261855886),(1650,6789226060328752021534),(1651,93091014645392451370721300),(1652,1148524020201087126),(1653,1148524020133732502),(1654,127556637876359),(1655,869295895434592406),(1656,1860051524471373874),(1658,123315119627687931564097602),(1659,65289115526649130328965268),(1660,689133765914558588),(1661,5608458752491461615640),(1662,869283249036984348),(1663,8302030241950336262196),(1664,4686035998006323879967),(1665,111225344855152482161532969),(1666,119860593524918),(1667,68009493773190275196436625),(1668,119860593524860),(1669,1013429776953188476),(1670,8892199938872273248409),(1671,229254953058377),(1672,869283245211238428),(1673,633883637795502612615481524381),(1674,119860593524788),(1675,11806208974137992618001),(1676,1085491219684327593),(1677,1013431426018943123),(1678,12215058453),(1679,86871619387413),(1680,14020912673427993042980),(1681,132506050347132),(1683,123155503644693),(1684,131951596797973),(1685,10201366549),(1686,107599010140684363212816420),(1687,53199193144132843315757192),(1688,8264848494286016135264),(1689,1148550409621012633),(1691,1013398437112578076),(1696,68009493773195773157253270),(1698,1013398437112283152),(1699,869299743725289634),(1700,129661980063564547953467413),(1702,1842008533156143110),(1708,8301863581822666064020),(1709,68010047175525681025196180),(1711,8456634420),(1712,186922480246836),(1718,6789226070774112485406),(1719,824242854582845564),(1720,17113677876),(1723,3025396646222932115473),(1725,16174268468),(1726,123708011520153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6413481b30a3d 0x1d8c3b5872101a2 0x12c03d8079045a 0xfe42c983e506ee) (w 0x172c10986fd0e5a 0xfec0078399072e 0x1da400683ef07ea 0x112c5398abe801f)) (q (w 0x158c1668afa8427 0x262c499893f157a 0xc437e4269873a 0x1cb40a38772859b) (w 0x311a1bbc00f0ed2 0xddc16643f9865a 0x2f7c37487730af2 0xfec1f783f5002a))) (q (q (w 0x326200ac00f001a 0x6844f142cd89fa 0xfbe0ce89e286ef 0xfd62fc86030935) (w 0xfee301860113b1 0x3f43ac44478c5a 0x2400a451f81e6 0x117463f80131806)) (q (w 0x1514497854b09fe 0x31c2009c4bf0cae 0x28b45ca445d81a2 0xc740d485638c6a) (w 0x161c1da8c0c8ad7 0x2aec41b82d48c2f 0x24fc5a488108dd3 0x6e421a46ff93a2)))) (q (q (q (w 0x274449f8d20886b 0xa5c0d083728e63 0x30c0fb8acc8ed7 0x24cc4c384868ff3) (w 0x2ccc11348039316 0x20ae151894c9037 0x10d62268b550869 0xad41c4825f0695)) (q (w 0x12a212fc1c914be 0x2eda420c56d086e 0x26e4604484f820e 0x1d461de87509203) (w 0x2b6056817d0165 0x2f605d80bd02c5 0x5f6064832105ad 0x126424d841b0761))) (q (q (w 0xc740d683728763 0xbb61768ccc8837 0x18aa485c4fd0955 0x34c540462b8c02) (w 0x3242490c7f30fc6 0x196c5e341a18342 0x12d432b8b888cb7 0x22dc2b149878a0a)) (q (w 0x276616d8b6c9373 0x261e32b84b5130e 0xa2e197828b1225 0x2f3c0c18adb0d76) (w 0x1c9436f869b127e 0x146429587fd0e5e 0x6dc43e887109c6 0x271456c8bd493f3))))) (q (q (q (q (w 0x13a4222843d0d6e 0x1cbc5df81830a62 0x1a6434d893f0dba 0x27342d74a098d26) (w 0x1bec23f86250c5a 0x1d0c222844b087a 0xdc237dc93f1316 0x1b7c0c1832f865e)) (q (w 0x2b6437d85310e5e 0x31ea37dc93f177e 0x1bec392853109d2 0x2ecc07386770cf2) (w 0x282456d80e3178a 0xa2c66740e3836e 0x1a6c49f89cd15b6 0x1cbc39285f90dbe))) (q (q (w 0x32dc074847d0ad2 0x38c43a84b910ee 0xa2e0db887d10e2 0x9d419a85d71abd) (w 0x1b7c3ab86bb06e2 0x167c39787290636 0x6dc65886e30a56 0x21f44638ad9090e)) (q (w 0x314339893f177e 0x21c44c5847d0912 0x13a4493887a89d3 0x2f141e18877092e) (w 0x1cbc34d84b9036e 0xdc413a833c89d3 0x2fbc44082990e0e 0x6dc43e863713f2)))) (q (q (q (w 0x2a742d7433d90ea 0x19cc39f8033006a 0x321c3168ccf0cde 0x21c419e88850c46) (w 0x6dc0c18bbf10fa 0xe4a019c87500b6 0x15341e9843d006a 0xcc1ce857d155a)) (q (w 0x131c02d8bb30172 0x1d5c14584e910ea 0x5c36f869b1496 0x21f439787270e52) (w 0x262c0db8525023a 0x139c35f4017927e 0x3d42564033990e 0xfb41fb84dc8173))) (q (q (w 0xcf62768bf28517 0x6e40db8cdb0f6d 0xfb421686168727 0x345226ec6710506) (w 0x13a6266842b0816 0x153614c81b7061d 0x14bc2d7c91d1765 0xcb40bf87fc8cdf)) (q (w 0x188c31f813510da 0x206443b46718c1e 0x1bee5138b848dc7 0x356c06085a510f5) (w 0x188c23e84c310da 0x161c43a45a59106 0x27f42d288848e0f 0x21dc26186fb1102)))))) (q (q (q (q (q (w 0x168c3f745a5985a 0x188c2c3887510f6 0x188423e86fb1102 0x30b443b88830986) (w 0x135445b80628e7f 0xcb44378d150532 0x19344ad834f085a 0x151443d840b0b46)) (q (w 0x10ec39f88850a1a 0x22442888830b4a 0x1bec44081c710fa 0x21dc26186210aee) (w 0x272c3a94063985a 0x18e51380628b4b 0x1cfe232845b1a29 0x1d0e1f884d71289))) (q (q (w 0x185449784d11a29 0x59c00e808b0286 0x36c0e984c302d6 0x21dc56b8874803b) (w 0x10ec3a889a90c2e 0x18b45ae8d150eea 0x22dc00e84d709aa 0x188c2d184c3061a)) (q (w 0x21ec2bd82991106 0x21dc09a87fc803b 0x1dbc08080f912a6 0x168c00e862f10da) (w 0x76441862310f6 0x21b20b3c87d0111 0x59c43b816b8202 0x324c437801d10a2)))) (q (q (q (w 0x18be5148620803b 0x7448ec8850cae 0x2e1200ec4c3023a 0x47400e88811452) (w 0x21dc14e8b72803b 0x12ac3ca87fd116e 0x14e40ee81c703a6 0x289c3108ae70326)) (q (w 0x220c649886f0986 0x247437d8881003a 0x26200ec4c3023a 0x1d0c67f4287850e) (w 0x7237dc00501b6 0x9405946198c32 0x774034846f0286 0x1bd442882970f2a))) (q (q (w 0x214248ec2890986 0x256e14c89458b12 0x247600e891d1102 0x36c45b8aab1851) (w 0x1bea4e5c87b0182 0x195c3ed80630b8a 0x2d7436f88850836 0x1e541ca844f0eba)) (q (w 0x2474261814300d2 0x168c4e588750c32 0x742bb888310f6 0x22dc2d283948df7) (w 0x1bec0ee81d30f2a 0x21d4441887b0b46 0x1bee580841a8b4b 0x24764428337145d))))) (q (q (q (q (w 0x18642d28b851101 0x272e30c8b848b4b 0x11f41fdc3fb0fdd 0x742bb887713fb) (w 0x5ac441887b0b46 0x27bc57389cb1102 0x149443a86190b4a 0x26e44f745a58986)) (q (w 0x161c2d246198326 0x74c30c45a5803a 0x161c00e46198a4a 0x282630387ee9397) (w 0x1c0c3ba87370ab6 0x21d400e85770c46 0x21ec2d189cb1556 0x16440c4a319106))) (q (q (w 0x10ec53388770f2a 0x15142a584ff0a0a 0x186451888850cae 0x169400e85770986) (w 0x21ec2d189cb10ea 0x17cc00e89451106 0x1b7c0d0401d803a 0x17ce38b864e8b4b)) (q (w 0x1c1c30cc5a313f9 0x21ec2bb85811102 0x130c08e862f10ee 0x221428288830cae) (w 0x1dd42c38aae8e0f 0x188c2c088810e06 0x21ec38bc47d1106 0x130c299862f0e0e)))) (q (q (q (w 0x2ae4436462f823a 0x21dc51389458c42 0x14ce26185330c5e 0x28ba317c4c31571) (w 0x21bc19b88b7032e 0x141c3fe862f1926 0x21b43838a270fb6 0x22dc61886708c5f)) (q (w 0x138c3838c9310de 0x21dc38b862f10ee 0x18be43d87070c5e 0x1e5427e80590dc5) (w 0x118c23787a51a2a 0x152c49788750876 0x1bd433082ab10a2 0x74c299887b0986))) (q (q (w 0x12344a788768557 0x50406080d90ed2 0x21b451488bf1ab2 0x220438187751352) (w 0x47431781d30556 0x188c43d801d0986 0xa5c1bb42ab8e0e 0xaae15588828a67)) (q (w 0x220c2d188b70df5 0x74c3ca87db053a 0x31e42a2886f03ba 0x2204155887b0986) (w 0x22dc14e86fa8c5f 0x7740e987950fb6 0x21ec2d1852513de 0x156c2c38aaa8dc7))))))) (q (q (q (q (q (q (w 0x257c3a986011266 0x21ec2d1829d0bbe 0x1bee21d85771102 0x1934216858708e9) (w 0x214223ac4c30c42 0x22145ae8d7d0536 0x1e5437d886f08ea 0x18842bb887b0b46)) (q (w 0x55c205843b0986 0x18bc15588810dc6 0xd8c55c887688eb 0xcb419583051422) (w 0x1dbc1c4838b12a6 0x188c5ae87030512 0x1ff443d85a30c6e 0x130c310857700c6))) (q (q (w 0x220c37181570876 0x159435740638556 0x15dc43d864d0c32 0x11ac43a84c30c42) (w 0x2204371815708ea 0x256c437432b8556 0xcac4428b5d00c6 0x10ec23a873f09aa)) (q (w 0x18842bb86e302ae 0x168c31782ab0986 0x18e440887b1106 0x18a195c42d0c99) (w 0x1da2031c11d1452 0x2e14031436381ea 0xd8a031c11d1452 0x21b207fc4ab01fe)))) (q (q (q (w 0x1fba1b1c01d117e 0x21dc31185a308fa 0x195c442888301fe 0xaac03186611102) (w 0x11d6261887b003a 0x106a30cc0d91ab1 0x350436f8795125a 0x29fc3fe877b1a0e)) (q (w 0x18643ed88b716e2 0x161c26e83bb0ed2 0x188c1b1847510ea 0x21bc44180ff10ee) (w 0x220432b88850cca 0x7415580630cc2 0x18c30a84c310f6 0x1d4c3008bfe803b))) (q (q (w 0x18e2d185d512c2 0x93207fc05b16e9 0x182c55642ab850a 0x11d60ea879486c7) (w 0x12ac085810519bd 0x3ec08682fe8217 0x18be0ea8c008c03 0x1abe22c84631a29)) (q (w 0x1cfa371c1cb1471 0x1bee2a2854b09fa 0x135464084d71a29 0x295237dc1d70df6) (w 0x22dc55889db156e 0xc8c3ca86fb0fb6 0x220c43d85a31556 0x21bc1e1801d0f6e))))) (q (q (q (q (w 0x26b467f85448e0f 0x22fe28381c114d2 0xf4a497c50517d9 0x484555812b135e) (w 0xf0c1b886d91496 0x1bec3ca80570366 0x1ff419b801d0f6e 0xbcc4364057917e)) (q (w 0x15c14b8851117f 0x24bc44286fb0f2a 0x15e43787071102 0x15142a584fd0d5d) (w 0x1abc371879492b7 0x974428890b052e 0x1b7c3fe82f3021a 0x28bc3bd833710da))) (q (q (w 0x1f6c45b81a916f2 0x2204497888500ae 0x1edc441886f0e0e 0x9763e58057803a) (w 0x113c2a481e10f29 0x216449841e18876 0x76440c843b03c2 0x1ff407487090fb6)) (q (w 0x22042bc85c5069e 0x195c43d839d0442 0x11f400e87b700b6 0x29f453a86928dc7) (w 0x15e42d18c970ffa 0xc8c3ca805b073a 0x23ac3788d028e0f 0x1b8c43787070876)))) (q (q (q (w 0x15e41e188830b46 0x195c43d82211102 0x1b8e10c801d0f6e 0x1b8c43b898710d9) (w 0x21dc17c80568dc7 0x21442c480890c42 0x21ec43e85790dc6 0x15e32b82211102)) (q (w 0x12ce25985051769 0x161c25f85cb09b9 0x1372282c875076e 0x28242ce46e3876e) (w 0x220c43d83c31556 0x21ec2d18579182e 0x199431b850503c2 0x78625a88830c46))) (q (q (w 0x1f6c55881951671 0x2aac3aa87950df6 0x21443db805b0786 0x141443d85a30812) (w 0x220c332801d0c6e 0x65628387fd096a 0x167625a805710e9 0x167411689871935)) (q (w 0x17d413182aa8b3b 0x21da155c3050bee 0x21f425a86f18112 0x1c262bc887a8e0f) (w 0x18f44d485fd090d 0x2c0c31887810eea 0xe2c1c4830d065a 0x1c9453248598c46)))))) (q (q (q (q (q (w 0x121c3f7898b0b42 0x174a497c39d0c46 0x1ff43db81c915be 0x25f443b84f3097a) (w 0x64c49785fd08fa 0x31441ce85b310b2 0x188415b862310f6 0x174e44186630b1e)) (q (w 0x18a497c2b514d9 0x138c52b49318b66 0x25f6441864d10f6 0x14ac4d7c5fd1949) (w 0x160462849cb94de 0x220c52b887a93df 0x13140b589a493fb 0x1a042964a0990ea))) (q (q (w 0x64c0ed879508a2 0x269a513c8830c46 0x3c06c87db08fa 0x4f466d80650182) (w 0x3e43a814115ce 0x19644186230d01 0x1ff43ed80710489 0x114429681a3035e)) (q (w 0x3042768c668d03 0x1943408cdb0286 0x13b4513800f01c2 0x282c4408a0910ee) (w 0x303a007c875098a 0x12e439c468188fa 0x28261a4886c934f 0x1f6c55881ab0d01)))) (q (q (q (w 0x1cd44364a278f6e 0x19641a68c549463 0x21e42ec8794869b 0x168c2bd81d903aa) (w 0x22041c288510b66 0x8841a486e114c6 0x21ec32c888310da 0x28c440f834d129a)) (q (w 0x176643b87b706ca 0x17640e88a090709 0x196440f834d129a 0x176652d8526869b) (w 0x6d4314845117ed 0xd363e5834c949f 0x143a52dc57b10f5 0x2fbc5f38581081a))) (q (q (w 0x103632c881f0b7a 0x12f44a2450f869a 0x19641b28bd9069a 0x176c2d1887a928b) (w 0x16cc3274a639106 0x1fdc394875714c6 0xe140ea879508a2 0x220432c881f129a)) (q (w 0x25143db82890a1e 0x2d641a6859d10f2 0x304c3ad464f8cb2 0x298c2eb887a94c7) (w 0x138c28c87fd033e 0x214466485b30ca2 0x220432c864f05f2 0xd342ce88790a1e))))) (q (q (q (q (w 0xa244a287b71106 0x31744a6434d9412 0x21b43e583490706 0xd361a68659103e) (w 0x2a2a287c4b91309 0x25f228cca730e4a 0x112c38480630b66 0x2aac43a887b1106)) (q (w 0x103444040638a1e 0x167443c865900c6 0x21ec555893080c7 0x112c44183c312fa) (w 0x1c26440857f0c9f 0x167443c8659081a 0x21d2031c06310a2 0x1f2c32c8063134e))) (q (q (w 0x1ff428682c880c7 0x196402d8ca910da 0x18c43b834d0fb6 0x10343838850881b) (w 0x1b3c263870f0d36 0x21dc1a687db023a 0x1c22206c87500c6 0x21e40b388510442)) (q (w 0x21d420687b7003a 0x103603188770cb2 0x3a443687cb19c9 0x2ac40d5883b01c2) (w 0x12fc26288790f6e 0xd343ed8637081a 0x7ca206c06310ee 0xd3c3fe847d1562)))) (q (q (q (w 0x18c43b834d0fb6 0x1f2c518801d0f6e 0xd9443c801d0f6e 0x21d2031c06310ee) (w 0x18842bb85870c9e 0x220403187cb0cb2 0x2a7a031c40d0442 0xeac1db88751556)) (q (w 0x198c57541f390f6 0x1ff408684aa869b 0x21ea1a7c4e309e6 0x1ff4206c19f0cea) (w 0x220c080810d0f6e 0x1eda286c063110a 0x2214441800f081a 0x22141a789fd00c6))) (q (q (w 0x10363e5886d00c6 0x14342068b230ff9 0x21b40318885069e 0x1036591886c869f) (w 0x21d430880a509b9 0x1c543b889fd18c2 0x3e43db8a4f0f2a 0x1ff41a3840d01c2)) (q (w 0x172c43687cb103e 0xd3c43b860f09da 0x1eda206c063110a 0x27f423e800f12de) (w 0x18c442860f09da 0xd3c43b840d001f 0xd34440434f8f96 0x1ae21a7c7cb069e)))))))) (q (q (q (q (q (q (q (w 0xed44e7827d047a 0x21d462884dd014a 0x18c2bb887b0af2 0x172c1a788510f96) (w 0x112c3718874881b 0x16cc044896110ee 0x188c43e858918a2 0x21ec2d185cb110a)) (q (w 0xd3c42880631106 0x163c310440d881a 0x214420688810cc6 0x1ff21a7c7cb069e) (w 0x11f4513896f1542 0x1edc43b84ed0c1e 0x207c43a89bf0972 0x10361a78063110a))) (q (q (w 0x1ff40c984f31395 0x1f6c2d98aa110b2 0x21ec55585d313de 0x220c0318885103e) (w 0xbe415b840d0786 0x170451f450d8cc6 0x25322cec94d064e 0x1ff2152c96d054a)) (q (w 0x13b427988770b32 0x174e4368063110a 0x1f6c226847519c1 0x207c02d80ff149a) (w 0x2aac28687a510a2 0x174c1e187cb10da 0x1c1442289ee81ff 0x12f443b847d155a)))) (q (q (q (w 0x220c43d80ff0f6e 0x3fe1a78063110a 0x198c40f82a50819 0x11f44b787fd037e) (w 0x26fc51387b70c1e 0x21d425c887709da 0x18c442834f01fe 0x27b432440ff8f96)) (q (w 0x2fa2206c8830c46 0x2ab438184758c0e 0x21ec55585a30af2 0x143620686230786) (w 0x3fc44085d39106 0x1e12308c063110a 0x316420684891a92 0x1edc43b84ed08fa))) (q (q (w 0x220c43a89bf0972 0xd3c03188850ba6 0x2e42206c0ff1102 0x2eb41be85d38616) (w 0xb8c08481030ed2 0x6fc206832d10da 0x1e5463085270876 0x289c3db80650fee)) (q (w 0x18c44284ed137e 0x12e443b800f0ffa 0x3fc440861110ea 0x3e1a7881f0f96) (w 0x12fc2c387cb0c41 0x19600788790cca 0x254c2f685b31829 0x1c142d0843b1102))))) (q (q (q (q (w 0x1fbc38b88190842 0x16c43d87a5155a 0x21d4436855110a2 0x1994441862300ca) (w 0x18c442860f0922 0x3c43c801d0f6e 0x20ac469406588fa 0x16fc68a40ff941a)) (q (w 0x21d43d2825c869f 0x16041a687ed1936 0x21e433284b50812 0x6540f0440d801e) (w 0x3c43c840d1102 0x1fba0cac063110a 0x65443b847d0c46 0x22140f0c87b0b46))) (q (q (w 0x31b443a888300c6 0x103600788790cca 0x221444081e11105 0xa6c5ae41e180c6) (w 0x10ec23585a30f2a 0x21d425f854910f6 0xbe44288a5b03c2 0x19944418881081a)) (q (w 0x13e43fe81cd09c6 0x22140ca887700ca 0x786007887900c6 0x26b426a834f1369) (w 0xf4c24981291562 0x1c2c2a3869b0de6 0x2064556843b0e1e 0x21ec2be847d09c6)))) (q (q (q (w 0x21d400e87b700b6 0x1ff40e682511556 0x21dc03284e309f2 0x19940f08581032a) (w 0x3c43c8063110a 0xadc487886c869f 0x1ff40e6834f10a2 0x65443b806509f2)) (q (w 0x18c442866503c2 0x253a007c00f10f2 0x10e41434063965e 0xe04162818c80cb) (w 0x78601a8a50832b 0x121c24a89250036 0x1c8c4c5893b0912 0x11f427685270e4a))) (q (q (w 0x2d0427787fc850f 0x15e42d1895e858b 0x1e5443a829d10f6 0x1abc39f84551102) (w 0x188c205843b1a2a 0xa76441800f10de 0x135445b8ab10825 0x21bc311801d053a)) (q (w 0x49a14ec883001e 0x6a4318877b0d36 0x1f6c45b8ab101c2 0x743db84d50956) (w 0x34521a7c8830c46 0xa7443b834f170e 0x3c437840b09d2 0xdbc3ca429d8a76)))))) (q (q (q (q (q (w 0x944235888110f6 0xcb444188b70a7e 0x13a414e88850ca2 0x13543ed81a90a7a) (w 0x743db800f10de 0x15e42d189da869f 0x88443d8aab1102 0x27b43bc834f10ea)) (q (w 0x22dc558847d0912 0x3c437888309aa 0x21e414e8885003a 0x3a435887fc881b) (w 0x10341958d148827 0x221429e840b09d2 0x24e2195c879053a 0xd3c43a440d8852))) (q (q (w 0x21dc2068d1500ae 0x14ec14e88850656 0x306a02bc40b10f2 0x2fbc238429d876e) (w 0x102c274829d0657 0xa761fb80570a4a 0x28a41ad81b70589 0x104c3db42c590da)) (q (w 0x136c16280e10d2a 0x11dc31083db16a6 0x207c110856508e2 0x3c437840b0876) (w 0xfdc1d580570a4a 0x21dc27486510c9a 0xb64436429d853a 0x88423885870ae2)))) (q (q (q (w 0xfdc02b85250816 0xa7614e84e90ca2 0x19342f1858708e1 0xb1414e8620858b) (w 0x102c02b852507ee 0x12e4195429d89d2 0x88423842c590ee 0x15c292840b098a)) (q (w 0x21440b382c485b3 0x14c43928927002e 0x21ec16c87b7036e 0x102c274843b053a) (w 0x21bc44180570a4a 0x268200bc3f7001e 0x163c43682f3041e 0x11c43938a4b11d6))) (q (q (w 0x102c21d84b90a62 0x15c0db83f70a4a 0x183214ec00f10de 0x18b44e686870b52) (w 0x19042128277177e 0x1a8c49f895302e6 0x14b439787250e46 0x5ce31184f3066e)) (q (w 0x1ff413bc10d10d9 0x12ac162c0e102e6 0x10ec43e8871053a 0x5c44284c909d2) (w 0x21bc02b81b71106 0x183c492429d801e 0x10417442d989da 0x3840c581910146))))) (q (q (q (q (w 0x254c491832d05b2 0x1c8c43687fd1276 0x183c276852d0efe 0x10ec0db829d10ee) (w 0x3c437805709d2 0x221431184cf07ee 0x19c214ec883002e 0x254c3db888309da)) (q (w 0xca443642d98e46 0x14c416c8877097a 0x5cc3fe42d98f6e 0x21c425580e101f6) (w 0xcae264888310fa 0xa1a1a7c4bd12a1 0x1ff41a788770c1e 0x1edc16c81b1034a))) (q (q (w 0x10ec00b8885053a 0x3c437805709d2 0x15c292840b09b2 0xa7612b820a802f) (w 0x17e4311896f1ad9 0x21ec24385530c5a 0x21f4179847d0062 0x168c68142d99106)) (q (w 0x17a4440887b07b7 0x21bc441843b0aee 0x642206c017001e 0x38419687fd0082) (w 0x188c3078b690ae6 0x22143148b17099e 0x115c5f787951a2a 0x1b7c20584e908da)))) (q (q (q (w 0x1c8c4a9872f0d36 0x14c43948757081a 0x220c02b81b70876 0xf6a020c00f10de) (w 0x104440887b0af6 0x262c43682d910a2 0x1ca43ab8725127e 0x15c0db843b0a62)) (q (w 0x106007886f1106 0x10bc14581bd140d 0x102c23884790cd2 0x10bc0ad828a85b3) (w 0x644051818a82b7 0x56c68a8473099e 0x183c2768923065a 0x1ff416c8655110a))) (q (q (w 0x16c5d98a7d01c2 0x5c292840b09d2 0x1c8c4a9872f0d36 0x15c0db843b0a62) (w 0x21d4007886f1106 0x56e2f28c508147 0x64600b80570b1e 0x11c4145c3f709b1)) (q (w 0x28c428819105b3 0x15c292840b0082 0x102c145404190da 0x64602b85250147) (w 0x131426d80771751 0x1494205847108ee 0x554143428b80ae 0x1954442860f09b6))))))) (q (q (q (q (q (q (w 0x1edc51481910516 0x149421d886d0082 0xb62020c01700ae 0x32d408541918816) (w 0x49c3fe80c1037a 0xcac07087b702e6 0x21f4438861f0956 0x1cbc34d84c9103e)) (q (w 0xb12085c8830a62 0x220c264887d10e2 0x29411a88ea850f 0x17ac0de81890142) (w 0xc3408587271496 0x133c23984db16f2 0x12ac25e87b70962 0x14c4392893f050e))) (q (q (w 0x64432a88850bd2 0x10ec007886f002e 0x15c29280a31a2a 0x21dc20584e91106) (w 0x5241b8410b8082 0x2e8c05a80e7019e 0x1ff42798173066e 0x12ac25e87b70216)) (q (w 0x24fc4e68bbf050e 0x1cbc39286df0d46 0x132443e88710a62 0x221426d81550c46) (w 0x345400b81910caa 0x10443b840b0146 0x10ec274800f10de 0x5e02b85251106)))) (q (q (q (w 0x6943db834f0ff9 0x322400b40a3836e 0x15c02088770146 0x5e274800f10de) (w 0x1ff2020c5910719 0x6c1c740578a22 0x39e2438489016b 0x42e279819f0a5d)) (q (w 0x7fc1cf80190915 0x5262dd863e8033 0x149a0c8c1bd07ad 0x15120ffc4f1087a) (w 0xb92143c549002e 0x1394073428b820e 0x11f44b740e788fa 0xb662798c8e858b))) (q (q (w 0x345201fc03f0155 0x3c2055c4fd0a06 0x1ae107858500d6 0x132a078c00f10dd) (w 0x1cbc36480d31482 0x1722195c7251316 0x36c3a1438d850a 0x2af21cfc1d3000a)) (q (w 0x262c1ce85a30cf6 0xbf43e743d79266 0x96413d43db90d2 0xd046714259860a) (w 0x4a213dc1bd1722 0xbf415c440d987e 0x12f464242b980ea 0x32e2209c589098a))))) (q (q (q (q (w 0x181c4124421821a 0x33b2212c48b0c16 0xe342b7442f8776 0x115600a874a8873) (w 0x211a1dfc3bf19d9 0x2d0c5ca4471801a 0x2924069883688e7 0x11e63a28b9a88ef)) (q (w 0xf9220dc2970835 0xe641cb84550b06 0x17607b805c872f 0x305207bc1071971) (w 0x2c721f2cc5904ea 0x122a258c1c70986 0x344fd44cf903a 0x8be1178470801b))) (q (q (w 0xd3a26cc1010a3d 0x73c592434f8a22 0x13a617c89f089b7 0x2692278c1011965) (w 0x163c15c44fd8972 0x7be0f7825e8573 0xaaa12fc3bd1081 0x3f417642ab84b2)) (q (w 0x11de190847685db 0x82228fc59715d1 0xfb430b4209847a 0x14b61ce88028a4f) (w 0x2d32035c00700d5 0x183c355453d852e 0x154e14b8b288a7f 0x1032023c23d008d)))) (q (q (q (w 0x32c41d423d823a 0x10d60dc8434881b 0x5ca2acc57d0ab1 0x15ec1e74173834a) (w 0x159658787ce879f 0xbae6a382eb0e8d 0x121c2448bbd0169 0x2ac40e08d1e816b)) (q (w 0x1224190881c8ae7 0x246444283750fea 0x13542808c4c86eb 0xb1c67883ea8b0b) (w 0x307c07580e511ee 0xfac2ca859b0472 0x2f9c32d423991ee 0xfac27a8148858f))) (q (q (w 0x18720a4ccf50e9e 0x188c38144f58cc2 0x165626a8c9e8b23 0x284a2cbc2f51709) (w 0x344031459b85de 0x16a611088e280c7 0x4628380111471 0x233a181c3030a3d)) (q (w 0x246228fc1b70b5e 0x16be17a80f91312 0x16ee32b84b513b1 0x137e25a890b09bd) (w 0x20522e4c9871135 0x28dc55945e39646 0x1fcc1ed84c303a6 0x220c06980d10aca)))))) (q (q (q (q (q (w 0xbcc3a345e990d2 0x143888117148e 0x195c33084388bd7 0x26f4179820f0e8e) (w 0x183644d85f9897e 0x184625f8589174a 0x212c30880030bd5 0x2aa2308c11d0b12)) (q (w 0x252c4de81030cae 0x122c2ab82d31136 0x1a444e8898b1276 0x1cc094872d0d26) (w 0xc4308804b00ce 0x241448688ef08fa 0x1832033c883097e 0x19e2c480670766))) (q (q (w 0x83c3a38ae30871 0x17243a8889b05e6 0x226a039c589096a 0x19e033807304c2) (w 0x17e2039c47d1579 0x226c4c98261076a 0x40444d42d38b12 0x19c3e782d3076b)) (q (w 0x226a033c8690bd2 0x19c43482d38792 0x19c07082d280cf 0x7743e9406790d2) (w 0x10e62be8a8685a7 0x23822f4c2f51135 0x1b344f6807318da 0x1724477806719ce)))) (q (q (q (w 0x1fcc06985e9120a 0x13fc684854b09ae 0x17e626188830a12 0x17e44588a931135) (w 0x17e62f484c30c42 0xcb45988aed05c1 0x339c1b486cb1136 0x22c406982970fc6)) (q (w 0x7740ef87f30f52 0x20b21b4c19303a6 0x2df43d48b5f1536 0x118c23288e10cda) (w 0xda42fc843b1a16 0x188459389050aee 0x142427f8d090bd2 0x1426261888300ce))) (q (q (w 0x17e666a860913a9 0x238433687f301a6 0x102c68485870b2a 0x220c0ab8545085a) (w 0x18842e488ef08fa 0x19344828067164e 0x24142bb83690986 0x220c0338621164e)) (q (w 0x10b628485e90986 0x3422284c2211229 0xd3c0088a390852 0x460e384c3096e) (w 0x2d5a1a7c0f91645 0x164336882d1536 0x24545be87a90afe 0x2384033846308ca))))) (q (q (q (q (w 0x16440c89048853 0x15dc684845b0f52 0x23842f486210852 0x23bc26180671a16) (w 0x25a214c43b0022 0xa040c4883f0142 0x3e417a8d5b163a 0x14042ca84d11136)) (q (w 0x71c261842907ee 0x245459386a6812f 0x125402583af0b02 0x1c14070893b12ce) (w 0x34c4a788050e1e 0x24643078067121a 0x135c3f984e3085a 0x18842bb88ef08fa))) (q (q (w 0x342400888e10bd2 0x152c0ab85010a16 0x220c26181c7012e 0x17e2008c5e918da) (w 0x11f459389050cda 0x31b4470806711de 0x2863038c2a812f 0x130c3108ab91135)) (q (w 0x24141b4895c8503 0xa044418b27012e 0x130c310857700ce 0x89c5c28b7c87ef) (w 0x35bc35a8069164e 0x183c492889b0e36 0x246403388ef1552 0x18842bb8011085a)))) (q (q (q (w 0xfdc070804b0986 0x1a72008c3f7076a 0x2c9c04b890506d2 0x15dc00882811106) (w 0x17a426180670c42 0x1304573872c8023 0x2aa204bc4c305ea 0xcdc44d89210202)) (q (w 0x24640e981c7102a 0x259447482990cae 0x220c03385250022 0x1ea42d2871a8503) (w 0x36c0a18069124a 0x2aa419b860f1242 0x4046b7881511de 0x246426180f905ea))) (q (q (w 0x259447482990cae 0x38403385250022 0x21ca140c2811106 0x226a1b4c7a90756) (w 0xbd417242818502 0x64c30c8096876b 0xa641b583710fc6 0x2c6459886db05ea)) (q (w 0x241403383b5040a 0x149400888e912ca 0xed619682e2812f 0xb9204bc2f5012e) (w 0xf617a8141007a 0x1f8c1028a3d06d5 0xf439680d905ca 0x50409e8ae70096))))))))) (q (q (q (q (q (q (q (q (w 0x23842bf82f50532 0x24842558aa8807b 0xf429c81d3038e 0x226c17a8097076a) (w 0xa6432b89190986 0x1494008896511d2 0x46441828100ce 0xf61f0840f1819)) (q (w 0x335438786090d11 0x25e06881f719b2 0x1f3c03388e11106 0x122a140c9050022) (w 0x1a6c4c581291896 0xeac24d871b0e26 0x23bc605847d0c1e 0x1f3c070810d026e))) (q (q (w 0x2464008856508d2 0x12fc48a858d133e 0x32f209bc89b0502 0x72c03683b5940a) (w 0xa4a1fbc4691816 0x1fb44588067152a 0x26ac477847d0aca 0x245425f858d026e)) (q (w 0x443e782811136 0x12241d589708527 0x13d4128803d09c6 0x183c14987a90396) (w 0x4dc4d588ef08fa 0x1594234899f1232 0x226c48a858d0022 0x1cb201ec281097e)))) (q (q (q (w 0x2f8c1db87651816 0x163444d84bf08d2 0x24da09bc281122a 0x23bc149c47d01d2) (w 0xf440a819d026e 0x16343f688b10aca 0x226c00887cf122a 0x277201ec281097e)) (q (w 0x1ab209bc9d50c12 0xfa402582271626 0x7dc23e81370736 0x11ac2c382990af6) (w 0x7dc2bd853d0f52 0x443e784bf007a 0x178a214c28100ce 0x31b2216c0e101d2))) (q (q (w 0x22c44b2845b85de 0xa0444d85250852 0x10a6441890511de 0x161c1db83b30505) (w 0x172401e85cb0502 0x442b2403d8852 0x13542694011807a 0x5fc40a403d829e)) (q (w 0x26820a7c32d066e 0x28ca140c20f064a 0x1ea43e781b508a2 0x2384477807900f6) (w 0x22e401085791782 0xcfc15480e1120a 0x83c3a382eb1972 0x212c48a86e11232))))) (q (q (q (q (w 0xbcc00888fb0aee 0x1fb415b828080f3 0xbcc2bb80790767 0x13bc5e6865080f3) (w 0x16f4628442989c6 0x24142bd850888cb 0x190c38744b790d2 0x53c31f44c191ee)) (q (w 0x2754382860512a6 0x6dc60744d18916 0x4447d84ed08fa 0xf845228c5289eb) (w 0x1344320839b0f06 0x2c9c2f285b3029e 0xbd43108c511106 0x11f427a87cf098a))) (q (q (w 0x4447d84ed0c1e 0xda450b44d191c2 0x1e0c36f8a45162e 0x16cc0a786410f0e) (w 0xbd43108c510bca 0x4447d84ed098a 0x21a4268856506d3 0x238425b89190aee)) (q (w 0x24142bd857d122a 0x2452284c89b10d2 0x142e50589050af6 0x241229ec57d1209) (w 0x2c222bfc8690af6 0x20cc5648193061a 0x198c482842d124a 0x220c2b2857f122a)))) (q (q (q (w 0x14f4470850b0f9e 0x226c28488b105de 0x13b430788691096 0x4447d84b71232) (w 0x1426225851a896f 0x348a285c3c11811 0x4447d84e309da 0x1ea44d884ca8a7b)) (q (w 0x7140ed87f3102a 0x23ec23e819303a2 0xd242f9457f8022 0xb54214894a8b4b) (w 0x384364893b164e 0x34c675870f0e0a 0x169407f87f30996 0x220c2bf8385061a))) (q (q (w 0x4447d847d1096 0xd2448a82ef10d2 0x10b449b42d59136 0x1fcc55881ab0853) (w 0x11f442585a501fe 0x226c177801111f6 0x24da2dec2d50f9e 0x20543f980e90196)) (q (w 0x1f3c23e81c903aa 0x2c9c12940cb8326 0x2df402a888301a2 0x16f40c980cb0f52) (w 0x21a44ba82d50f9e 0x241202ac8b1096e 0x24341708205042e 0xd1c48a82ef119a)))))) (q (q (q (q (q (w 0x249438d86c90d6a 0x13b4068860f096e 0x67c40a88691106 0x10b444d801111f6) (w 0x10b441940cb9136 0x22c444180d10196 0x2464276860f1136 0x32e00888fb00aa)) (q (w 0x131447085091209 0x2dfc39680d91916 0x23443f98c57010a 0x33bc1728815055e) (w 0x226c177847d1646 0x23ec48a891909da 0x131403f42178022 0x1406c8c8b0272))) (q (q (w 0x238428d890480ff 0xbbc23e8ae7098a 0xabe00888fb09da 0x2f8203fc07f0e59) (w 0xd1c40a866d0346 0x238402c821505ce 0x226c17784b710d2 0x4447d845109da)) (q (w 0xb542628cc285ab 0x1fa16ac89b05de 0x114444d82ef055e 0x1fe00888fb0f52) (w 0xb5403f81250fe5 0x246410b87a908a2 0x1fe00888fb122a 0x1ea403485f10285)))) (q (q (q (w 0x1c8c3f980a901b6 0x249440a893b11a2 0x38407c80f319f2 0x226c177847d00fe) (w 0x245448c84ed0c1e 0x220c2bf801111f6 0x245402a80cb0f9e 0x270446940559162)) (q (w 0x34c3d4860903b6 0x220c5938561144a 0x1c2c36486f315a2 0x19b43f98aad0e1e) (w 0x212c5058d0d11c2 0x21a400888fb08fa 0x1544828663096e 0x1fe458889b05de))) (q (q (w 0xc3424481f71039 0x166c5848ab11106 0xbbc48286631096 0x1f3c06884288153) (w 0x15403f80a90326 0x11f4434889b1162 0x30cc48240559106 0x49c2ff869313a2)) (q (w 0x1634232407f9066 0x2a426889188153 0x226c00888fb0aca 0x16341e1886900aa) (w 0x14541b48b0a8153 0x172c44d80a905ea 0x2a62c6886900aa 0x15940db853d00fd))))) (q (q (q (q (w 0x220c00888fb0f9e 0x15a203fc86900aa 0x3e440a89630c1e 0x23ec23e80e100fe) (w 0x1fe02a889b0022 0x53c172855f15e1 0x1fcc0e781390096 0x4dc3d480c101a6)) (q (w 0x241433681f70a26 0x1fc30782f511c2 0x12dc44d88830152 0x13b402a847d10d2) (w 0x1fe4b1801111f6 0x1f3c065c0971209 0x2384434888300fe 0x262c1e7407f8152))) (q (q (w 0x23ec23e8aad073a 0x1fc48a82990022 0x2a6434890500aa 0x496054858711c1) (w 0x23ec27785af1029 0x220a09cc89b0022 0x131458e4125824a 0x1f3c2b284f483b7)) (q (w 0xbd45d3421780aa 0x49444d88e1042e 0x1541b286370cd2 0x1a7a10bc01100fe) (w 0x53e628814f0b66 0x53c3e785651771 0x12dc27682170896 0xa6400888fb1136)))) (q (q (q (w 0x154434807f122a 0x2a4441414f824a 0x3be06880ee8153 0x2c5210bc44906cd) (w 0x1b2448280e50cee 0x107c2dc872f093a 0x13ac220854d0a5e 0x245425b88cd121a)) (q (w 0x23ec02a81b700fe 0x13444180d10022 0x19e2157c86900a6 0xb561c783eb0ff2) (w 0x120c16a84071715 0x85c43142d581a2 0x1c3c4c5869b0e4a 0x14c15782d50916))) (q (q (w 0x11f4466890d009a 0x2a448a8299096e 0x1fc068848310d2 0x4447d8055036e) (w 0x2c9c49440539106 0x4447d80d100a6 0x220c03f8915096e 0xc3a029c86900aa)) (q (w 0x2dc0d28c0b0876 0xb8440a80f319f2 0x16cc32387e105c6 0x131409c862118a2) (w 0x238402987cf05ea 0x4940a789190152 0x15403f89150532 0x23ec43484b71136))))))) (q (q (q (q (q (q (w 0x243401840538022 0x15e4482405580a6 0x1f3c12d88e10153 0x1e603c889a816f) (w 0x331c199412580a6 0x191c3a3889a8273 0x23ec092866918a2 0x172c10c83db0022)) (q (w 0x14c02a80b70aee 0x4961e48052816f 0x226c09280e1185d 0x11f4585860f09da) (w 0x49605b801111f6 0x1c9450b83c70a51 0x13b4382898b1276 0xf2c4c78a16829f))) (q (q (w 0x11f40a78487078a 0x4447d805509da 0xf6c092851511c2 0x2dc48a80530432) (w 0x2dc48a89630f9e 0x22c415a87a880ab 0x205411a81a50346 0x1c409c86c50086)) (q (w 0x1ea2021c07b0326 0x6bc01388b1125e 0x10c3f980df0362 0x13143a680dd198e) (w 0x10e0c9807b0b26 0x245205bc58900a5 0x7bc4bb8663057a 0x1d415a80b7046e)))) (q (q (q (w 0x262c40a87a90e4a 0x132c0cc81af1162 0x10c470847d0362 0x1f3c10c83db00aa) (w 0x37600888fb00a6 0xbda054c0a90061 0x2a448a40df853e 0xf6c02188e1121a)) (q (w 0x23ec02987cf0432 0x83c44d40438022 0x6e43d482b900a6 0x4447d80530f9e) (w 0x1ea2054c0550086 0x205413c81a30572 0x198c15b80df0c96 0x212c02180a91162))) (q (q (w 0xf6c3e7801111f6 0x1540c980530432 0xc2021c0dd0fe6 0x156029890d00f2) (w 0x252c3a384ef1799 0x122c48c85571642 0x27444c5893b17f2 0x38443186930d22)) (q (w 0x6dc44d82f30792 0x241402a88b10062 0x4447d847d121a 0x10c06880b700a6) (w 0x19745e340439106 0x1561db84ba80a7 0x2d5a03cc01111f5 0x181c55640a98dde))))) (q (q (q (q (w 0x37604b8876816f 0x125a06fc05b123d 0x353447b804d0072 0x130449b4039819e) (w 0x9c413980390912 0x1adc4e28ad91226 0x13ac23e81b707d6 0x20bc436403989ca)) (q (w 0x13b444088850caa 0x14ac22487fd09c6 0x6dc4c58725196e 0x121c1d08d2a809b) (w 0x11f408e804d0912 0x175c6b8404d90ee 0x6410e4125874a 0x1d5c092805b155a))) (q (q (w 0x221413a82710e52 0x32c464389130a56 0x1b9c35286bf15b2 0x125c6a688c70ce6) (w 0x1b7c34d86b50306 0x1340db887110fa 0x122406780c5090e 0x21dc0218bbf08fa)) (q (w 0x9d42eb80e68033 0x60c489851f138a 0x1a645f786dd1102 0x19cc47b8ad9092e) (w 0x32c444283eb0d6e 0x138c27684eb09ca 0x64397875d0a56 0x6dc438887d177e)))) (q (q (q (w 0x122406780c5009a 0x6643b847d0086 0x266424b8b9f0a55 0x643bd87790d36) (w 0x21f424480c5019e 0x21dc23e81b710e2 0x35340934019809a 0x13ac272849307d6)) (q (w 0x125c2958bbf0072 0x1a6c39287790306 0x1c3c4c589ed0dbe 0x21f4021804d0032) (w 0x6643b81b710e2 0xe60938ca10259 0xa4418d85ad1401 0x14ac2728c04809b))) (q (q (w 0x99420a85b0818b 0x496312839081cf 0xc441988a610c4d 0x161c576856e8273) (w 0x21d41e688dc829f 0x175c2ef85b3029e 0x1ad439b87571a5a 0x7d43bd87750eee)) (q (w 0x188c2d1857b152e 0x1f6c0d889b8829f 0x6be1dd8c068307 0x15ec2ef8a730ea5) (w 0x29d20f7c8830b46 0x85e44185a30af6 0x173c54f8a8f0bad 0x15ec35686ef0ea6)))))) (q (q (q (q (q (w 0x743db82170532 0x2aac0f7844b10f2 0x7be14c888310ea 0xfe210ec58718c9) (w 0x221449a85530cae 0x1ff43ca83ef01d2 0x1edc0c981c103ae 0x8de02583ab10ee)) (q (w 0x154c188831b060d 0xfac47b84731786 0x99614c84430366 0x346c00985911109) (w 0x9943ca806d0ed2 0xfa41dd804b046e 0x21e425f852707c2 0xe8c10e88770032))) (q (q (w 0x21c443e82170736 0x7bc2c382990b96 0x168c23087b70876 0x24cc441893f0806) (w 0x12cc28240138af6 0xec407588c6842f 0x183c4d486eb0912 0x1dd436086bf08fa)) (q (w 0x4e42c88ae510ee 0x21f44428505029e 0x220c2d1857b10e2 0x30740f783c30532) (w 0x175c2d981ef0b0e 0x21e209cc2991106 0x175c2d9813918a2 0x4c35687130ea6)))) (q (q (q (w 0x168c3db856b0fb6 0x7bc2c382991106 0x27b41fa84fa8027 0x11f45fe84870e26) (w 0x21dc1d5839b01c2 0x1541f383e90d2a 0x60c3ca8cdb035e 0x74262887908a2)) (q (w 0x15ec40f843b0026 0x161c1e188830b46 0x136c122401383de 0xfa409d87fd002e) (w 0xe4c0d287950182 0x2c1c57084890326 0x177c3a9898b0786 0x180c186862b0736))) (q (q (w 0x21e44af81830c6a 0x7bc2c3801d098a 0x177c3a9893f1266 0x220c2d1857b0532) (w 0x4e60db853080ab 0x1ff40ce8adb065d 0x195c31082ff133e 0x2d74529888503ea)) (q (w 0xd9410c887110fa 0x1d7434d86df0ea6 0x26643db813910f2 0x15ec14c85df0eb6) (w 0x21e425f88830b46 0x266402a87b70272 0x161c00985df0eb6 0x168c2bd829903de))))) (q (q (q (q (w 0x1152009c0f11106 0x5040388cc7008a 0x168c2308b9280ab 0x12fc00c887881e3) (w 0x3c43788750972 0x53e0098d708277 0x198425a825d15f1 0x7be23f82068307)) (q (w 0x1ad44c585cf11ba 0x16c2be87870f02 0x46435988dc83eb 0x274c6a68335138a) (w 0x8140fa81490c7a 0x15f42b685710b66 0xebc1d5862300b6 0x466009887110fa))) (q (q (w 0x8e20fac5ab0fdd 0x11fc515849b019e 0x1bb44c5893f1276 0x21c408c8a9f0dde) (w 0x11f40fa83c31556 0x1252067c60f0c46 0xeb427b8a9f127a 0x21dc23e860f019e)) (q (w 0x22142c08aab0306 0x2204007886f029e 0x33e2be83c30026 0x21ea08cc98b1ac1) (w 0x81e440814f8026 0x53c42842378442 0x53c04488508473 0x53e6b8808990fa)))) (q (q (q (w 0x222c4364245910a 0x22444086610922 0xc440d98a2e84bb 0xacc15342658662) (w 0x16cc0ac862684e3 0x9c42fb85f50b42 0xcc4132879508de 0x1edc40f83010622)) (q (w 0x2244408661003a 0x183c007886f0c46 0x33c43d41599106 0x1604110888502b2) (w 0x220400e87b71106 0x33e12e88510112 0x25ca0acc1c114d5 0x21bc44188b71562))) (q (q (w 0x309c68a4265801e 0x9940e0858502b2 0x2214311853f0ffa 0x4ec234847d029e) (w 0x97442880cf10ea 0x220c04488810cc2 0x743db800f10de 0x12a421989b48113)) (q (w 0x33e33084b50b1e 0x743db8b110aa5 0xcdc0448877096a 0x193209dc00f10de) (w 0x214409d88850b86 0x1e543fe8d15019e 0xa1c37d81c109aa 0x12d433080ab0a86)))))))) (q (q (q (q (q (w 0x60a067c08910ee 0x22443b88750f4a 0xb6c48e87fc8277 0x26ec2c682ff0c02) (w 0x3c43788830276 0x2ac1438193003a 0x19840448877096a 0x60e45f8d18829f)) (q (w 0x33c45b84df029e 0x21bc44180ab0a86 0x22443b84b5001e 0x60c43b40cf8cc2) (w 0x60e09d814f8112 0xdb43ca86fb116d 0x21dc25a88830342 0x3c437819d0112))) (q (q (w 0x2f2a0d0c01d0f6e 0x1b544a986410b66 0x141c3fe83370342 0x21bc044887709c6) (w 0xe9c0f141a1801e 0x2f6c26b86010ed2 0x68414385430956 0xbfc4c38be3110a)) (q (w 0x21440c189bb0b1a 0x7400780cf029e 0x19840448877096a 0x134c0ba8110819f) (w 0x242c1668d1905e6 0x1abc09d80ab12b6 0x33c2348463002e 0x21dc25a801d0cc2)))) (q (q (q (w 0x1a0c52a40178112 0x1e5437d87db116e 0x21bc43d85a30646 0x12d400e87b7001e) (w 0x5c440808910ee 0x85c43a401d9106 0x22040448877003a 0x2adc2c8401d802e)) (q (w 0x33e2c488c28157 0x5c440850d10e9 0x7432b88851106 0x4441e185048223) (w 0x5c440801d0cae 0x15a00bc08910ee 0x29c200ec0a3034a 0x46a02bc1a509e6))) (q (q (w 0x1ff43ed82fd01f6 0x6dc0d281b10f6e 0x5c43c800f10de 0x1c94539887a8113) (w 0x15a051c44b0a62 0x17f450e40fb866e 0x1ff416c80fb0e4a 0x195444286230842)) (q (w 0x21bc00b88790c42 0x2aac44182f3001e 0x220c28c88810b1e 0x21ec044801710f2) (w 0x2212088c87510da 0x1de44408b791846 0x27ac45b89ed0896 0x4fc06080db18e6))))) (q (q (q (w 0x4443db810100de 0x5c43c88751556 0xbcc044800f10de 0x1be441886d10f6) (w 0x1bc43685931329 0x271c07b876880df 0x84a037c06f05e6 0x21b2044ca5707fe)) (q (w 0x434256406f80de 0x321c35d8adb0ffa 0xc4439786df0d36 0x250c546852b04aa) (w 0x21f427887b7036e 0x21bc00b887910e2 0x138c0378851001e 0x220c442862310da))) (w 0x1b7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1106912743459423043588),(4,119860593524869),(6,905324691513958536),(7,1581108),(8,1843324),(9,62129185390633),(10,80273342496881),(11,1843252),(12,7895643348449160929305),(14,8080642231535344713761),(16,8560118009301034123397),(17,7969880750134456926341),(21,108312969494662),(22,1030001779834429645858621652999),(23,32038932580277570557501449),(24,92915846938711),(25,3568292112821534112498423335988793390680842272),(27,12886237208),(28,1012719580152844817852717539348),(30,1013431976647188637),(31,62871485144765414771884167),(32,72845750562080486868721817),(33,1015895),(35,596757224529225256027949490345),(36,968366839288701063),(38,4612140917726900461600),(39,10330568534578782437383),(41,9408924972659376660656),(42,4868313155729237254552852064575624),(43,38387896309796548133765151),(46,55616491376532992417734791),(47,1842008535035191302),(48,72846340893919642727358599),(49,154487222607897),(50,131402243891334),(51,15100510248),(53,72844532901308143739478149),(55,118761685590068),(56,65289410679057909577621637),(57,1531279404482240532),(60,1015904),(63,132502426452055),(68,65289926922153753148399689),(75,454903698095939609),(80,235851888492564),(81,4612194978516494090272),(82,13356032097),(84,125732454672496590512594952),(85,1535797300311236709),(86,67405289081771194986889352),(90,7708157486396970436827842188247112),(91,186923755528265),(92,972895730300821651),(94,6936696433976968110220),(95,968361341395042451),(98,1010265461698437987236072407072),(101,558486489525461017),(103,15973408937),(107,15717068780756244143063044),(109,9371950410923041669172),(110,7895661374393951789081),(111,29319919442325929816432660),(113,2535563673063931951174516392321049),(115,1941645),(118,436900846405025812),(119,35666780058359724836642841),(120,8276163990502839726534314276036674),(125,4686022498754461442079),(127,633883637574137173534135525521),(133,12987079838375883300889),(138,963870386419859607),(140,229253677916212),(144,3449113),(146,465527049630306524466839996374147213656136),(154,14093884498192089227295),(155,31435797921615804268576788),(156,1585320400517603353),(162,10478448724796764299284),(163,4612194980715517354025),(164,67798375979971741878909431214751973442),(168,999920078253432979),(169,5192853989889966027088791220682898),(171,9445746397715199426713),(172,77379554463061318959358109),(173,1157557610956333153),(175,62870636581021727692275848),(179,11342110772),(181,118207768879156),(184,77380661164111953510400169),(185,21104029996758604041551461050617159702),(187,7047381403118297317523),(188,8892235968219517862033),(189,67405731727066671241920652),(190,11363757328497979400217),(191,104465886863513),(200,549710363957796167558068674705),(202,302202813305305106477898385022807729979537),(215,8560262142083443335303),(237,7416415364334650335368),(240,21460351885657318893985796),(242,38388006850641155605127193),(243,1013431426018992285),(244,77380624270589716464893976),(245,9445602261634255159357),(246,4381532850569854018338797873340548),(247,3791270980256866074892179605736156909049053225),(249,12102032495678247477273),(250,4612235513112767864905),(253,51177428023221085793878941840464576518),(254,126034501659974902867107860),(255,1585336894332985417),(257,11544076420),(259,16106553385),(260,8560158545546440990889),(261,9408668240540165546146),(262,7010591510957722427527),(265,4612194980717128130630),(269,68723839246356),(270,118211460276420),(271,548888),(272,2089201),(276,1148519072331456665),(277,19647258394216945212899348),(278,123708548587689),(279,1044941228771451043),(280,8302034750497363517593),(283,17113186345),(284,11275214900),(285,1806001728584532012),(286,84632186827337429963423764),(288,1044941223133708312),(289,37782916828106975059673108),(290,8456429620),(291,876630),(292,11806479192865823432752),(293,1585336894333050960),(294,102266259734690),(296,1085491220154228896),(297,257506036793989633953746812936),(300,105016045478050),(301,140750978621593),(303,127557846098127),(304,963880283702370455),(306,702645113277005876),(308,1032479775680835256240929579061),(309,945882908765622199109221318703),(310,119860593524836),(311,126045569787493270894034994),(315,118208171532340),(317,477898356109135971996419629198),(318,1144046262788145329),(320,72846340898413895499514025),(321,1144046262318383302),(325,968375087236694163),(326,3726571094801937383449),(327,6752283043033209102486),(329,391830761847857172),(330,11601985134574935690565726045623189746478552875025),(334,77075810226507784933122210),(336,14832672917),(338,5192893603971223177274185726812317),(341,77380144830929270763659426),(344,1085473625552068770),(350,12987079847173117632585),(351,1013429226996031622),(353,32644834507270965202067481),(354,531478088182390809),(355,77077913376034960459702434),(356,1153061707239137463),(361,68010047175517984041107601),(364,1585336894332592153),(367,10330568530181138620436),(373,869295344940556450),(374,65289927228437014676447367),(376,8560113501852780478617),(385,33854018477709390057422892),(388,7416352313389977116820),(389,855787295844065437),(394,279803768797938268057018507284),(395,11806208975238309601309),(402,8006792252682398990505),(404,999917878961954969),(405,194067829268509),(412,4686035998007800414261),(414,4686035998007800332320),(421,869299742987010207),(422,132505648242872),(423,106115154305177),(424,1148540514217672863),(425,16174727294),(426,4612235510914549817373),(427,860288145685758111),(428,8855198339041673674776),(430,68727664451613),(431,4612194980714644938793),(432,127557711757475),(433,186923755315251),(439,309519165702284252952962269201),(442,1144000075715461156),(443,38388006850631808615440401),(444,633883637721715633571864240285),(454,1144046262788145343),(456,56826890406610085869815131187368788040),(458,111225787599526599590420497),(459,65289410579971019784634500),(460,896305396087570564),(463,8301958157964865118341),(468,13691822212),(473,8892375584756775444649),(474,42540184500303976261194066740095746184),(479,127557778727047),(480,963883583378350214),(484,12282306710),(488,103064911087296948547690516),(490,76775644883496626086191157),(491,126035128889807458127126548),(492,115154169283443240294711316),(497,235850747519005),(498,115457101809206639326847023),(505,169880049852445),(507,5192893615759762727192690240397445),(509,4612172464368527229001),(510,87421443301508),(514,4686035998005518393373),(516,140751985451177),(518,391830761713639446),(520,1148541613527990441),(521,977382285551911065),(525,11806479192864413949969),(526,963862685005815845),(528,968375087236718751),(529,945889557857643590370040889423),(530,102762532044911760753590292),(531,77379812753510446111588504),(535,127556839202951),(538,3578997148810605830161),(540,89464237222577361335427080),(543,8560262138234951344264),(547,14020088505353288589385),(553,2576168112700828905866535981408297),(554,131951194325124),(557,1153045213155434679),(558,28412966764657727915679769),(562,140203907678305),(568,1966243),(569,279794096136858633875023380488),(570,14056905430107817664580),(571,8389042205),(572,15053047627235354779692),(573,14093884498193632993367),(578,8376949636931509700628817631166468),(582,7969961814377993674887),(587,10330568516987066195975),(592,563017029469511709),(599,110513268007047),(600,1013410532143865992),(601,140202833797321),(613,186922480082973),(615,3025572305851933556756),(620,824242854582845526),(622,9372026980912867123398),(624,237503035449404),(627,122408425186410819356295234),(628,1085473624411111560),(632,118210789040281),(638,14430052502),(645,70125593671963526437339270),(647,1153039715597222057),(650,1153054009248383129),(652,4612194980717128130592),(653,3726679203735734452297),(659,118761216139465),(662,1878058225996734500),(665,38388006850631808145678353),(679,1585320400047841297),(680,117661167444137),(684,1052283189273656539128162230280),(689,37783101313542317979017248),(697,1013398437045190677),(698,14093884498192760496190),(709,118210990252198),(712,1711437685778686053),(714,77379554490088964775714969),(715,132506252140697),(716,118210453495967),(717,77380144655275139454468253),(718,633898146454905031001103417501),(719,3579091724402780667936),(722,5192928280497533621323845277581456),(724,132504573952072),(730,314470926228392185669124931588),(731,633883637574137173534135427133),(733,1148545463429554359),(738,140754602959055),(739,9445561728137626910792),(744,849265254846080673927710646366),(745,477902286077361478916809924753),(747,111225787599531549271654441),(748,4612235510914549940284),(750,101167352012950),(757,4706048917467094989541549265698949),(780,8301863581822666064019),(791,77380144655277889709908113),(800,1720444884026638398),(805,633883637574105654933947916441),(809,89464679944432381115809817),(815,905320293467455641),(819,72846082535910472508784797),(821,1144031963700273247),(823,240188780329932554224498057238),(824,945832436112666785947396350004),(828,1842008532686258180),(830,4611978781543446609949),(831,4685909891720340357152),(832,436900846740176916),(834,10330613552982870097937),(837,3481873),(838,1589822351347335190),(839,1445688469291827220),(842,4381493223491685054086858595696774),(845,3547417),(848,3547421),(852,6003873049170144345216839091027974),(858,3547433),(862,572004983512473625),(864,1842030525603495980),(865,70124449807176877095305348),(867,7896075759443122610328),(868,3547445),(872,15385147569556574478372),(879,3547457),(880,140200686051497),(881,9372026980912867238089),(882,7748194942241508022840100198555692),(884,562982942327210004),(888,117659086438452),(890,132506252026009),(891,2292152471877090238220027570757657),(892,37783101282034713646039072),(894,756685010740740136),(895,15385147562956551528489),(896,900800198816596040),(902,37782658474595356214894621),(906,104465954029620),(908,77378373727266028099174416),(910,109964048244800),(911,3837292106486395731976),(912,864771401797632064),(917,309519165702320285048851537928),(920,1878069768117198884),(921,309521886043808464727020372004),(922,77075810226458299862294551),(923,3449189),(924,140751985516728),(928,68009493773195773224362132),(931,104465954169001),(932,279803768797938281253037219872),(936,123709555400911),(938,4169450589554852831249),(939,3481969),(940,963850593599782998),(943,99135754523020228232028167),(944,100065357119620),(945,684627416702812184),(946,972895730301067411),(947,1008886589873487968),(948,80273342496820),(949,11806208974137992667153),(950,68010231796101449700802584),(953,80273342496868),(958,3137877),(966,725163654659670032),(967,115465033918161135642271766),(968,7084373967159050666048),(973,107598382910851808959569961),(978,92366023761972),(981,58337423065934243514523798),(984,900803498021822473),(990,1585329197751205905),(991,126034354072493372836585513),(1002,169883070341180),(1003,65289927088808932613865604),(1008,140200014766233),(1014,1085495068042207415),(1015,4612235516962333671497),(1019,1585329197751148561),(1026,531476438914875412),(1031,37783433305411991298613273),(1032,11363649245956354228265),(1037,257506036793989633953746829320),(1040,1711436585125814325),(1044,4095501482570561929220),(1050,127556839039062),(1053,391830761445179412),(1057,19647332235247981995261972),(1060,7708197100478707265419444872511524),(1062,711654512695975969),(1063,9371914363979785339006),(1067,7969822186296668594185),(1073,1261037034869563414),(1074,1387177408666705956),(1087,15385039461172331847705),(1099,132501352726552),(1103,7416419872882549883013),(1104,1144014365272825887),(1110,2150098845719447346883892655210500),(1115,85770296107069),(1117,6752265019837868179496),(1122,279807093712985176152765308945),(1125,11400641839687277518884),(1127,12987016787980630630425),(1128,3579091733748159602717),(1129,633883637721715641268445642897),(1152,1044943977416294551),(1157,1013430327178879126),(1165,2892073),(1170,1540295950055694358),(1173,1148524020670759074),(1174,756683909819277361),(1177,3416421),(1179,369312763308326932),(1181,3383639),(1183,3416445),(1184,3121505),(1185,4686036004055785652256),(1187,132505044328614),(1188,38386604875545515579875348),(1189,1540282755446104086),(1190,869298643609600157),(1191,22817726484),(1193,3383679),(1194,3137917),(1195,38388006990259340922232861),(1196,4686035992508564471839),(1204,119307280056392),(1205,119303454654488),(1209,572025877656207380),(1212,563009332552572957),(1213,119309226213448),(1215,38387453493361538668937248),(1216,6896328784407565434853040624664582),(1217,140202632290463),(1218,1153040265353035945),(1221,3416405),(1222,977373482948296728),(1224,633893309312739995191453434013),(1225,127556637876393),(1227,9371914354632258617416),(1228,3514721),(1229,14905541226988472623148),(1230,100616656593043),(1232,72846340898422691659702438),(1233,1878030185027371028),(1234,118761685852310),(1236,3449173),(1237,123709487833238),(1238,77380144799411770892746909),(1239,194071789084745),(1241,101715093651496),(1242,9445818464106941382860),(1243,314465182133594508309072961556),(1245,132506252288184),(1246,1153040265353027753),(1249,31435650338658765123092488),(1252,828762948294140054),(1255,1144046262788087982),(1256,3416373),(1259,119307279974472),(1263,65288783377167763232702612),(1264,131403989049519),(1265,38388006850631808615448607),(1266,19647332235236435579551764),(1267,186921540542484),(1268,15643401961846073491485),(1270,3514709),(1271,16175186017),(1273,725165861937872960),(1274,4543794602070257120942235593736222),(1275,1085478024068399257),(1276,5172566635173072164898801088536601),(1278,508960090515644468),(1279,11806488200064943775769),(1281,1143998428126150782),(1285,132504641609881),(1286,633883637574137181230851162269),(1287,72845197092194933510815880),(1288,14093884498192089202719),(1289,633898145016018457555637633181),(1290,4612235516961058365469),(1291,1540300898059345990),(1292,4612172461617533386772),(1293,37783433323419794349195284),(1295,228704928907344),(1296,15348200035464847687728),(1297,314474553411886585107184074812),(1298,107598124629397786098835497),(1300,12415565848),(1302,3121473),(1303,4686035980413936566304),(1306,229256563433501),(1309,103368729025237493637333062),(1313,711652310518341665),(1314,3449175),(1317,3449161),(1320,15717068780757343856017412),(1323,4612194980717128302665),(1324,229256563998780),(1326,4612235510913610252320),(1327,77378373745326614956466321),(1335,38388006990268139364401184),(1336,38387896309796550079922208),(1337,1878069771674361929),(1339,58337386136381010359820311),(1340,1585320400987365407),(1341,77379554476576516559077533),(1345,8301899612812734611484),(1346,89464348029142593159110694),(1348,4686035998007800414273),(1350,4612235510914549776416),(1352,37783433354935644885319712),(1353,9445881511750328058039),(1360,77378373727307818400473245),(1361,38388006967745191814332452),(1362,12987016787982039646225),(1363,118210856140872),(1365,13422338100),(1366,186923755389001),(1368,10470227989),(1370,9371770235597569949822),(1371,3121493),(1372,8597155634078012596377),(1376,68723503702036),(1378,139651399532613),(1379,1265544484197007380),(1381,846806604210942188389648711719),(1383,68723839246361),(1384,3481957),(1385,22817431572),(1386,13423263813),(1390,13171538255968993574941),(1393,1085491219751436457),(1395,7969822190145161576581),(1399,864783495820804121),(1401,563017030879035412),(1402,68727463575572),(1403,226507784814612),(1404,132506252411064),(1405,940942028867007175288410374204),(1406,131954817966121),(1409,229256563556412),(1410,628938829367652237558332727422),(1412,633898145016036472505312231584),(1413,141295700902000),(1414,851282595832701090),(1420,89464680070542517336350758),(1421,104465954169007),(1422,7969817686545936883848),(1423,7379454324941129851014),(1425,106115154305174),(1429,756683907134595081),(1430,77378373722800370482413725),(1434,20737310740),(1435,22818627666),(1436,306262368525123592),(1437,117660160016448),(1438,819741999438700567),(1439,262463237744553761983627837444),(1442,141299996352662),(1445,8560262142083443753031),(1448,105564323971112),(1449,14497161351),(1453,100615985504319),(1456,9445602263833815285823),(1457,9445602261634725044384),(1458,101167351906439),(1459,89766579484054497595400233),(1461,1044935180383469639),(1462,1148541614534877334),(1463,1080943079768596521),(1464,4686035992508765560861),(1465,314474552120375782775898505247),(1467,38388006850641155605127190),(1468,208915733127228),(1469,8855121781692070961176),(1472,1080943082117406761),(1473,1080969466973855761),(1474,132506252148889),(1478,118210788769887),(1479,7121271975400181088406),(1482,11806425149670160670752),(1483,118209782292633),(1486,968380035106267295),(1488,106115690905630),(1489,4685909895567288565780),(1493,70125040170548928336429153),(1495,12416524312),(1497,10330505466592283009046),(1498,122060287959241),(1501,14020097521898996146236),(1508,6235508461952616292425),(1512,869294795519819792),(1513,9371815281487770419216),(1515,8191345273908451557523),(1518,132506721902767),(1521,972895730502393991),(1522,13134550210374361751588),(1525,8892303539258976182408),(1527,17114734814),(1528,309521885896220983196318539817),(1530,4686035998005988163615),(1533,9445746396615687774361),(1537,1080983771162443888),(1540,1044943977416294534),(1541,8560262142083443769477),(1542,8560262142083645120710),(1544,15237582629114894729278),(1546,14093884498194169970782),(1548,824253300681728153),(1551,14020088513050138124341),(1552,122608969900183),(1554,1085486270942552248),(1555,77379554463060768935116959),(1558,123709487833241),(1559,35666890770368059538669590),(1561,11363649242107862130708),(1562,57430433512784046031290513),(1563,9445881502404479221943),(1564,7932928714642126192737),(1565,972895730301067417),(1568,10330505479785952739345),(1569,57728606233573243255816212),(1570,7969822190145161560199),(1571,140754602672223),(1572,140203907358903),(1575,3579060207452061868061),(1576,15973810273),(1579,55616491367525793297211525),(1580,14093884498192559169598),(1581,6752265023136403062824),(1582,1148524020201087151),(1583,77380661272213188645421239),(1584,77378373727300121617735825),(1585,12215091221),(1587,572008835561209876),(1588,477902286077402023408285507729),(1589,77380144848956865694474416),(1590,140752589496504),(1591,109961632350229),(1593,186923755315220),(1594,1261089810957910024),(1595,4612194980714980483113),(1598,8560262145931734450312),(1601,68725315641373),(1605,7969862720892540469396),(1606,1585320401457127455),(1609,127558449897625),(1610,1711437685778194461),(1613,118210990358696),(1614,127558450077831),(1617,7932987261437885997188),(1619,193524851810398),(1621,89464680084040120937947153),(1623,1153040265353109657),(1628,101167352062102),(1629,64986884071750421441667229),(1632,100616656683144),(1633,65289410679070554162667655),(1635,7969822190145161552008),(1636,140203706032318),(1637,999917328065290399),(1640,9445602264933595545649),(1641,10330568516986596392967),(1643,14020088513049668362285),(1646,8302030241949530955840),(1651,93091014645392451370721300),(1652,1148524020201087126),(1653,1148524020133732502),(1659,65289115526649130328965268),(1661,5608458752491461615640),(1662,869283249036984348),(1664,4686035998006323879967),(1666,119860593524918),(1667,68009493773190275196436625),(1670,8892199938872273248409),(1671,229254953058377),(1672,869283245211238428),(1673,633883637795502612615481524381),(1674,119860593524788),(1675,11806208974137992618001),(1676,1085491219684327593),(1677,1013431426018943123),(1678,12215058453),(1683,123155503644693),(1684,131951596797973),(1685,10201366549),(1686,107599010140684363212816420),(1687,53199193144132843315757192),(1688,8264848494286016135264),(1689,1148550409621012633),(1691,1013398437112578076),(1696,68009493773195773157253270),(1698,1013398437112283152),(1699,869299743725289634),(1708,8301863581822666064020),(1709,68010047175525681025196180),(1723,3025396646222932115473),(1725,16174268468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1465857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c43789f91105 0x21443db801710f2 0x21b461d80db00de 0x1bc11b885081b7) (w 0x1c9c52581f281ef 0x21e43db81b70a56 0x2144007886f002e 0x44606d84e300de)) (q (w 0xf4c240805101ad 0x292c5568c7303f2 0x1c94393898b0a5a 0x2aac2be852b06aa) (w 0x21bc00b887910ea 0x21441db8883001e 0x36c1d584e300de 0x220c07b88850c46))) (q (q (w 0x1a52028c111023a 0x58a06bc3b900ee 0x52c06c8b03061a 0x1a41e987690dde) (w 0x220c40f86950096 0x2aac2be803f0756 0x119c04380d710ea 0x345429087950fb6)) (q (w 0x64c00e81b90362 0x207c009888100a2 0x5c43c800f10de 0x129c218806f10a2) (w 0x21ec08880f701b6 0x12aa01fcbb5003b 0x1463db816b003a 0x38c3fe82770955)))) (q (q (q (w 0x3c437887d003a 0x220c00b887910e2 0x214401f887500a2 0x64437401d80de) (w 0x5c43c801d001e 0x214400e86f0807f 0x1c5201fc87d007e 0x33c10786690c8e)) (q (w 0x14643682f3137a 0x1f6c3fe843f0611 0x2a241aa80fb0756 0x21bc311860f09da) (w 0x220c01f87b7001e 0x5c43c801d10ee 0x9c101406f8b26 0x29411a823304ae))) (q (q (w 0x14206bc593087e 0x3c03788851a66 0xfc3db82fd002e 0x6c419e8d7a80a3) (w 0x21bc3ed88b700df 0x5c43c8883001e 0x4c440801d10ee 0x1f6c0dd8b1c8027)) (q (w 0x13b407d83550ffa 0x3c43786230c1e 0x21dc025803f0f6e 0x5c43c8883003a) (w 0x740b3887681b7 0x221411088810472 0x1be206dc86d01b6 0x28a2071c1b1063a))))) (q (q (q (q (w 0x34cc10340f7807e 0x782088c03f0f6e 0x121c24489250746 0x11f4544898b148a) (w 0x21bc33887810f06 0x183c01f87b7001e 0x21dc00b887909da 0x221408dc883003a)) (q (w 0x21ec07b88750222 0x214403d805081ef 0x1edc43a80f700a3 0x15e438f40f7807e) (w 0x11f411088810896 0x21ec555811b110a 0x21dc07b83c301b6 0x36e00b8879003a))) (q (q (w 0x3de277868d14f1 0x3c437831d00dd 0x7443b888301b6 0x21ea037c01710f2) (w 0x220c037888101c6 0x5c43c800f10de 0x444028406f81b6 0x7443b833d110a)) (q (w 0xc740d8803f0f6e 0x220c06d800f10de 0x1bc43a801710f2 0x554009887a803b) (w 0x1edc06d801d1366 0x6c5284013807e 0x29144a784870932 0x1b943c087831316)))) (q (q (q (w 0x1ff407c89c9049e 0x21b451483af075a 0x2a241aa80fb13fa 0x21bc311860f09da) (w 0x220c08e8875001e 0x21dc23e801710f2 0x21dc1228013097a 0x131a00dc013097a)) (q (w 0x11e200ec013002e 0xcd455684870d82 0x16cc60a86410bfa 0x16044c5895318a2) (w 0x1c9439183110636 0x14ac4a18a8d1102 0x21e40db887d13fa 0x188c007886f002e))) (q (q (w 0x32e458f403f9106 0x2de430f830d04ce 0x27b42d087790bee 0x2cc43d8aad0fde) (w 0x6440de82b3010a 0x11342c08795077e 0x233c09c88810876 0x21b408681190e4a)) (q (w 0x21bc40f85fd04ca 0x138c4418623001e 0x7401f84f30ffa 0x21e443a87b70026) (w 0x843b44051802e 0x83c147828b055a 0x160440f810d05e6 0xc4436f803280df)))))) (q (q (q (q (q (w 0x266c31e8a2f0f0e 0x1344e1844509ce 0x1bc42887a500b6 0x31442d9886d077e) (w 0x14641ce88810b02 0x21bc0db887110fa 0x1ff44418623001e 0x21e43db803f09e6)) (q (w 0x2214028887b002e 0x220200ec01d10ea 0x220c00e82210146 0x21e43db81b710ea) (w 0x6c007886f002e 0x3841e4886c8037 0x13143db801910a2 0x6c25c800f10de))) (q (q (w 0x7600b88790026 0x40c3b48201113d 0x83c1e4820b041a 0x214440f82f306b6) (w 0x11f433f88850032 0x1ff426287b7036e 0x12e443b801d01ee 0x5c43c80130036)) (q (w 0x76436800f10de 0x741d5899310d9 0x1edc00c88510b26 0x4c00d84b9098a) (w 0x3c437801710f2 0x4e66b86e4801f 0x5e1de85030461 0x31a200cc0ff0b49)))) (q (q (q (w 0xb1a00dc163029a 0x2c6a00ec4690b06 0x13bc3374033868a 0xd5c449403f833e) (w 0x145c288826c809b 0x1be04f827a80a3 0x253204fc2ef0701 0x27c0de815d186a)) (q (w 0x6f440280e100de 0x21441e835709c6 0x1be043805111ce 0x241c17786590e31) (w 0x554695806f0c1e 0x224c08e809b02da 0x146043805111ce 0x22a4037cacf001d))) (q (q (w 0x3062028c90500a2 0x1443e38085107a 0x58418540519126 0x9b4126877302a2) (w 0x20f404a80930122 0x1440418087010a 0x1dcc0848892810f 0x21c0c6818f0296)) (q (w 0x1340288083037a 0x224a026c83d010a 0x241456788a9068e 0x14600780d90f8e) (w 0x2fc4a9857511cd 0x2161968b790ede 0x214483835b1125 0xc3468d890511e6))))) (q (q (q (q (w 0x254028816302ca 0x2160a5804d037a 0x2bc205842b04d9 0x58c0b28259099a) (w 0x2140c48051107a 0x1460a5804d037a 0x14602881031125 0x2b3c3e3817f1125)) (q (w 0x2160288905001e 0x594266840b04d9 0x61c05780bb0856 0x253404982a3031a) (w 0x6f441e80851152 0x216028814b009a 0x202043c6590a39 0x2b404382f9043a))) (q (q (w 0x2b3c4548381070e 0x22a42e987c7120a 0x346c2058905159e 0xa8404a826d0f8e) (w 0x61c266800f01b2 0x2f40b481630316 0x2c0a58051010a 0x2e02681bd107a)) (q (w 0x2bcc4c585cd143d 0x2b3c45440518912 0x21621183908103 0xb22043c3491991) (w 0x159c21386210946 0x47417082e3010e 0x196429283c30692 0x21740a388e6810f)))) (q (q (q (w 0x180c52e409191da 0x1c944c583210996 0x1c9453987eb0a62 0x7440c9844b0a62) (w 0x1fc420288128127 0x4046758093122e 0x2460e881c50122 0xbec48b89f711c5)) (q (w 0x204c4fb88068127 0xbec61b409585f6 0x3434637409b8cb2 0x33aa04fc4c51062) (w 0xd24623892501c2 0x1de40078c950126 0x122438289ed1276 0x20c468687e5013e))) (q (q (w 0x131446f866308fa 0x2a8204fc9d70086 0x88404940a3854a 0x237c446809f0c1e) (w 0x237a04fc4c513ae 0x2b604f82fb069a 0x27c17d86590e71 0xeac19c40b3815a)) (q (w 0x161c64d84dd11da 0x245433288f90432 0x2eaa05dca0b195e 0x35c0a184dd06fe) (w 0xd642c98a0b05f6 0x23e408e80bb10ce 0x2cc0498caf0cca 0x3c0568a0b013e))))))) (q (q (q (q (q (q (w 0x245420288f88177 0x13f447640bd8fe2 0x2f400740bf92b2 0x77c0e281d1012a) (w 0x2b450580b30126 0xcb419080be817b 0xd3c17187f1012a 0x33dc573845501b2)) (q (w 0x282c48a80b30126 0x2ec05680bd1986 0x31b205fc09f05f6 0x101447c80d98cca) (w 0x25422a80710fe2 0x245405f80f901e6 0x330c05980931416 0xbec05d80ad017a))) (q (q (w 0x204a049c00f013e 0x25607080e91646 0x226204fc04311dd 0x2b646f866508b6) (w 0x31b41db82ef1811 0x1994116858716a6 0xbe428740b3897e 0x226417787388177)) (q (w 0x1fc464a8916817b 0x11c444c8b2d0dc2 0x6ac04a840c817f 0x11c444c80ff0fe2) (w 0x226206dc8ed11f2 0x1a143d380db05de 0x1a6c3bc80bf10ce 0x11f4244870f13da)))) (q (q (q (w 0x12e447680d10086 0x2f647c87cd017a 0xb6440985991935 0x23b205fc6cd1332) (w 0x245c4f680bf129e 0x23e446f80bd0cb2 0x3c04987cd015a 0x24c3e680d10d9a)) (q (w 0x1c9416c40bf801e 0x2e7424488131316 0x3444818c330c16 0x13b404a8c6681b7) (w 0x226406880db11da 0x1f344338615017e 0x2f432c891711f2 0x3c04988df015a))) (q (q (w 0x23b465d8812812b 0x2fe23884ed09e6 0xcb41c082a905d5 0x11c45468ba3061a) (w 0x36e17c80d10c46 0x3840868c6711d9 0x36c0cf88130f56 0x226423880d1017e)) (q (w 0x2fe48a8659122e 0x204c47685991131 0x6ac1908405067a 0x245404a80bf0fe2) (w 0x23e405e8659122e 0x24c46f87cd015a 0x9fc5864095801e 0xaac1ef8a0f09d2))))) (q (q (q (q (w 0x26141c4838b060a 0x198c17c82b7045e 0x188c51140ad8b1a 0x205c0cf845c817b) (w 0x183c05e809e817f 0x17bc2d0888f017e 0x9341a582850cd6 0xc141968d471256)) (q (w 0x21344bf40bd861a 0x176205fc6370cd6 0x13b444740db8c46 0xcb405f834701b6) (w 0x5b45d040bf813e 0x38e110866a81b7 0x3de3f3832b0a51 0x38c07b845d1741))) (q (q (w 0x16cc05f80db109a 0x2f419382630bde 0xc34155843b08da 0x198c2c683890716) (w 0x20ea05ecc250972 0x2fe5e981b501a2 0x183c3ff819f01dd 0x223c59e866b017e)) (q (w 0x2fe19f83430682 0x27c06dc0d11581 0xac405f8385061a 0x309425c8663017a) (w 0x2f43638822817b 0x227205ecc250972 0x17d42d9847b00a6 0x1a143cb8bd108da)))) (q (q (q (w 0x1c1434d895310a6 0x2cec068894f0e1e 0x2b42c6866306ca 0x14e05e809f05de) (w 0x25205fc47b1135 0x14e049800f00a6 0x14a071c3d90c59 0x2b405e82ef1936)) (q (w 0x14e04a800f0126 0x22342cd84770fc9 0x14c418866311c2 0x1f0a029c095001e) (w 0x14c3e340bd9936 0x2d4c5b540f78126 0x2f43e787c10672 0x16343f688970f82))) (q (q (w 0x1ba205ec7c1015a 0x166c5848ab1061a 0x12e404f87b905de 0x1ed407b81f7017a) (w 0x14c3d987c1015a 0x254331800f0126 0x16343f687b880a7 0x2b8a05ec7c112d6)) (q (w 0x208c00e40f785f2 0x26ea00ecc491122 0x7447e889d05de 0x7602980950b52) (w 0x11f43f483f302f9 0x217c0fb88e50b36 0x23ec47984b91072 0x198c17787ed1376)))))) (q (q (q (q (q (w 0x2d2a056c0ad0b1a 0x24ec6828495081e 0x122459e8705184e 0x152c307847d100a) (w 0x3ee2a584d71562 0x17d45e8819b01dd 0x341461384370ffe 0x2cc59d860f01f6)) (q (w 0x26ec2a584e3099a 0x22444bd846904a2 0x163400e866306ca 0x14c04980bd015a) (w 0x319a00ec00f012a 0xbbc1a640ad81a2 0x216c0fb817c8167 0x132c38786c90aa2))) (q (q (w 0x2cc25a88d508fa 0x166c47088d90fca 0x7441888d7111a 0x2543318053017a) (w 0x2b200ec093001e 0x235447184f901d2 0x73468c82c9100e 0xbe42c786210a6e)) (q (w 0x317c47140538cc6 0x109c2cc880717ea 0xc84446805311ae 0xbe42c786210326) (w 0x2e8a029c8e10cc6 0xe0c471832d09e6 0x2234104894d02e2 0x198c15b883101a2)))) (q (q (q (w 0x201c17c858f11ae 0x14c3f281d9037e 0x2b4c61940538326 0x1a4c46c89d11316) (w 0x75446b879d0d0a 0x34423b87e503b2 0x24c00e805310b6 0x7243cb405391c2)) (q (w 0x24dc34d8b3d0d0a 0x3444a7847d0e1e 0x29dc49b40958326 0x223c068847d012a) (w 0x14c64d801d0326 0x2c8c3fd409590a6 0x11f449b80e101d2 0x14aa059c85d01a2))) (q (q (w 0x1cd43928b230cd6 0x253c49b898b01c2 0x2f623e82ef06ca 0x344459180e10819) (w 0x23f207dc1931016 0x252c27184f90592 0x1a444e8893b1866 0x3ec07481270d26)) (q (w 0x3440c980bd11e6 0x1a4c30589a2817b 0x3ee0688863126e 0x23c45d18b230cd5) (w 0x384171832d0692 0x2f420e88e501f6 0x2f6177819301a2 0x1fb44dd84b90166))))) (q (q (q (q (w 0x198c0c9809505de 0x25600e80530b1a 0x171c27680d10d01 0x2ce17c8193111e) (w 0x2ca084c4ed0d01 0x261405d82b7064a 0x25400e866305f2 0xa0444e40b380a6)) (q (w 0xbe42c68985056e 0x25405982210cc6 0xd459f405380a6 0x29c418f831304ea) (w 0x29bc61780c701aa 0x183c33f8623067a 0x25623e84ed0212 0x25ac3e18043112e))) (q (q (w 0x1f2410f8c250972 0xbbc3dc40b38f82 0x7402981930166 0x204a029c00f0126) (w 0x1a1407487a70392 0x1a6c3708867126e 0x4244a789170e1e 0x740c980d108fa)) (q (w 0x3c04980530f9a 0x204c06482928167 0x23e40ec81cd0fe2 0x1f3400e81930166) (w 0x2ce007809300a6 0x13f4084c0e101f5 0x240c0c9886703ee 0x2ec1bd87468223)))) (q (q (q (w 0xbbc05988ed0222 0x14c3e688df003a 0x14c44c800f0126 0xf6280803c803b) (w 0x6c4a6837d1a5d 0x1b6630806d0106 0x20e2c183b71815 0x24e2a484cd0a95)) (q (w 0x41c651839907c1 0x160c41a40b3821e 0x3b423e88e68177 0x2d2087c44b14ae) (w 0x13ac2d3898b127e 0x167c2b186d709ca 0x2d623e8299172a 0x4461248a2d183d))) (q (q (w 0x1f3408ccacf1229 0x4e625c8c7c8237 0x253a09dc2dd0959 0x6d407d413f81a2) (w 0x254c23d40fb8f3e 0x53e4bc87d8829b 0xafa0a8c605183d 0x14cc3c441558866)) (q (w 0x229435e87de82bb 0x33020b0c7bb1002 0x10cc1ee827d053a 0x11c44c9856f064a) (w 0x58e10782f30b12 0x10cc4c286470719 0xb844c9856f02c6 0x58e10782f30b12)))))))) (q (q (q (q (q (q (q (w 0xe3425286470c41 0x15bc65c843304c2 0xbcc2c482e11326 0x11f40f24165841e) (w 0x59e4738907101a 0x24920b1c16302c9 0x183c31180310ba2 0x224444c889509da)) (q (w 0x5960b1889d1136 0x223468e80ab18e5 0x59444784b9097a 0x226c44c8893113a) (w 0x2adc22340ab82c6 0x223468e857918e6 0x5962d184b9097a 0x5a62d1857907f5))) (q (q (w 0x20143ff84e31305 0x2b3c57a8887058a 0x223426287b91a3a 0x594447847d02d2) (w 0x2ac449800f0b46 0x58c44c88911136 0x59603788868157 0x225425e8031111d)) (q (w 0x5b60b287b882d7 0x2264449857902d6 0x1ee20b5c1631136 0x5ac44684c500de) (w 0x5ae0b188871136 0x2234447847d02d1 0x131a0b8c4c5097a 0xf0c44d81710922)))) (q (q (q (w 0x5d60b188991126 0x84c52b83ab1719 0x224c0ba888f0307 0x58c44c88911136) (w 0x22720bac0ab01c2 0x61e27184ed1306 0x188c4a1811f15e5 0x24ec2208124823f)) (q (w 0x2bdc0768af30802 0x260c68e835115ea 0x2cf40c3811f113a 0x223425c888f08fa) (w 0x5ac0b887b902ea 0x225444d85a30156 0x58c44888991126 0x28544c887dc8157))) (q (q (w 0x25ec5e4888e81db 0x22540558525096a 0x2ae0b188991126 0x97c0448aa70505) (w 0x1dbc4a9847b111e 0x224462885b30b22 0x226c32c8665113a 0x226444985890812)) (q (w 0x19a208fc0ab02c6 0x96c62884a90c8a 0xedc0078acf0f72 0x47c44380ab0b12) (w 0x4960b1889b1122 0x29e40c987bd0f19 0x266406b81430996 0x1dd43bc807b1352))))) (q (q (q (q (w 0x3c56788210f72 0x35e23e88930b46 0x223c06b806f175d 0x2ac44c889b024a) (w 0x58c08f8891110e 0x496044889a81af 0x22342bc8031111e 0x2264449889501ae)) (q (w 0x35e0b188910156 0x5ae68e8ad50915 0x226a027c04f03f5 0x58c08f888700de) (w 0x18e40d6836e82e3 0x10ec23585db0f2e 0x1f7432f83e90512 0x15424f80270052))) (q (q (w 0x71c07083fd0e82 0x1d5c09a87ff1a82 0x1dbc3bb893b12a6 0x223c5dd860f08fa) (w 0x22741d583b70632 0x1ec20884dd001e 0x168c0b887b9175e 0x226444985891136)) (q (w 0x58c08f88870156 0x30450c402781ae 0x181c3cb816b05a6 0x1cdc3ab855b072a) (w 0x2eec3ba87771352 0x168c44e831915aa 0x18840338657001e 0x22342bc85890432)))) (q (q (q (w 0x2b3c033407b9126 0x5c60078baf0432 0x1ea0bac7511a09 0x221c06b802702e2) (w 0x58c44c80ab023e 0x221c63b889a804f 0x214c08e82fb1452 0x1ee4498899004e)) (q (w 0x2234055c097001d 0x1ee4449802710a6 0x9c4478c9b00f6 0x35e1e8813e80f7) (w 0x31dc443411f9a3a 0x58e08e82fb1452 0x1ee42d1857b0585 0x11f4007885302c6))) (q (q (w 0x2264449807b0086 0x2ac429407b804e 0x47c00741639126 0x326c447811d10a6) (w 0x226c2d18163111a 0x226401388530af6 0x1c4501411f9126 0x322c32c847b03a2)) (q (w 0x221c3c080c118c6 0x7dc63b86d10486 0x1884628800f0b66 0x5a44468587098a) (w 0x10c2d1847d0af6 0x5a444641639126 0x3c63b888701b2 0x2244449804308fa)))))) (q (q (q (q (q (w 0x9c429807b02c6 0x58e08f87b91132 0x1cf436489e71865 0x168c2bd83d10f36) (w 0x224c44d8853001e 0x29ec1cf817482e3 0x311407a86650fae 0x31dc4f98d59110e)) (q (w 0x5c4060800f18c6 0x11c42928c2d1136 0x12f442988991126 0x326c56a811f0f72) (w 0x9c03d8163111e 0x1ec092889080f7 0x223c64d84bd111a 0x9c08f87b902c6))) (q (q (w 0x1eea03dc8931132 0x2bea08fc2f505de 0x1c2c4f68ad10ef2 0x2a440cb87d8824b) (w 0x21ac19686190c46 0x2db457382e30fae 0x40455c87fb193a 0xbd40138471185a)) (q (w 0x3e4683416380f6 0x4d403987fb10b6 0x1dbc3ba89531352 0x49403941719776) (w 0x216c2bb8175873a 0x195c0c3cc6d0c42 0x58c42e817110d6 0xbd42d1802703ba)))) (q (q (q (w 0x2d6c3fd417180f6 0x21ac31183770222 0xbd42d181870cae 0x1882088cc770632) (w 0x2ae419481630a72 0x1e4c496811110ba 0x31dc2d1802702e2 0x44603d82f50632)) (q (w 0x216c3c9839d0e55 0x22ec025807100d2 0x1f640e98d590286 0xbd408880c101a6) (w 0x1ec0138c770f6a 0xf440394111801e 0x58e42a88a30af6 0x1fec1868b611421))) (q (q (w 0x1e041e8812510d6 0x11f41ce826900e6 0x1e045b08c58824b 0xd7c0fe84f9061a) (w 0x49442d880711c6 0x77c3328577069e 0x168c0b1809b1926 0x28340a982c0824b)) (q (w 0xe743aa416388e2 0x5c63f287d90f16 0x54c0b18d471635 0x1e620a9c4710cca) (w 0x2154451871d0eaa 0x54034817102a6 0x50c622813d01e6 0x3040698d5b1a6e))))) (q (q (q (q (w 0x9c2d1800f024a 0x1862092c07b0222 0x1f7c03887210f22 0xd7c21783211a6e) (w 0x161c06c8855001e 0x444013807b024a 0x3fc3aa8788824b 0x7dc09b8ab103b2)) (q (w 0x3643e0800f073a 0x1ed43dd857b0cca 0x168c0138471024a 0x49603d847d0222) (w 0x50430c848d0fad 0x40469b87df15ce 0x7dc56e879a82c7 0x1c740b1800f02e3))) (q (q (w 0x22942bd810109fa 0x9c23888550f76 0x44408f81250b46 0x16421c416380f6) (w 0xe2c35a879f0512 0x34b4186873d11a6 0x235420e8aa3073a 0x77c55c885d11e2)) (q (w 0x2dec11341878aee 0x1ad40ec80ff0f62 0x34b40b8873d0f5a 0x1ed43e081f7073a) (w 0x3c2bb8a93030e 0x58c33280d90c42 0x168c088811f024a 0x446013807b08e2)))) (q (q (q (w 0x1ad45228acb0449 0xcb450887870f06 0x2e043d1838500b2 0x13e43f580ff129a) (w 0x239c23e84a10c1e 0x20343118ab916c6 0x15dc46c800f120e 0x36404d81df069e)) (q (w 0x149423882410cca 0x1663e382f510c2 0x2d9457386190029 0x2032092c1d305ea) (w 0x49407080f916ee 0x58e64187eb08fa 0xe7c00484ff0b29 0x49407e80f3002a))) (q (q (w 0x241c32b82290b8a 0xbd464187eb02c6 0x4960cb867c81fb 0xe7c0a0848d0ee5) (w 0x4943f581d30c32 0x404406890b04da 0x49617a8017185a 0xa6409280fd11cd)) (q (w 0x218402c88a9001e 0x9c03d81110f8e 0x168c4bc800e80b3 0x12d43e1847d0f8e) (w 0x10e207ec0590986 0x3fc35a87b116f6 0x1eec39e866503b2 0x11c40078c770f36))))))) (q (q (q (q (q (q (w 0xe742d187b50af6 0x28a463b811e8223 0x1f1c07e87ad0222 0x12fc4b584c30f6a) (w 0x149403d802700b2 0x21742bc817480b3 0x168c25f84b510b6 0x1de40a882d081fb)) (q (w 0xc6438789ed0d92 0xedc25984dc8223 0x302c3b28014824b 0x161c23583b7035e) (w 0x234047898082a3 0x1a2c3ab809d0bbe 0x4b434986971316 0xe141a3880d0336))) (q (q (w 0x113c0688ac1061a 0x2bf45c087a30f62 0x3640ec80ff11b2 0x218445482ef0cca) (w 0x2b3c08e84711182 0x19940ec80fe811b 0x23e451879d05de 0x1aa204ec2ef01b1)) (q (w 0xe6c1f4804b19a6 0x7dc2bd80d1084a 0x1e642358151114a 0x161c25f809d1156) (w 0x1a4c3568cab011e 0x7dc04b83d103fa 0x34403d84710af6 0x113c1eb8a20811f)))) (q (q (q (w 0xa2442d87930af2 0x764506809d11a6 0x23c42a82ef0cca 0x2b3c238830d0626) (w 0x9c03d808d0b46 0x2a2047c05901a2 0x1e4c43f839d1656 0x188407f885b0aee)) (q (w 0xbbc33281d9013a 0x23c1af885501fa 0x1ec0468acf08e2 0x3c02c80d1004e) (w 0x1fac63b87de811b 0x2a64658632811f 0x23c04b809d0fc9 0x3c23b87eb0fb2))) (q (q (w 0x1ec0138059011a 0x22a404b88a280b3 0x16602c8010811b 0x315c0a0861903d9) (w 0xc5c5b78d450fe2 0x1efc36b836b0ed6 0xbd42388319066e 0x23e48b81010986)) (q (w 0x36626182f51571 0x324c2dd808f115d 0x204c4858c0301b2 0x219c00b8c2d0202) (w 0x2d9c21c40178986 0x1e9c4578b830632 0x12c22a806902a6 0x3564622814301e6))))) (q (q (q (q (w 0x1fc406081d31ab6 0x23b423e870d026e 0x1f3417a84c3002e 0x237c57e8097073a) (w 0x44481800f03ee 0x1dc02a401790ce 0x14cc3f887a71a8a 0x2dbc421405596e2)) (q (w 0x5fc03b80c1065a 0x15440984b11ab6 0x31b432b84dd122e 0x161c48181f705ea) (w 0x2744578319097e 0xb5a02ac011001e 0x1546948069966a 0xc6448181f708fa))) (q (q (w 0x44007809d115e 0x15409288ec80ab 0x219c00b8587097e 0x5e03d802700b2) (w 0x46445780970039 0x9c4338903001e 0xd240e88d1280ab 0x1c341ea87f10cb2)) (q (w 0x240c238847d012a 0xf0c43389091192 0x316202cc8f9003a 0x1c4c3c0892502de) (w 0x245c30784ef0a5a 0x1fc43d380ff0cb2 0x1640c981990346 0xd3c019857d1026)))) (q (q (q (w 0x7dc47c8471003a 0x24544338903001e 0x1bfc3c040338f9a 0x245c19684ed18b2) (w 0xc6447c87e102fe 0x1c9202cc915115e 0x13bc18c8c8d0dfe 0x22bc02c8813011f)) (q (w 0x240c02a87cd0066 0x5c007886711f2 0xce013891500f6 0x1b2c56880b717c9) (w 0x4f202ac6cd13da 0x3043d387f1039e 0x404374843508ee 0x240c0fb811b097a))) (q (q (w 0x23e401988ed10ce 0x5c00789150632 0x166457802700f6 0x237c1db84f10235) (w 0x23b403d800f00b2 0x2e202cc8af0066 0x12c22a83d30756 0x2b9c0a082ed0dde)) (q (w 0x40448a80910a5a 0x25c1ce87cd097a 0x23b402c801d0afa 0x3c0fb88f90066) (w 0x219c481807b002e 0x46c0074033804e 0xcc17788af05ea 0x124c239403380f6)))))) (q (q (q (q (q (w 0x16c37b89990a5e 0x236447386dd0896 0x6dc63b8319172a 0x124c394852e80b3) (w 0x16c37b85591036 0x23bc47081f70896 0x1640db8299120a 0x31dc3e74059801e)) (q (w 0x21a2048c7c7023e 0x1ed404ac855159e 0x3c17782f5004e 0x31dc04f409d80f6) (w 0x19e406240b7801e 0x1b740908999092e 0x241418c8b950db2 0x6dc05b88ff11ce))) (q (q (w 0x2de00780c3019a 0x3c4608c771199 0x266401c80c48173 0x2e5436c86dd0242) (w 0x27c63b831911fe 0xe605c81b7001e 0x239c061cc7711dd 0xcc05c80b70072)) (q (w 0x35a01cc09d001e 0xcc2bd88b10b46 0x27400788a91676 0x34401c807b05de) (w 0xcc04e8091001e 0xe603d800f05ea 0xdc458c802f044d 0x7dc36b86ad172a)))) (q (q (q (w 0x1b8a017c2990af6 0x1e0204ec5870972 0x2443da40b78a5a 0x3c17a8033004e) (w 0x25c3f5409180f6 0x31dc47040b98fca 0x2b3c06540c591b2 0x90a065c08d018a)) (q (w 0x3442d180e30c06 0x22a445881f70af6 0x10941cd8138819b 0xbc129898b0096) (w 0x34448281f70af6 0x3340db8299159e 0x9c04a80cb0b0e 0x1244123800f0066))) (q (q (w 0x1ec17780910072 0x1884322809c805f 0x12e41db8c510952 0x332c3fd40398b0e) (w 0x84c271819f0756 0xe442d8a570a32 0x21a2048c86910c2 0x40427e885b0112)) (q (w 0x218404887b5097a 0xbc019807b004e 0xbc61c807a8123 0x1f1c04487ce812b) (w 0x13f401980950f82 0x1f040c187ce8113 0x13f404484bd0f8e 0xe7423a40898066))))) (q (q (q (q (w 0xe43e0844702d2 0x1f1c2bd87c70b46 0x1ec04481010f9e 0x226048802f0066) (w 0x13cc00780d11745 0x2ac4714095833e 0x13f4171832d012a 0xbc048808919d2)) (q (w 0x2ac403409580f6 0x2242cc84fd012a 0xc5204ac07b0122 0x2034279819f1a56) (w 0x166404a890711b2 0x13f4044811d0066 0x1ec0178ce90122 0x32e065800e812b))) (q (q (w 0x244044803309fa 0x32c0194095812a 0x24401780390112 0x67c279866e8197) (w 0x236440689070896 0x2240fb810881af 0x36604a800f0122 0x67c071c097100d)) (q (w 0x43401c800f01b2 0x244044807b012a 0x21c06b40d9805e 0xe406580d911b2) (w 0x22404a80e1021a 0xbc019807b0122 0xfe074803e8073 0x6a031c0631765)))) (q (q (q (w 0x1cbc186869b18ea 0x2504311824b0c62 0x13432c89070496 0x6ac3d187eb0e32) (w 0x11c40318193036a 0x20341a3805b005e 0xcc2258905007e 0x6e03d803911ce)) (q (w 0x6d4552891b0ca5 0xc9c63487a31702 0x13b4311880f0fd6 0xb9c11f8907040a) (w 0x6c0708b8f19d2 0x241401f880d068e 0x22a447388d90896 0x164017807b08e2))) (q (q (w 0x6e0198afd0072 0xcec62c403f812e 0x1c943c080f10216 0x1b040fb81fd07b2) (w 0x188c229823b0da6 0xc4c30784ed0b46 0x238c068835f063e 0x1f940ea80ff0cb2)) (q (w 0xd7c46283210f3a 0x22d446a88e10b46 0x7dc01f88a311b6 0x1ec23880590036) (w 0x2bf401c802f0066 0x249401a85b48037 0x13b43078a1708f6 0x238c32c8018806b))))))))) (q (q (q (q (q (q (q (w 0x35463781d1006a 0x90c3898781018e 0x11f404f85a30da2 0x7dc46a87c108e2) (w 0x6406288a28033 0x229200ccafd11b2 0x6943a4403f8186 0x2c00a404d89de)) (q (w 0x203407c805d18ae 0x3043d181cf009a 0x1fac18c8ac1086a 0x22a44738c4f120a) (w 0x27a005c44b0f8e 0x64005804d828e 0xcc01780390036 0x62005c02700f6))) (q (q (w 0xbc01c801b009a 0x136013807b0066 0xaf402f826f0e49 0x43c2ec83af0596) (w 0x13b4225847d0672 0x87c31188e70c1e 0x3fc46887ea80b3 0x20342d2847d09de)) (q (w 0x26c67480f90262 0x241402c89070cb2 0x2c02687c711ce 0x9c238801b0032) (w 0xe4017803300f6 0x20340d280b48017 0x26c45487e10632 0x6648283c3098a)))) (q (q (q (w 0xe14070819310c5 0x19641a48ce90d36 0x36c066870f061a 0x643e3813f159e) (w 0x1440a64019920a 0x11f409f80d10e0a 0x137200dc62309da 0xeac00d87c7098a)) (q (w 0x241400c89070672 0xd200cc58711ce 0x1c4c3c080c701aa 0x168c23e86d10486) (w 0xf0c04f81f70af6 0xbc01c800b0032 0x5201ac07b0066 0x1f9c0ca806d0296))) (q (q (w 0x2bcc26581c90182 0x138c335832d0f3e 0x18ec31e82890536 0x10bc62885b30bae) (w 0x1cdc2ae85fb0c0e 0x1d4c3c087751352 0x168c31186d10b22 0x18dc01a803f013e)) (q (w 0x7dc2bd858708e2 0xbc01c800b0032 0x16da01ac07b0066 0x1f0c06d80fb017a) (w 0x33a431080e1098a 0x23c401f809f0cb2 0x7dc2c3801708e2 0xbc01c800b0032))))) (q (q (q (q (w 0xd4013807b0066 0x175c4a68cd0807f 0x314426285b30f5a 0x19641a48c5d0c42) (w 0x744582404d8b0e 0x1343e887f5098a 0xbc019807b08e2 0x1e4421d8c0a809b)) (q (w 0xb8417185d5014a 0x188462885b30c8e 0x1343dd88b3098a 0x90c3a980d101a6) (w 0x15ec2c3847d0da2 0x31dc01f803503ee 0xe400580190b46 0x27c03d8033005e))) (q (q (w 0x297c3c9400b8072 0xb1432c87f70ff6 0x2bd4186886b0e4a 0x36c00d8aef1316) (w 0x137200cc13f01a2 0x29e200dc587139e 0x21543fd88211282 0x278400d86590fc2)) (q (w 0x1ed44c6862118a2 0x5a442d85870032 0x217443485a308fa 0x9c238800b10c2) (w 0xe4017803300f6 0x24fc424400b801e 0x322a00cc5a31266 0x12f408082ed1a62)))) (q (q (q (w 0x121a00dccfd0fd2 0x27b400d88e508fa 0xe740b88d2d0e76 0x229c2d181f70af6) (w 0x6e479885f18ee 0x34c400a80f31915 0x563f48cfd00e2 0x645a287131475)) (q (w 0x544ab8321065a 0x202c23e860f09f2 0x13741a788e50756 0x188447e842f013a) (w 0x235c4b485870136 0x229c0fb857b0036 0x23cc007885f18ee 0xc84054817c802b))) (q (q (w 0x19642c888fc8033 0x643f481d501fe 0xf643568cab0f42 0x543e28d2703fa) (w 0x11c463b85a3114e 0x23cc00781f70af6 0xcc03d88fb10be 0x5601380170016)) (q (w 0x3c4538c7711f5 0x23cc42f801505de 0x1ec00b80330016 0x302c3b3400b804e) (w 0x345c3d0806108da 0xc6416b89d10dae 0xedc25c80790eca 0x160404b80d111ae)))))) (q (q (q (q (q (w 0x215c111401583ee 0x1efc36b86ad06da 0xc642be839d040a 0x1e446b832d05ca) (w 0x40431084fd168a 0x543e282f5097a 0x224400581f70b02 0x1a3c68b401591e6)) (q (w 0x34c621401781a2 0x27d407c87e9168a 0x195447e85331016 0x5c3e282f5052e) (w 0x6610c807f0632 0x1f144b582f50a2a 0x1e8403f8319002e 0x5e46b821908da))) (q (q (w 0x50c405819313c5 0x6e011802901f2 0x64c0e18b731015 0x20e400d8397198e) (w 0x70c0ed401b80ee 0x73c3f4402380ee 0x202c04c8b710162 0xfa400d82890046)) (q (w 0x10bc5ee87a100ee 0x884293801911fa 0x1f144b582f50a2a 0x7dc00b88d70b02) (w 0x1fc18c889111e6 0x5447282190016 0x239410c807f159e 0x339a00bc00b002a)))) (q (q (q (w 0xc6406480198faa 0x108c0fa81488037 0x23f402f86230c1e 0x1c4c3c082210ebe) (w 0xc6426787bf0dde 0x172c03f847d073a 0x8640fb88f5117a 0x5447280170afa)) (q (w 0x239200ac8f30016 0x343425e87e90942 0x1e431180970f8a 0xd340298c4911fa) (w 0x172c00a88a705de 0x23cc44888390016 0x5e23e870c802b 0x124086806b0d85))) (q (q (w 0x27fc620880b0f42 0x349c43f86d70d26 0x235a011c8390f8a 0xa2c5cb80230b16) (w 0x23f418c820f0b02 0x8e03c82f30442 0x349c0d98a1b0529 0x188c47a88bd0f8a)) (q (w 0x9e23e860f0632 0xac06785e50081 0xbc44ce825b12d2 0x5e425787a1004e) (w 0x1e4107858111ae 0x2394179822111fa 0x23cc01183c901c2 0x217c41c88910016))))) (q (q (q (q (w 0xf0c1304027802a 0x23cc01183c9004e 0x2c448801510be 0x8c1d988a68047) (w 0x160400a885f05e6 0x5600788910016 0xafc1f684591369 0x19842c0856d0047)) (q (w 0x1eb2013c00b15f2 0x1eea015c35d0172 0x22c0bd402f811a 0x70400489ad09ae) (w 0x188c0154033807a 0xd64dd802b801e 0x254c094878f0f85 0x1dec3b7869b1276))) (q (q (w 0x17840af8c1f0f62 0x105c27181850b42 0x7c23189ad09ae 0x2406080250052) (w 0xf40e08033005e 0x16cc2df80350cce 0x26ec25a8113004e 0x140708b8515f2)) (q (w 0x3c3118003000e 0x1f0a003c00b0cc2 0x7e47388d5012e 0x8e33081550045) (w 0xeac24d8a590e25 0x7c307847d0ae2 0xc6416e862301c2 0x1c17a82ef005e)))) (q (q (q (w 0x960058581001e 0xa653d89ad0011 0x1a6c1b9812b19f5 0x75c3d884e10dbe) (w 0x97c61080290326 0xc6401284b50ae2 0x198400780e1005e 0xbbc17a800b0b02)) (q (w 0x22012c00705ba 0x20c089803d02b2 0x198423484bf128e 0x22014c003000a) (w 0x92004c4d709aa 0xb7417a800b0052 0x1b5c20d4025800e 0xce3d68789146a))) (q (q (w 0xd614b81b30455 0xd43d1801b0f15 0x35da00dc3190066 0x47c59d879908fa) (w 0x3c558801b0fbe 0xfdc00dc2ef05ea 0x11a425f80830226 0x1c17a80250056)) (q (w 0x38400585810cc2 0x62003c003000a 0x221c0078c630632 0x224c2e583c3003a) (w 0x289200cc00b0fba 0xb5c56886cd0142 0x7dc19080d313d2 0xbfc04b8052804b))))))) (q (q (q (q (q (q (w 0x3c10c85cb0f72 0xce23483b48057 0x15143ee84590011 0x2b54610802502ae) (w 0x4cc0978033111a 0x302401186210056 0x19840038893001e 0x864001800b0b02)) (q (w 0x11f44b940078022 0x279201ac01110ba 0x4343fd8337033a 0x21540688319006a) (w 0xbd417782f30f6a 0x1c008800f01c2 0x17dc15d8854806b 0x53c3ec85a10352))) (q (q (w 0x11bc27185470012 0x49c11e89250326 0x1c3c382869b1276 0x344039860f08fa) (w 0x21843da885b10ba 0x9c25a85bf0aa2 0xd45c28af91376 0x3842c08661001e)) (q (w 0x2c00380110006 0x3dc10d88868013 0x3c08b8d1d096a 0x4400488530dea) (w 0xc002800b000e 0xc1a9800a8007 0x2be44dd89a0800b 0x88443582f3041e)))) (q (q (q (w 0xc00580078b02 0x25c3e84009800a 0xe6483803591c6 0x1b343fa847d07c5) (w 0x265c16b802911e2 0x34404b831911c6 0xbbc16e87d11166 0x7dc11085cb05ea)) (q (w 0x26ec01a4029801e 0x444838029170a 0x1400780090442 0xb7a001c00b0006) (w 0x744598319158e 0x1f4440b80d1012e 0x280c55a81f711e2 0x8840088907109e))) (q (q (w 0x3c00185cb000e 0xe443540058016 0x2c00283528013 0xa629d8bd6800b) (w 0xa2011c0450045 0xac429402988c6 0x1554267403585f2 0xbfc18c81110062)) (q (w 0x22540078d1d02d6 0x221c56a847d1126 0xe60b680108063 0x138c2fb81810051) (w 0x2b42d083890ec2 0x285415b82110b7e 0x1f74429856d0ae2 0x2be405180970046))))) (q (q (q (q (w 0x14c0e68035001e 0x11f400886230072 0x3842e5888f022a 0x198441180050006) (w 0x224c00a800b0b02 0x67451740298f72 0x41418c87ff1142 0x4401a8761110e)) (q (w 0x12d43108c9d001e 0x18dc00187b90052 0x2c2c08661000a 0x55a014c893002a) (w 0x3d42858c2108b2 0x240402283990066 0x130c5c28133025e 0x160441180290dea))) (q (q (w 0x54001800b0cc2 0x22dc5588ac08053 0x3c0818d1b02c2 0x79c0e5801a8067) (w 0xcc1cc81130dfa 0x198407082510a86 0x11a417982ef05ea 0x1d8a00dc0450782)) (q (w 0x138c0708759015a 0x1a6c09187ae8067 0x2a44558877b066e 0x58445b85a1183e) (w 0x1f405381d718d6 0xea40c983e90096 0x40c29183f10126 0xf04234801b0066)))) (q (q (q (w 0x1984007863701c2 0x11417982ef05ea 0x25c380401b8c46 0xedc3b986fd0ec6) (w 0x1142df801b020e 0x186c2b8856f0022 0x160400780050006 0xb7417982f50016)) (q (w 0x199c5bb87ba8037 0x1c3408187ad0f5e 0x1ed43e3896b0ec6 0x2152019c47d01c2) (w 0xa34403402f805e 0x18dc0b38b770ff6 0x2524406403988fa 0x34423e828d0172))) (q (q (w 0x1fec35e87d8807b 0xbc0298667007a 0xe64dd85cb0072 0x316c380828d0ee5) (w 0x38401980390206 0x2172019c4b51376 0x81410a8033003e 0x12d413083610ae2)) (q (w 0x2be44dd80110046 0xa4007801b170a 0x2c2c08003000a 0x2b3c0174003802a) (w 0x203200dcb23000b 0x6c01c80e901c6 0x7c4d082050022 0x8842ee83c90012)))))) (q (q (q (q (q (w 0xc2cb8af9096a 0x160400a800f1376 0x1efc3c0401b8016 0x199c3dd83190c7a) (w 0x1c342be839d0f5a 0x11f400d87c712d6 0xb8c196801f0c1e 0x17741e480090c46)) (q (w 0x165c57c84b50442 0x16cc008800f1376 0x2c0018b65004e 0x3044382401b802a) (w 0x216c30780d100e6 0x6c42e87b510c2 0x9c19686230b66 0xf245b282e30012))) (q (q (w 0x8844dd8011096a 0x3c001859715f2 0x1200dc00b002a 0xbcc008800f05de) (w 0x5400585970036 0x7e18c87d4800b 0x7dc23e80d100d1 0x2a0c27180ee8047)) (q (w 0x33742a585430326 0x183c01183210fbe 0x3c0378b3b10aa 0x12fc00884690a4e) (w 0x3c040800b0cc2 0xc6403440238022 0x22cc0fb80d108fa 0x8c003890711e2)))) (q (q (q (w 0x3c00280110442 0xbcc177800b002a 0x38c3fd40058036 0x8e0ce89b6800f) (w 0x2401180071019 0xbc271831901a2 0x444d284ab1356 0x165c00284b50b76)) (q (w 0x160400a800f0006 0x6c17982ef0016 0x19407380ae800b 0x11bc2fa85f7193a) (w 0x64c3c482890f86 0xdb43b5836b026a 0xc643df86d70f02 0x1f1c2be839d001e))) (q (q (w 0x1ebc19b82f30f6a 0x160400a86610b2e 0x1e00d811f0016 0x9e211805f0291) (w 0x183c3af81f5099e 0x1c4d587c308fa 0x1f2410f85cb0c46 0x1e0438986ef03ee)) (q (w 0x47c00883190f7e 0x1f1c007839d0afa 0x5400185970f6a 0x1e00d82f30016) (w 0xa6049876d0a95 0xa42b981d702b9 0xb5c4d28ab10f86 0x1f042348527003e))))) (q (q (q (q (w 0x8843e8800712d6 0x47c0fb80110632 0x165c00287b50f8e 0x54330800f0006) (w 0x1600d82f30016 0xf0c00e81650021 0x5400580050b96 0x223c0188010800f)) (q (w 0xc6427180228037 0x26ac03387ff0956 0x25c68e801b096a 0xd4443888d001e) (w 0xc1a98893023a 0x1400380150016 0xc64135804e8037 0x3c44a8889110e))) (q (q (w 0x1e5a00fc60f0c46 0xaac3ee846f034e 0x64c1c4838b0b3a 0x5143ee40239046) (w 0x11c682899109a6 0x1164231853b0a6a 0x3b2014c2b71046 0x17d42fb85c10b42)) (q (w 0x7ac01440319046 0xadc01180310a82 0x1b243508953003e 0x1c3c38286df0d36) (w 0x223c311847d00e6 0x2be41a98d190022 0x347404b88530036 0x223408e8893001e)))) (q (q (q (w 0x16043308005000e 0x9a003c0150016 0x7d43898781005a 0xe742be81370f7e) (w 0x183c23e862303ee 0x135426b8d048037 0x11a4293801917f6 0x227437a88530cc2)) (q (w 0x1ee426180110442 0x540058005000e 0x118c26b8bfa8033 0x223c3a8890b1a0a) (w 0x2b54012801b0fba 0x4418c8019111a 0x8840078887113a 0x1bd42618c9310a6))) (w 0x225444980070f72 0x198400180051112 0x2c2c085cb002a 0x7)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1106912743459423043588),(1,96),(4,9371846801739104632885),(5,240),(6,905324691513958536),(7,52),(9,520014597561169297226174254207406032142401),(11,37782658497113354351747101),(14,12952928328),(16,8560118009301034123397),(21,8892163909524826923049),(23,7379562412981453586485),(27,12886237208),(33,1015895),(41,132504104075336),(42,1391669466240720932),(43,38387896309796548133765151),(55,8389140505),(65,8892303539258976182405),(66,4259907860301326890323225301652524402358190152),(71,309515538777350537316361642015),(75,454903698095939609),(79,1753212),(82,13356032097),(85,55530236485657),(89,4706053883131596377779641322233988),(91,1724935838666137636),(93,132504641364054),(95,14094132197272649998423),(109,68723503702041),(110,7895661374393951789081),(111,29319919442325929816432660),(143,101717107015704),(157,7969961822626478743719),(173,1157557610956333153),(185,21104029996758604041551461050617159702),(187,7047381403118297317523),(191,104465886863513),(244,77380624270589716464893976),(247,3791270980256866074892179605736156909049053225),(255,1585336894332985417),(257,11544076420),(271,548888),(272,2089201),(291,876630),(293,1585336894333050960),(320,72846340898413895499514025),(325,968375087236694163),(364,1585336894332592153),(385,33854018477709390057422892),(412,4686035998007800414261),(423,106115154305177),(425,16174727294),(432,127557711757475),(433,186923755315251),(442,1144000075715461156),(444,633883637721715633571864240285),(460,896305396087570564),(479,127557778727047),(484,12282306710),(498,115457101809206639326847023),(514,4686035998005518393373),(516,140751985451177),(521,977382285551911065),(526,963862685005815845),(528,968375087236718751),(529,945889557857643590370040889423),(531,77379812753510446111588504),(535,127556839202951),(562,140203907678305),(571,8389042205),(573,14093884498193632993367),(578,8376949636931509700628817631166468),(592,563017029469511709),(620,824242854582845526),(653,3726679203735734452297),(659,118761216139465),(662,1878058225996734500),(679,1585320400047841297),(680,117661167444137),(716,118210453495967),(748,4612235510914549940284),(757,4706048917467094989541549265698949),(791,77380144655277889709908113),(800,1720444884026638398),(805,633883637574105654933947916441),(821,1144031963700273247),(868,3547445),(882,7748194942241508022840100198555692),(895,15385147562956551528489),(912,864771401797632064),(920,1878069768117198884),(921,309521886043808464727020372004),(923,3449189),(940,963850593599782998),(943,99135754523020228232028167),(944,100065357119620),(946,972895730301067411),(958,3137877),(1015,4612235516962333671497),(1032,11363649245956354228265),(1044,4095501482570561929220),(1074,1387177408666705956),(1110,2150098845719447346883892655210500),(1181,3383639),(1191,22817726484),(1193,3383679),(1194,3137917),(1221,3416405),(1225,127556637876393),(1230,100616656593043),(1232,72846340898422691659702438),(1234,118761685852310),(1236,3449173),(1239,194071789084745),(1252,828762948294140054),(1259,119307279974472),(1263,65288783377167763232702612),(1270,3514709),(1271,16175186017),(1281,1143998428126150782),(1289,633898145016018457555637633181),(1298,107598124629397786098835497),(1313,711652310518341665),(1335,38388006990268139364401184),(1346,89464348029142593159110694),(1348,4686035998007800414273),(1366,186923755389001),(1376,68723503702036),(1378,139651399532613),(1383,68723839246361),(1399,864783495820804121),(1409,229256563556412),(1412,633898145016036472505312231584),(1413,141295700902000),(1429,756683907134595081),(1435,22818627666),(1436,306262368525123592),(1448,105564323971112),(1468,208915733127228),(1495,12416524312),(1521,972895730502393991),(1525,8892303539258976182408),(1527,17114734814),(1528,309521885896220983196318539817),(1530,4686035998005988163615),(1541,8560262142083443769477),(1542,8560262142083645120710),(1559,35666890770368059538669590),(1564,7932928714642126192737),(1576,15973810273),(1580,14093884498192559169598),(1606,1585320401457127455),(1610,1711437685778194461),(1619,193524851810398),(1628,101167352062102),(1632,100616656683144),(1664,4686035998006323879967),(1666,119860593524918),(1670,8892199938872273248409),(1671,229254953058377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1465857 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x18243ba87371449 0x15418c82cf16f2 0x3c17d81f7110e 0x2c2c086210056) (w 0x16449839d0afa 0x254c2f685b3017d 0x121c3f787050b42 0x1e311839d08fa)) (q (w 0x223c25e80ab0f71 0x10ec28d40119126 0x4423e84ed000e 0x224c0058581000a) (w 0x13b428d40058006 0x154167400788fa 0x182c00781f70632 0x3a008c8930afa))) (q (q (w 0x27b43bc86310632 0x198c4438011090e 0xe740058623000a 0x1600583531126) (w 0x3040a184bd111d 0x123c03a81c308fa 0x153c4d48797155a 0x18c43ff87250eea)) (q (w 0x188c18c8d011606 0x1f72008c00f073a 0x1704447864b0942 0xadc4f784bd001e) (w 0x4444386630812 0x1ee45d783530c46 0x224c41180030016 0xde2008c00510a6)))) (q (q (q (w 0x18c43ff87dd061a 0x1c943bc82d9192a 0x344247898b13da 0xd4c0078623073a) (w 0x208c005866305f2 0x4400288531126 0x1bc00840058006 0x3412002c005110e)) (q (w 0x5ca008c45708be 0x26943ff843b01c2 0x13241f88511181a 0x561db88951112) (w 0x12b401d81050ec1 0x2fac04185270a42 0x14942c080150022 0x172c00e88870006))) (q (q (w 0x12e4110889d076e 0x2c002888d111e 0x223c25c83b70952 0x2a2200ac005111a) (w 0x108c00940198756 0x27b449d89530ef2 0x188c23e84870e0a 0xe6c009c60f09da)) (q (w 0x2274008889307c2 0x74443801517de 0xc002888d0b96 0x221c00c800b0b02) (w 0x2fbc44e85cb003a 0x2c0028003002a 0x39407588288033 0x6dc61783a314de))))) (q (q (q (q (w 0x1ee423e8a890026 0x74443888d098a 0x21200dc60f09da 0x92c391893b12a6) (w 0xeac1d08c0d0876 0x225423e8a890026 0x183c276888d1126 0x6426483f10027)) (q (w 0x16045f7889d0036 0x1400e88871126 0x54001800b0b96 0x884293851c8033) (w 0x7e00185250016 0x6e00d84651139 0x224c2c08011003e 0x2c2e58005111a))) (q (q (w 0x6400a84910006 0x224c2c0801a8023 0xc00585cb000a 0x4c44e4019802a) (w 0x13241f880190442 0x7444380150022 0x2c2c085cb000a 0x80a002c89b0006)) (q (w 0xab40068cc10bd6 0x32e402283b707ba 0x104c2b882811342 0x14179820f0c42) (w 0x11ea006c00b0b02 0x22cc452894f0efa 0x1e02008cacf01a2 0x7dc23d83190e62)))) (q (q (q (w 0x1f443e187bb0027 0x7400887b50f8e 0x14942e584270786 0x16cc110800d001e) (w 0x160404f800318a2 0x4c4eb40158016 0x216c46c88a311c6 0x239c1b188108033)) (q (w 0x254c4d4847b10ba 0x1dec3b787750d92 0x22b200dc31916f2 0x1543af8a8510ca) (w 0x15f40fb86ad0dde 0x2b14478886b1606 0x35400d89071222 0x7618c8ac1018e))) (q (q (w 0x15f40fb80b708f5 0x22cc42a88a9114a 0x47410f8019003a 0x1fac68787808033) (w 0x188c250847b08fa 0x202420287e6803b 0x5c435401d803a 0x7448381e911e2)) (q (w 0x64029834f1a1a 0x47426289a1040a 0x3c2e58621002a 0x16cc110800d000a) (w 0x2c2c0800318a2 0x4c08f4017813e 0xbd43da87c70f86 0xbbc17a80110fa2)))))) (q (q (q (q (q (w 0x5c26283608027 0x27c0098621002a 0x8840068005001e 0x16040018c510b66) (w 0x329c50940138016 0x101429687ad0e4a 0x1ebc2be81f709e6 0x2caa00ac7b50f8e)) (q (w 0xe743ec8b390c5e 0x37a00bc0d1012e 0x5c430880d09e6 0x11dc1868b090326) (w 0x166400a80d101b6 0x7ba00ac5cb00a6 0x2a140ff88650b56 0x1545f887331352))) (q (q (w 0xe743ba86ad0e4a 0x2de437f857d03ee 0x87c3da87c70f82 0x540178acf0632) (w 0x8140f880090c46 0x188425c84bd1342 0x1604002800f0006 0x91c0058221001a)) (q (w 0x4ea00ac0130922 0x5e0028003014a 0x245bc89550c81 0x12ac17484e3065a) (w 0x2fd43d740198632 0x290c18c8009159e 0xedc0178019021a 0xbbc30d80170ae2)))) (q (q (q (w 0x14007801505ea 0x31442d98221001a 0x4c00585810006 0x188400b85708013) (w 0x2c2c084b9076e 0x12f431040158026 0x238404b87cf05ea 0x244828869002a)) (q (w 0x1604002800f0026 0x3a004c00d0016 0x2c0048663005e 0x3610c83c3023a) (w 0xe62009c5510009 0x264c1df85e70042 0xc005858118a2 0x14179828b0012))) (q (q (w 0x21545a88013002b 0x198c41383c3001a 0x302a006c00b0012 0x1d945f1872102b6) (w 0xc2c084b9076e 0x2c0048663000a 0x2c4f78002802f 0x16cc008800e8033)) (q (w 0x5c45886550032 0x24331800d1146 0xf82006c0030016 0x1e041d5898b166e) (w 0x3c23e847b0672 0x314445285b30bca 0x1eec2c084c5002e 0x198c4588003001a))))) (q (q (q (q (w 0x18c200bc00b0012 0x316423d83e50606 0x1c144f689530ef2 0x10f43f78aad0b5a) (w 0x13b4307800708fa 0x40461c40078c46 0x228c00388a50033 0x3408f87bb002e)) (q (w 0xc2e588a91162 0x2c0048663000a 0xbd400c8002800f 0x26bc646400d800a) (w 0xcb4335880900ae 0x188c17282e101f2 0x3c2d9801a802f 0x160400b820f18a2))) (q (q (w 0x1c00580090caa 0x34001800505ea 0x5e00688e711aa 0x4c46a80dd10b9) (w 0xd8a009c8e70f86 0x1543ba82cf1352 0x3c18c81f70c62 0x2bbc3da40198afa)) (q (w 0x2c00486630032 0x1eba00cc623000e 0x3c6808acf0842 0x1c002800305e6) (w 0x6403787c68037 0x1c00b80130036 0x4c03787c08027 0x2412009c007002e)))) (q (q (q (w 0x23bc00687cf0156 0x83c00a401791c2 0x212c477801710d2 0x10c009c0050026) (w 0x545678006802b 0x3540008484802f 0x18c456083af0ede 0x172c00b821f1512)) (q (w 0x188c00984ed0016 0x5418c80031a02 0x1e043724001800e 0x216c12786ff0832) (w 0xf244e48a890bb2 0x172c3e082f501f2 0x4c30784ed000a 0x236418c86230016))) (q (q (w 0x1c6808001100e 0x1c5678003002a 0x5fa000c00f002a 0x202426c813d02ee) (w 0x2692009c7c30eb2 0x107416b40158166 0x1d64009899d0182 0x1b244a9847b0f86)) (q (w 0xc64318877b0ede 0x185400386231a02 0x542d9800f085e 0x31442f28663006e) (w 0x400486130006 0x27c0058581000a 0x184c0008005002a 0x16040018c510bca))))))) (q (q (q (w 0x2c0048663006e 0x1f0c07c88088027 0x294680833905ca 0x20c605809f0756) (w 0x400380050026 0x179400786130c2a 0x2c2c0800318a2 0x4404f40078012)) (q (w 0x20c05d80b28023 0x1c0088491134a 0x314400785b30bca 0xc2c080010c26) (w 0x2432a8663000a 0x1bc58540018016 0x195400088b30b96 0x1e00580090cc6))) (q (q (w 0x205c06080f913bd 0x7dc0478ac106ea 0x3e23e800f0632 0x83c1e480211405) (w 0x23c42f3800f10d6 0x1f4417a800d18a2 0x2c2c2c08005000e 0x22cc48380030b96)) (w 0x2433186550002 0x486130016 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h42 h44 h46 h64 h115 h122 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1905,(R u57 Z2923 57)⟩,⟨⟨Z191,(R Z4046 u90 90),Z191,Z191⟩,(R u85 Z1167 85),(R u57 (R u42 Z2074 42) 57),Z3335⟩,⟨⟨Z548,(R Z4143 u114 114),Z548,Z548⟩,Z1447,Z2412,Z3680⟩,⟨Z762,Z1653,(R u124 (R u115 Z2678 115) 124),Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3985 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1012,(R u37 Z1971 37),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z386,Z4066,Z386,Z386⟩,Z1215,Z2201,Z3458⟩,⟨Z576,Z1519,Z2432,Z3756⟩,⟨Z785,(R u42 Z1729 42),Z2753,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),Z2019,(R Z3235 u64 64)⟩,⟨⟨Z459,(R Z4087 u114 114),Z459,Z459⟩,Z1231,Z2267,Z3525⟩,⟨Z616,Z1582,Z2479,Z3811⟩,⟨Z807,Z1813,(R u115 Z2839 115),Z3928⟩⟩,⟨⟨⟨Z174,(R Z4026 u114 114),Z174,Z174⟩,(R u85 Z1108 85),Z2050,(R u124 Z3307 124)⟩,⟨⟨Z512,(R Z4112 u126 126),Z512,Z512⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2381 u106 106) u126 126),Z3620⟩,⟨Z717,Z1603,(R Z2566 u58 58),Z3835⟩,⟨Z823,Z1865,Z2889,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨Z290,(R Z4051 u27 27),Z290,Z290⟩,Z1182,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3341⟩,⟨⟨Z555,Z4154,Z555,Z555⟩,(R u85 Z1487 85),Z2416,Z3710⟩,⟨Z772,Z1657,(R u124 (R u115 Z2682 115) 124),Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,(R u101 Z1985 101),(R u57 Z3117 57)⟩,⟨⟨Z400,(R Z4071 u114 114),Z400,Z400⟩,Z1219,(R (R Z2217 u105 105) u123 123),Z3501⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1548 u90 90) u126 126),(R (R Z2457 u44 44) u46 46),Z3761⟩,⟨Z789,(R (R Z1763 u106 106) u114 114),Z2768,(R Z3916 u126 126)⟩⟩,⟨⟨⟨Z139,(R Z4013 u126 126),Z139,Z139⟩,(R u85 Z1069 85),Z2025,Z3247⟩,⟨⟨Z471,Z4095,Z471,Z471⟩,Z1293,Z2276,Z3566⟩,⟨(R Z643 u5 5),Z1586,Z2486,Z3821⟩,⟨Z811,Z1825,Z2856,Z3934⟩⟩,⟨⟨⟨Z178,(R Z4032 u126 126),Z178,Z178⟩,(R u21 Z1130 21),Z2054,(R Z3314 u126 126)⟩,⟨⟨Z519,Z4127,Z519,Z519⟩,(R (R Z1393 u89 89) u123 123),Z2386,Z3645⟩,⟨Z721,(R Z1627 u28 28),(R u115 Z2630 115),Z3861⟩,⟨(R u21 (R u1 Z842 1) 21),Z1870,Z2902,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z972 115),(R u101 Z1937 101),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨Z331,(R Z4056 u27 27),Z331,Z331⟩,Z1193,Z2170,Z3432⟩,⟨⟨Z559,Z4160,Z559,Z559⟩,Z1504,Z2421,Z3716⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),Z2692,Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u101 Z1995 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z404,(R Z4077 u126 126),Z404,Z404⟩,Z1223,(R (R Z2222 u105 105) u123 123),Z3512⟩,⟨Z598,Z1557,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3774⟩,⟨Z793,(R Z1788 u51 51),(R (R Z2804 u114 114) u126 126),Z3920⟩⟩,⟨⟨⟨Z151,(R Z4017 u90 90),Z151,Z151⟩,(R u21 Z1078 21),Z2031,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u42 Z475 42),Z4101,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3598⟩,⟨Z651,Z1591,Z2548,Z3826⟩,⟨Z815,(R Z1840 u44 44),Z2865,Z3939⟩⟩,⟨⟨⟨Z182,(R Z4036 u90 90),Z182,Z182⟩,(R u21 Z1140 21),Z2058,Z3320⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,Z1428,Z2390,Z3654⟩,⟨Z748,(R (R Z1631 u28 28) u64 64),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3874⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),Z2908,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R u37 Z1959 37),(R u124 (R u122 Z3093 122) 124)⟩,⟨⟨(R Z352 u69 69),(R Z4061 u27 27),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1200,(R Z2193 u44 44),Z3437⟩,⟨⟨Z563,(R Z4167 u126 126),Z563,Z563⟩,Z1513,Z2427,Z3722⟩,⟨Z781,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3903⟩⟩,⟨⟨⟨Z113,Z4000,Z113,Z113⟩,(R u21 Z1057 21),(R u101 Z2000 101),Z3231⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,(R u124 Z2257 124),Z3519⟩,⟨Z612,Z1573,Z2471,Z3780⟩,⟨Z797,Z1800,Z2816,(R Z3924 u27 27)⟩⟩,⟨⟨⟨Z160,Z4021,Z160,Z160⟩,(R u85 Z1104 85),Z2045,(R u124 Z3297 124)⟩,⟨⟨Z486,(R Z4106 u114 114),Z486,Z486⟩,Z1372,(R (R Z2376 u106 106) u126 126),Z3616⟩,⟨(R Z694 u46 46),Z1597,Z2560,Z3830⟩,⟨Z819,Z1849,Z2882,Z3943⟩⟩,⟨⟨⟨Z186,(R Z4041 u90 90),Z186,Z186⟩,(R u85 Z1156 85),Z2062,Z3327⟩,⟨⟨Z544,Z4137,Z544,Z544⟩,(R u124 Z1438 124),Z2401,Z3663⟩,⟨Z756,Z1641,Z2659,Z3878⟩,⟨Z899,(R u101 Z1896 101),(R u57 Z2919 57),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z934 u90 90) u114 114),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z284,(R (R Z4048 u90 90) u126 126),Z284,Z284⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3337⟩,⟨⟨Z550,(R Z4144 u114 114),Z550,Z550⟩,(R u21 Z1449 21),Z2413,Z3694⟩,⟨Z763,Z1654,(R u115 Z2679 115),Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1013 u28 28),(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨⟨Z388,Z4067,Z388,Z388⟩,Z1216,Z2203,Z3467⟩,⟨(R Z586 u28 28),Z1521,Z2434,Z3758⟩,⟨Z786,(R u42 Z1732 42),Z2764,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),Z2021,(R Z3236 u64 64)⟩,⟨⟨Z462,(R Z4088 u114 114),Z462,Z462⟩,(R u57 Z1242 57),(R u124 Z2268 124),Z3560⟩,⟨Z617,Z1583,Z2482,Z3813⟩,⟨Z808,Z1818,Z2840,Z3930⟩⟩,⟨⟨⟨Z175,Z4028,Z175,Z175⟩,(R u85 Z1111 85),Z2051,(R u124 Z3308 124)⟩,⟨⟨Z513,Z4113,Z513,Z513⟩,(R (R Z1390 u89 89) u123 123),Z2382,Z3632⟩,⟨Z718,Z1605,(R Z2567 u58 58),Z3837⟩,⟨Z824,Z1867,Z2891,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z969 115),(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨Z291,(R Z4052 u27 27),Z291,Z291⟩,Z1187,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3395⟩,⟨⟨Z556,Z4155,Z556,Z556⟩,(R (R Z1496 u89 89) u125 125),Z2417,Z3712⟩,⟨Z773,Z1658,(R u115 Z2683 115),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u101 Z1986 101),Z3167⟩,⟨⟨Z401,Z4073,Z401,Z401⟩,Z1220,(R (R Z2219 u105 105) u123 123),Z3508⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1551 u90 90) u126 126),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3762⟩,⟨Z790,Z1765,Z2770,Z3917⟩⟩,⟨⟨⟨Z141,(R Z4014 u126 126),Z141,Z141⟩,(R u85 Z1073 85),Z2028,Z3257⟩,⟨⟨(R u42 Z472 42),Z4096,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1294,(R Z2299 u46 46),Z3568⟩,⟨Z645,Z1587,Z2487,Z3823⟩,⟨Z812,Z1830,Z2859,Z3935⟩⟩,⟨⟨⟨Z179,Z4033,Z179,Z179⟩,(R u21 Z1131 21),Z2055,Z3317⟩,⟨⟨Z521,Z4128,Z521,Z521⟩,Z1425,Z2387,Z3651⟩,⟨Z723,(R (R Z1628 u28 28) u64 64),(R u115 Z2639 115),Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2905,(R Z3953 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3977,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u115 Z980 115),(R u101 Z1938 101),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨Z334,(R (R Z4057 u27 27) u114 114),Z334,Z334⟩,Z1195,Z2188,Z3433⟩,⟨⟨Z560,Z4161,Z560,Z560⟩,Z1507,Z2424,Z3718⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u124 Z2693 124),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u101 Z1996 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z405,Z4078,Z405,Z405⟩,Z1224,Z2254,Z3514⟩,⟨Z599,Z1561,Z2464,Z3775⟩,⟨Z794,Z1796,Z2806,Z3921⟩⟩,⟨⟨⟨Z155,(R Z4018 u27 27),Z155,Z155⟩,(R u21 Z1080 21),Z2034,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u42 Z478 42),Z4102,(R u42 Z478 42),(R u42 Z478 42)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2325 u105 105) u125 125),Z3610⟩,⟨(R Z670 u69 69),Z1592,Z2553,Z3827⟩,⟨Z816,(R Z1842 u44 44),Z2875,Z3940⟩⟩,⟨⟨⟨Z183,(R Z4037 u90 90),Z183,Z183⟩,(R u21 Z1143 21),Z2059,Z3321⟩,⟨⟨Z541,(R Z4133 u114 114),Z541,Z541⟩,(R u124 Z1429 124),Z2392,Z3656⟩,⟨Z749,(R (R Z1632 u28 28) u64 64),(R (R u115 Z2645 115) u123 123),Z3875⟩,⟨Z883,(R u101 Z1892 101),Z2909,(R Z3959 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1001,(R u37 Z1960 37),(R u124 (R u122 Z3094 122) 124)⟩,⟨⟨Z353,(R (R Z4063 u27 27) u126 126),Z353,Z353⟩,Z1201,(R Z2194 u44 44),Z3439⟩,⟨Z564,Z1515,Z2428,Z3724⟩,⟨Z782,Z1712,(R u37 (R u21 Z2720 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4001 u114 114),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,Z2258,Z3521⟩,⟨Z613,(R Z1574 u27 27),Z2472,Z3782⟩,⟨Z804,(R u115 Z1801 115),(R Z2829 u51 51),Z3925⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,(R u85 Z1105 85),Z2046,Z3298⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,Z1373,(R (R Z2378 u106 106) u126 126),Z3617⟩,⟨Z701,Z1598,(R Z2562 u58 58),Z3831⟩,⟨Z820,Z1851,(R Z2883 u64 64),(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z187,(R (R Z4042 u90 90) u114 114),Z187,Z187⟩,(R u85 Z1157 85),Z2063,Z3328⟩,⟨⟨Z545,(R Z4139 u126 126),Z545,Z545⟩,(R u124 Z1439 124),Z2408,Z3665⟩,⟨Z757,Z1642,Z2660,Z3879⟩,⟨Z901,(R u101 Z1898 101),(R u57 Z2920 57),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨Z287,(R Z4049 u90 90),Z287,Z287⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3339⟩,⟨⟨Z551,(R (R Z4146 u114 114) u126 126),Z551,Z551⟩,(R u85 Z1475 85),Z2414,Z3707⟩,⟨Z768,Z1655,(R u115 Z2680 115),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3987,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1014 u28 28),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨⟨Z391,Z4069,Z391,Z391⟩,Z1217,Z2205,Z3495⟩,⟨(R Z587 u44 44),Z1529,Z2435,Z3759⟩,⟨Z787,Z1735,Z2765,Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z2022,Z3245⟩,⟨⟨(R u42 Z463 42),Z4093,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u57 Z1245 57),(R u124 Z2269 124),Z3563⟩,⟨Z618,Z1584,Z2484,Z3817⟩,⟨Z809,Z1821,(R u115 Z2849 115),Z3931⟩⟩,⟨⟨⟨Z176,Z4029,Z176,Z176⟩,(R u85 Z1112 85),Z2052,(R u124 Z3309 124)⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,(R (R Z1391 u89 89) u123 123),Z2383,Z3635⟩,⟨Z719,Z1606,(R u115 Z2626 115),Z3840⟩,⟨Z830,Z1868,Z2893,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3973 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z305,(R Z4053 u27 27),Z305,Z305⟩,Z1189,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3412⟩,⟨⟨Z557,(R Z4158 u126 126),Z557,Z557⟩,Z1500,Z2418,Z3713⟩,⟨Z774,Z1659,(R u124 Z2690 124),Z3897⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1036,(R u101 Z1987 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z402,Z4074,Z402,Z402⟩,Z1221,(R (R Z2220 u105 105) u123 123),Z3509⟩,⟨(R (R Z591 u28 28) u44 44),Z1553,(R (R Z2459 u46 46) u64 64),Z3763⟩,⟨Z791,Z1770,Z2771,Z3918⟩⟩,⟨⟨⟨Z149,Z4015,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),Z2029,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z473,(R Z4099 u126 126),Z473,Z473⟩,Z1305,(R u101 Z2304 101),Z3569⟩,⟨Z647,Z1588,(R Z2511 u51 51),Z3824⟩,⟨Z813,Z1831,Z2862,Z3936⟩⟩,⟨⟨⟨Z180,(R (R Z4034 u27 27) u90 90),Z180,Z180⟩,(R u21 Z1132 21),Z2056,Z3318⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,Z1426,Z2388,Z3652⟩,⟨Z724,(R (R Z1629 u28 28) u64 64),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2906,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3979 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u115 Z982 115),(R u101 Z1941 101),(R u124 (R u122 Z3091 122) 124)⟩,⟨⟨Z335,(R Z4059 u27 27),Z335,Z335⟩,Z1196,(R Z2191 u44 44),Z3434⟩,⟨⟨Z561,(R Z4163 u126 126),Z561,Z561⟩,Z1511,Z2425,Z3719⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1040,(R u101 Z1997 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4079,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,(R u124 Z2255 124),Z3515⟩,⟨Z610,Z1562,Z2466,Z3776⟩,⟨Z795,(R u115 Z1797 115),Z2814,Z3922⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,(R u21 Z1085 21),Z2042,(R u124 Z3295 124)⟩,⟨⟨(R u42 Z479 42),Z4104,(R u42 Z479 42),(R u42 Z479 42)⟩,(R Z1313 u58 58),Z2359,Z3614⟩,⟨Z671,Z1595,Z2554,Z3828⟩,⟨Z817,(R Z1843 u44 44),(R Z2880 u64 64),Z3941⟩⟩,⟨⟨⟨Z184,(R Z4038 u90 90),Z184,Z184⟩,(R u21 Z1144 21),Z2060,Z3322⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,(R u124 Z1430 124),Z2394,Z3658⟩,⟨Z751,Z1637,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3876⟩,⟨Z896,(R u101 Z1894 101),Z2910,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3983 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1010 u28 28),(R u37 Z1961 37),(R u124 Z3095 124)⟩,⟨⟨Z378,(R Z4064 u27 27),Z378,Z378⟩,Z1202,(R Z2195 u44 44),Z3443⟩,⟨Z565,Z1516,Z2429,Z3733⟩,⟨Z783,(R u42 Z1726 42),(R u101 (R u85 Z2736 85) 101),Z3906⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4002 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),Z2016,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1229,(R u124 Z2259 124),Z3522⟩,⟨Z614,(R Z1579 u27 27),Z2475,Z3783⟩,⟨Z805,(R u115 Z1808 115),(R u115 Z2837 115),Z3926⟩⟩,⟨⟨⟨Z172,Z4024,Z172,Z172⟩,(R u85 Z1106 85),Z2048,Z3299⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4109,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1375,(R Z2379 u126 126),Z3618⟩,⟨Z705,Z1600,(R Z2563 u58 58),Z3832⟩,⟨Z821,Z1853,(R Z2884 u64 64),(R Z3945 u27 27)⟩⟩,⟨⟨⟨Z188,(R Z4044 u90 90),Z188,Z188⟩,(R u85 Z1159 85),(R u57 (R u42 Z2067 42) 57),Z3331⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,(R u124 Z1440 124),Z2409,Z3668⟩,⟨Z759,Z1647,Z2663,Z3880⟩,⟨Z903,(R u101 Z1901 101),(R u57 Z2921 57),(R Z3964 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z962 u27 27) u51 51),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z288,(R Z4050 u27 27),Z288,Z288⟩,(R u85 Z1171 85),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3340⟩,⟨⟨Z554,(R Z4147 u114 114),Z554,Z554⟩,(R u85 Z1481 85),Z2415,Z3708⟩,⟨Z771,Z1656,(R u124 (R u115 Z2681 115) 124),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u28 28),Z1983,(R u57 Z3112 57)⟩,⟨⟨Z396,Z4070,Z396,Z396⟩,Z1218,Z2214,Z3500⟩,⟨(R (R Z588 u28 28) u44 44),Z1540,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3760⟩,⟨Z788,Z1751,Z2767,Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),Z2023,Z3246⟩,⟨⟨(R u42 Z469 42),Z4094,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1256 u27 27),(R Z2271 u106 106),Z3564⟩,⟨(R Z639 u5 5),Z1585,Z2485,Z3820⟩,⟨Z810,Z1824,(R u115 Z2850 115),(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z177,Z4030,Z177,Z177⟩,Z1128,Z2053,Z3310⟩,⟨⟨Z517,(R Z4125 u114 114),Z517,Z517⟩,(R Z1392 u123 123),Z2385,Z3641⟩,⟨Z720,Z1609,(R u115 Z2627 115),Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),Z1869,Z2894,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3975,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u115 Z971 115),(R u101 Z1936 101),(R u57 Z3011 57)⟩,⟨⟨Z309,(R Z4055 u27 27),Z309,Z309⟩,Z1191,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3424⟩,⟨⟨Z558,(R Z4159 u126 126),Z558,Z558⟩,Z1501,Z2420,Z3715⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),(R u124 Z2691 124),Z3898⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3993,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,(R u101 Z1988 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,Z1222,(R Z2221 u123 123),Z3510⟩,⟨Z597,Z1556,(R (R Z2460 u44 44) u64 64),Z3764⟩,⟨Z792,Z1774,Z2776,Z3919⟩⟩,⟨⟨⟨Z150,Z4016,Z150,Z150⟩,Z1076,Z2030,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u42 Z474 42),(R Z4100 u126 126),(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),Z3570⟩,⟨Z648,Z1589,Z2547,Z3825⟩,⟨Z814,(R Z1839 u44 44),Z2863,(R Z3938 u126 126)⟩⟩,⟨⟨⟨Z181,(R Z4035 u90 90),Z181,Z181⟩,(R u21 Z1133 21),Z2057,Z3319⟩,⟨⟨(R Z533 u27 27),(R Z4131 u126 126),(R Z533 u27 27),(R Z533 u27 27)⟩,(R u124 Z1427 124),Z2389,Z3653⟩,⟨Z730,(R Z1630 u64 64),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3873⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),Z2907,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,Z983,Z1957,(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R Z349 u69 69),(R Z4060 u27 27),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1199,(R Z2192 u44 44),Z3436⟩,⟨⟨Z562,Z4164,Z562,Z562⟩,Z1512,Z2426,Z3721⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3999,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1041,(R u101 Z1998 101),Z3211⟩,⟨⟨(R u1 Z411 1),Z4080,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1226,Z2256,Z3517⟩,⟨Z611,Z1563,Z2468,Z3778⟩,⟨Z796,(R u115 Z1799 115),Z2815,(R Z3923 u90 90)⟩⟩,⟨⟨⟨Z159,Z4020,Z159,Z159⟩,(R u85 Z1103 85),Z2043,(R u124 Z3296 124)⟩,⟨⟨Z480,Z4105,Z480,Z480⟩,(R (R Z1314 u28 28) u58 58),Z2370,Z3615⟩,⟨Z683,Z1596,Z2557,Z3829⟩,⟨Z818,(R Z1844 u44 44),(R Z2881 u64 64),Z3942⟩⟩,⟨⟨⟨Z185,(R Z4040 u90 90),Z185,Z185⟩,(R u21 Z1145 21),Z2061,Z3325⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,Z1437,Z2399,Z3660⟩,⟨Z753,Z1640,Z2647,Z3877⟩,⟨Z898,(R u101 Z1895 101),Z2911,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3984 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1011 u28 28),(R u37 Z1970 37),(R u124 Z3097 124)⟩,⟨⟨Z382,Z4065,Z382,Z382⟩,Z1213,Z2196,Z3445⟩,⟨Z566,Z1518,Z2430,Z3752⟩,⟨Z784,(R u42 Z1727 42),(R u101 (R u85 Z2742 85) 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),Z2017,(R Z3234 u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4086,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1230,(R u124 Z2266 124),Z3524⟩,⟨Z615,Z1580,Z2476,Z3810⟩,⟨Z806,(R u115 Z1811 115),(R u115 Z2838 115),Z3927⟩⟩,⟨⟨⟨Z173,Z4025,Z173,Z173⟩,(R u85 Z1107 85),Z2049,Z3300⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4110,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1384,(R (R Z2380 u106 106) u126 126),Z3619⟩,⟨Z708,Z1601,(R Z2565 u58 58),Z3833⟩,⟨Z822,Z1862,(R Z2885 u64 64),Z3946⟩⟩,⟨⟨⟨Z190,(R Z4045 u90 90),Z190,Z190⟩,(R u85 Z1166 85),(R u57 (R u42 Z2070 42) 57),Z3333⟩,⟨⟨Z547,(R Z4142 u114 114),Z547,Z547⟩,(R Z1441 u90 90),Z2411,Z3670⟩,⟨Z760,Z1652,Z2666,Z3881⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57),(R Z3965 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
